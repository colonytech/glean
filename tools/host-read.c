// Read the binary and raw observations afresh. Keep cross-host data separate
// from device inputs which belong to a single execution.
#include "tool.h"
#include "../src/package.h"
#include <inttypes.h>
typedef struct {
    const char *name, *frame;
    size_t size;
    const char *digest;
    size_t journeys;
} Program;
#include "host-frames.inc"
enum { N = sizeof programs / sizeof programs[0] };

static char *read_bytes(const char *path, size_t *n) {
    if (is_link(path) || !is_file(path)) die("missing regular file %s",path);
    char *s=slurp(path,n);
    if (!s) die("cannot read %s",path);
    return s;
}
static char *text(const char *path) {
    size_t n=0;
    char *s=read_bytes(path,&n);
    if (strlen(s)!=n) die("unexpected binary data in %s",path);
    return s;
}
static void expect(const char *path,const char *s) {
    if (strcmp(text(path),s)) die("%s differs",path);
}
static int contains(const char *p,size_t n,const char *q,size_t m) {
    if (!m || m>n) return 0;
    for (size_t i=0;i<=n-m;i++)
        if (p[i]==*q && !memcmp(p+i,q,m)) return 1;
    return 0;
}
static const char *identity(const char *host,const char *exe,const char *dir) {
    size_t n=0;
    const char *image=read_bytes(exe,&n);
    char *id=text(at_path(dir,"identity"));
    expect(at_path(dir,"finished"),id);
    List rows=lines(id);
    if (rows.n!=3 || !starts(rows.v[0],say("%s ",host)) || strcmp(rows.v[1],source_id) ||
        strcmp(rows.v[2],sha_of(image,n)) || !contains(image,n,source_id,64) || n<128)
        die("%s: wrong host, sources or executable",dir);
    const char *isa=strchr(rows.v[0],' ')+1;
    int arm=starts(isa,"arm64 ");
    if (!arm && !starts(isa,"x86-64 ")) die("%s: unknown processor",dir);
    if (!strcmp(host,"linux")) {
        if (memcmp(image,"\177ELF\2\1",6) || image[19] || (unsigned char)image[18]!=(arm?183:62)
            || !strstr(isa," Linux ")) die("%s: expected a Linux ELF image",dir);
    } else if (!strcmp(host,"mac")) {
        if (memcmp(image,"\xcf\xfa\xed\xfe",4) || image[4]!=(arm?12:7) || image[7]!=1 ||
            !strstr(isa," Darwin ")) die("%s: expected a macOS executable",dir);
    } else if (!strcmp(host,"windows")) {
        uint32_t offset;
        memcpy(&offset,image+60,4);
        if (arm || memcmp(image,"MZ",2) || offset>n-6 || memcmp(image+offset,"PE\0\0\x64\x86",6))
            die("%s: expected a Windows x86-64 executable",dir);
    } else die("%s: unknown host",host);
    for (size_t i=0;i<N;i++) if (!contains(image,n,programs[i].frame,programs[i].size))
        die("%s: checked %s frame missing",exe,programs[i].name);
    return arm ? "arm64" : "x86-64";
}

// Check every pixel and sample of both directions against the held point.
static void stage(const char *key,const char *glass,int y,Buf *result) {
    size_t n=0;
    const uint32_t *point=(const uint32_t *)read_bytes(glass,&n);
    if (n!=256 || point[0]>=128*256 || point[1]>=72*256 || point[2]!=1 || point[3]>1)
        die("%s: invalid held point",glass);
    for (int i=4;i<64;i++) if (point[i]) die("%s: extra contact",glass);
    if (y>=0 && (point[0]!=17*256 || point[1]!=(uint32_t)y*256 || !point[3]))
        die("%s: changed request",glass);
    size_t nf=0,nt=0;
    const uint32_t *film=(const uint32_t *)read_bytes(say("%s.film",key),&nf);
    const int16_t *tape=(const int16_t *)read_bytes(say("%s.tape",key),&nt);
    if (nf!=96*128*72*4 || nt!=96*800*4) die("%s: incomplete device output",key);
    int pixel=(int)(point[1]>>8)*128+(int)(point[0]>>8), half=24+(int)(point[1]>>8);
    for (int i=0;i<96;i++) {
        int date=i<48 ? i : 95-i;
        for (int j=0;j<128*72;j++) {
            uint32_t expected=point[3] && j==pixel && !(date&1) ? 1023u : 0;
            if (film[128*72*i+j]!=expected) die("%s: frame %d pixel %d",key,i,j);
        }
        for (int j=0;j<800;j++) {
            int sample=point[3] ? ((date*800+j)/half & 1 ? 1200 : -1200) : 0;
            if (tape[1600*i+2*j]!=sample || tape[1600*i+2*j+1]) die("%s: band %d sample %d",key,i,j);
        }
    }
    addf(result,"%s %s %s\n",sha_of(point,n),sha_of(film,nf),sha_of(tape,nt));
    free((void *)film); free((void *)tape);
}

static char *observation(const Program *p,const char *dir,const char *isa,int coded,const char *test) {
    char *key=say("%s/%s.%s.%s",dir,p->name,coded?"coded":"walked",test);
    expect(say("%s.exit",key),"0\n");
    expect(say("%s.err",key),"");
    char *raw=text(say("%s.out",key));
    List rows=lines(raw);
    int ports=strcmp(test,"plain")!=0;
    if (rows.n!=p->journeys+1+ports+coded || !ends(raw,"\n")) die("%s: incomplete record",key);
    const char *why=NULL;
    const J *doc=json(p->frame+glean_package_prefix,&why);
    const J *js=at(doc,"journeys"), *laws=at(doc,"laws");
    if (!is(js,J_ARR) || js->len!=p->journeys || !is(laws,J_ARR)) die("%s: bad program",key);
    Buf b={0};
    addf(&b,"%s %s\n",p->name,p->digest);
    size_t i=0;
    for (;i<js->len;i++) {
        const char *name=str(at(js->v[i],"name"));
        const char *prefix=say("%s: ",name);
        char root[17]; int end=0;
        uint64_t steps;
        if (!starts(rows.v[i],prefix) ||
            sscanf(rows.v[i]+strlen(prefix),"%"SCNu64" instructions, seen %16[0-9a-f], returned%n",&steps,root,&end)!=2 ||
            !end || rows.v[i][strlen(prefix)+end] || strlen(root)!=16) die("%s: %s did not return",key,name);
        addf(&b,"%s\n",rows.v[i]);
    }
    if (ports) {
        if (strcmp(rows.v[i],"the ports: light crossed 96 times and gave 3538944 bytes, sound crossed 96 times and gave 307200 bytes, touch crossed 96 times and gave 2 instructions"))
            die("%s: port totals differ",key);
        addf(&b,"%s\n",rows.v[i++]);
        int y=!strcmp(test,"first") ? 21 : !strcmp(test,"changed") ? 22 : -1;
        stage(key,say("%s/%s.glass",dir,y<0?"live":test),y,&b);
    }
    if (coded) {
        List receipts=lines(text("receipts/code.txt"));
        char *prefix=say("%s %s ",isa,p->name);
        size_t bytes=0;
        for (size_t j=0;j<receipts.n;j++) if (starts(receipts.v[j],prefix))
            bytes=(size_t)strtoull(receipts.v[j]+strlen(prefix),NULL,10);
        if (!bytes || strcmp(rows.v[i++],say("the laws: %zu done as the machine's own code, %zu bytes for %s",laws->len,bytes,isa)))
            die("%s: expected the recorded %s code extent",key,isa);
    }
    uint64_t words,asked; int end=0;
    if (sscanf(rows.v[i],"the machine: %"SCNu64" words through a bank of 237600 bytes and a page of 4096, %"SCNu64" numbers were asked for and 0 of them were wrong%n",&words,&asked,&end)!=2 ||
        !end || rows.v[i][end]) die("%s: incomplete machine account",key);
    addf(&b,"%s\n",rows.v[i]);
    return b.s;
}

static char *read_host(const char *os,const char *exe,const char *dir,int live) {
    const char *isa=identity(os,exe,dir);
    Buf b={0};
    for (size_t i=0;i<N;i++) {
        const Program *p=programs+i;
        int is_stage=!strcmp(p->name,"stage");
        if (live && !is_stage) continue;
        const char *tests[]={"plain","first","changed"};
        int total=is_stage && !live ? 3 : 1;
        for (int j=0;j<total;j++) {
            char *w=observation(p,dir,isa,0,live?"replay":tests[j]);
            char *c=observation(p,dir,isa,1,live?"live":tests[j]);
            if (strcmp(c,w)) die("%s: %s differs across modes",dir,p->name);
            add(&b,w);
        }
    }
    if (live) {
        const char *sample=sha_file(at_path(dir,"live.glass"));
        if (!sample) die("missing device sample");
        expect(at_path(dir,"device"),say("96 96 %s\n",sample));
    } else {
        expect(at_path(dir,"stage.walked.refuse.exit"),"1\n");
        expect(at_path(dir,"stage.walked.refuse.out"),"");
        expect(at_path(dir,"stage.walked.refuse.err"),"--walked and --coded are two ways of doing a law, and a run takes one\n");
    }
    printf("%s %s %s %s\n",os,isa,live?"devices":"matrix",sha_of(b.s,b.n));
    return b.s;
}

int main(int argc,char **argv) {
    if (argc==5 && (!strcmp(argv[1],"matrix") || !strcmp(argv[1],"devices"))) {
        read_host(argv[2],argv[3],argv[4],!strcmp(argv[1],"devices"));
        return 0;
    }
    if (argc!=2) die("usage: host-read ROOT | host-read matrix|devices OS EXECUTABLE DIRECTORY");
    const char *hosts[]={"mac","windows","linux"};
    const char *first=NULL;
    if (!N) die("no programs");
    for (int i=0;i<3;i++) {
        const char *root=at_path(argv[1],hosts[i]);
        const char *exe=at_path(root,i==1?"runner.exe":"runner");
        const char *matrix=at_path(root,"matrix"), *devices=at_path(root,"devices");
        char *record=read_host(hosts[i],exe,matrix,0);
        read_host(hosts[i],exe,devices,1);
        expect(at_path(devices,"identity"),text(at_path(matrix,"identity")));
        if (first && strcmp(first,record)) die("%s observations differ from macOS",hosts[i]);
        first=record;
    }
    printf("hosted: mac, windows and linux, %d programs on each, the same digests on all three\n",N);
    return 0;
}
