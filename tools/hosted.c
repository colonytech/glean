// Each child starts with a fresh machine. Keep the raw observations for a separate reader.
#ifdef _WIN32
#define GLEAN_RUNTIME_ONLY
#include <direct.h>
#include <process.h>
#include <io.h>
#include <fcntl.h>
#endif
#include "tool.h"
#include "../src/package.h"
#include <inttypes.h>
#ifdef _WIN32
#include "../src/windows-host.inc"
#define SYSTEM "windows"
#else
#include <sys/utsname.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#include <sys/sysctl.h>
#include "../src/mac-host.inc"
#define SYSTEM "mac"
#elif defined(__linux__)
#include "../src/linux-host.inc"
#define SYSTEM "linux"
#else
#error unknown host
#endif
#endif
#if defined(__aarch64__)
#define ISA "arm64"
#elif defined(__x86_64__)
#define ISA "x86-64"
#else
#error unsupported processor
#endif

typedef struct {
    const char *name, *frame;
    size_t size;
    const char *digest;
    size_t journeys;
} Program;
#include "host-frames.inc"
enum { N = sizeof programs / sizeof programs[0] };
extern int glean_goes_text(const char *, int, char **);

int glean_live_stage;
static size_t lights, bands;
const char *glean_present(int k, const void *p, size_t n) {
    if (!glean_live_stage) return NULL;
    if (k == 1 && n == 128 * 72 * 4 && lights == bands) { lights++; return host_light(p); }
    if (k == 2 && n == 800 * 4 && lights == bands + 1) { bands++; return host_sound(p); }
    // On the return the band crosses first.
    if (k == 2 && n == 800 * 4 && bands >= 48 && lights == bands) { bands++; return host_sound(p); }
    if (k == 1 && n == 128 * 72 * 4 && lights >= 48 && bands == lights + 1) { lights++; return host_light(p); }
    return "unexpected device order or extent";
}

static char *identity(void) {
#ifdef _WIN32
    SYSTEM_INFO s;
    GetNativeSystemInfo(&s);
    if (s.wProcessorArchitecture != PROCESSOR_ARCHITECTURE_AMD64 ||
        GetModuleHandleW(L"ntdll.dll") == NULL ||
        GetProcAddress(GetModuleHandleW(L"ntdll.dll"),"wine_get_version"))
        die("Windows x86-64 required");
    return say("windows %s %u %u %u",ISA,(unsigned)s.dwNumberOfProcessors,
               (unsigned)s.wProcessorLevel,(unsigned)s.wProcessorRevision);
#else
    struct utsname u;
    if (uname(&u) || strcmp(u.sysname,!strcmp(SYSTEM,"mac") ? "Darwin" : "Linux"))
        die("cannot identify the host kernel");
#if defined(__APPLE__)
    char model[128]; size_t len = sizeof model;
    if (sysctlbyname("hw.model",model,&len,NULL,0)) die("cannot identify the Mac model");
    return say("%s %s %s %s %s %s",SYSTEM,ISA,u.sysname,u.release,u.machine,model);
#else
    long cpus = sysconf(_SC_NPROCESSORS_ONLN);
    if (cpus < 1) die("cannot read the processor count");
    return say("%s %s %s %s %s %ld",SYSTEM,ISA,u.sysname,u.release,u.machine,cpus);
#endif
#endif
}

static const char *self(void) {
    static char path[4096];
#ifdef _WIN32
    DWORD n = GetModuleFileNameA(NULL,path,sizeof path);
    if (!n || n >= sizeof path) die("cannot locate the Windows binary");
#elif defined(__APPLE__)
    uint32_t len = sizeof path;
    if (_NSGetExecutablePath(path,&len)) die("cannot locate the macOS binary");
    return real(path);
#else
    ssize_t n = readlink("/proc/self/exe",path,sizeof path);
    if (n <= 0 || (size_t)n == sizeof path) die("cannot locate the Linux binary");
    path[n] = 0;
#endif
    return path;
}

static int invoke(const char *exe, const char *name, const char *mode, const char *test) {
#ifdef _WIN32
    const char *args[] = {say("\"%s\"",exe),"--child",name,mode,test,NULL};
    intptr_t status = _spawnv(_P_WAIT,exe,args);
    if (status < 0 || status > 255) die("Windows child did not exit normally");
    return (int)status;
#else
    pid_t pid = fork();
    if (pid < 0) die("fork: %s",strerror(errno));
    if (!pid) { execl(exe,exe,"--child",name,mode,test,(char *)NULL); _exit(127); }
    int status;
    while (waitpid(pid,&status,0) < 0) if (errno != EINTR) die("wait: %s",strerror(errno));
    if (!WIFEXITED(status)) die("%s failed on signal %d",name,WTERMSIG(status));
    return WEXITSTATUS(status);
#endif
}

static int one(const Program *p, char *mode, const char *test) {
    const char *text = p->frame + glean_package_prefix;
    if (p->size <= glean_package_prefix+1 || memcmp(p->frame,GLEAN_PACKAGE_MAGIC,glean_package_prefix)
        || strlen(text) != p->size-glean_package_prefix-1 || strcmp(sha_of(text,strlen(text)),p->digest))
        die("invalid frame for %s",p->name);
    char *key = say("%s.%s.%s",p->name,mode+2,test);
    if (!freopen(say("%s.out",key),"wb",stdout)) die("cannot capture %s",key);
    if (!strcmp(test,"live")) {
        glean_live_stage = 1;
        const char *error = host_open();
        if (error) die("device: %s",error);
        uint32_t point[64] = {0};
        if ((error=host_touch(point))) die("pointer: %s",error);
        spit("live.glass",point,sizeof point);
    }
    if (!freopen(say("%s.err",key),"wb",stderr)) return 3;
    int rc;
    if (!strcmp(test,"plain")) rc = glean_goes_text(text,1,ARGV(mode));
    else if (!strcmp(test,"refuse")) rc = glean_goes_text(text,2,ARGV("--walked","--coded"));
    else {
        char *input = say("%s.glass",!strcmp(test,"replay") ? "live" : test);
        rc = glean_goes_text(text,7,ARGV(mode,"--touch",input,"--light",say("%s.film",key),"--sound",say("%s.tape",key)));
    }
    if (glean_live_stage) {
        const char *error = host_close();
        if (error) die("device: %s",error);
        if (lights != 96 || bands != 96) die("incomplete stage");
        spit_text("device",say("%zu %zu %s\n",lights,bands,sha_file("live.glass")));
    }
    if (fflush(stdout) || fflush(stderr)) return 3;
    return rc;
}

static void capture(const char *exe, const char *name, const char *mode, const char *test) {
    const char *key = say("%s.%s.%s",name,mode+2,test);
    int rc = invoke(exe,name,mode,test);
    spit_text(say("%s.exit",key),say("%d\n",rc));
    if (rc != (int)!strcmp(test,"refuse")) die("%s exited %d, see %s.err",key,rc,key);
    fprintf(stderr,"%s: exit %d\n",key,rc);
}

int main(int argc,char **argv) {
    if (argc == 5 && !strcmp(argv[1],"--child")) {
        for (size_t i=0;i<N;i++) if (!strcmp(argv[2],programs[i].name)) {
            if (strcmp(argv[3],"--walked") && strcmp(argv[3],"--coded")) return 2;
            if (strcmp(argv[4],"plain") && (strcmp(argv[2],"stage") ||
                (strcmp(argv[4],"first") && strcmp(argv[4],"changed") && strcmp(argv[4],"refuse") &&
                 strcmp(argv[4],"live") && strcmp(argv[4],"replay")))) return 2;
            return one(programs+i,argv[3],argv[4]);
        }
        return 2;
    }
    if (argc != 3 || (strcmp(argv[1],"--run") && strcmp(argv[1],"--devices")))
        die("usage: hosted --run NEW_DIRECTORY | --devices NEW_DIRECTORY");
    const char *exe=self(), *host=identity(), *digest=sha_file(exe);
    if (!digest) die("cannot read the running executable");
#ifdef _WIN32
    if (_mkdir(argv[2]) || _chdir(argv[2]))
#else
    if (mkdir(argv[2],0700) || chdir(argv[2]))
#endif
        die("use a new observation directory: %s",strerror(errno));
    char *record=say("%s\n%s\n%s\n",host,source_id,digest);
    spit_text("identity",record);
    if (!strcmp(argv[1],"--devices")) {
        capture(exe,"stage","--coded","live");
        capture(exe,"stage","--walked","replay");
    } else {
        uint32_t plane[64] = {17*256,21*256,1,1};
        spit("first.glass",plane,sizeof plane);
        plane[1] += 256;
        spit("changed.glass",plane,sizeof plane);
        for (size_t i=0;i<N;i++) {
            capture(exe,programs[i].name,"--walked","plain");
            capture(exe,programs[i].name,"--coded","plain");
        }
        for (int k=0;k<2;k++) {
            const char *mode = k ? "--coded" : "--walked";
            capture(exe,"stage",mode,"first");
            capture(exe,"stage",mode,"changed");
        }
        capture(exe,"stage","--walked","refuse");
    }
    const char *after = sha_file(exe);
    if (!after || strcmp(digest,after)) die("host changed under the observation");
    spit_text("finished",record);
    printf("%s: %s saved in %s\n",host,argv[1]+2,argv[2]);
    return 0;
}
