// code.h: a law as the machine's own code.
//
// machine.c walks a law: every number and every step of it is a node, and doing the law is going from node to node. here the
// same nodes are read once and the law is written out as code for the processor the machine stands on, arm64 or x86-64. the
// code keeps the names of the law where the walk keeps them, reads and changes the same places in the same order, asks the
// same numbers and stops in the same words, so where the worlds stand after an instruction is where the walk leaves them. the
// two are two realizations of one law, and they are held to each other where an instruction ends: `glean --run FILE --walked`
// has the laws walked, and `make code` says both lines of every program.
//
// what is written is plain. a number is worked out into one register. where a second number is needed while the first waits,
// the first waits in the frame, at a depth that is known when the code is written, so the stack never moves inside a law. the
// registers that hold numbers are never the ones a call is given its numbers in, so nothing is moved aside for a call. what a
// place costs to change, a trade, a stamp and the words of the machine are done by the same c the walk uses, called from the
// code with numbers and places and nothing else: no node is walked on the code's behalf.
//
// the code is written into one buffer and holds no address of its own, so it is laid where the system lets code run and is
// entered there. where the processor is another, or the system gives no such room, the laws are walked.
#if (defined(__x86_64__) || defined(__aarch64__)) && !defined(GLEAN_WALKS) && (!defined(_WIN32) || defined(GLEAN_WIN_SYSV))
#if !defined(_WIN32)
#include <sys/mman.h>
#endif
#if defined(__APPLE__)
#include <pthread.h>
#include <libkern/OSCacheControl.h>
#endif

typedef struct { size_t at; char kind; const char *name, *of; } Site;        // where an address stands in the code, and whose it is
typedef struct { size_t at; int deep; const char *what, *name, *with; } Mark;  // where the code of a step begins
typedef struct { size_t at; Fn *fn; } Asking;                               // where a fn is entered from
static struct {
    uint8_t *b; size_t n, room, laid; int top, deep; const char *why; unsigned char *runs;
    Site *site; size_t sites, csites; Mark *mark; size_t marks, cmarks; Asking *ask; size_t asks, casks;
} K;
#define MORE(v, n, c) do { if ((n) == (c)) { (c) = (c) ? (c) * 2 : 64; (v) = realloc((v), sizeof *(v) * (c)); if (!(v)) die("no room to write the machine's own code in"); } } while (0)
static void site(char kind, const char *name, const char *of) { MORE(K.site, K.sites, K.csites); K.site[K.sites++] = (Site){K.n, kind, name, of}; }
static void mark(const char *what, const char *name, const char *with) { MORE(K.mark, K.marks, K.cmarks); K.mark[K.marks++] = (Mark){K.n, K.deep, what, name, with}; }
static void asking(Fn *fn) { MORE(K.ask, K.asks, K.casks); K.ask[K.asks++] = (Asking){K.n, fn}; }
static void k1(unsigned v) {
    if (K.n == K.room) { K.room = K.room ? K.room * 2 : (size_t)1 << 16; K.b = realloc(K.b, K.room); if (!K.b) die("no room to write the machine's own code in"); }
    K.b[K.n++] = (uint8_t)v;
}
static void k4(uint32_t v) { for (int i = 0; i < 4; i++) k1(v >> (8 * i) & 255); }
static void p4(size_t at, uint32_t v) { for (int i = 0; i < 4; i++) K.b[at + i] = (uint8_t)(v >> (8 * i)); }
static void held(int d) { if (d >= K.top) K.top = d + 1; }          // the frame is as deep as the deepest number that waited

enum { ACC, T1, T2, T3, ENV };                                       // a number, three more, and the names of the law
enum { O_ADD, O_SUB, O_MUL, O_AND, O_OR, O_XOR, O_SHL32, O_SHR32, O_SAR32, O_SHL64, O_SHR64, O_SAR64 };
enum { C_EQ, C_NE, C_LTS, C_LES, C_GTS, C_GES, C_LTU, C_LEU, C_GTU, C_GEU };
// what a call is given: a register, a number written down, or an address. an address is always written at its full width, and
// where it stands is kept, so the code is the same bytes wherever the system lays the machine, apart from those places
typedef struct { int reg; uint64_t imm; char kind; const char *name, *of; } Arg;
#define AR(r) ((Arg){(r), 0, 0, NULL, NULL})
#define AI(k) ((Arg){-1, (uint64_t)(k), 0, NULL, NULL})
#define AD(r) ((Arg){-1, (uint64_t)(uintptr_t)(r), 'd', (r)->name, (r)->world->name})          // a register, described
#define AS(s, what) ((Arg){-1, (uint64_t)(uintptr_t)(s), 's', (what), (s)->r ? (s)->r->name : NULL})   // a step, described

#if defined(__x86_64__)
// ---------------------------------------------------------------- x86-64
#define CODE_FOR "x86-64"
enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
static const int XR[] = {RAX, R12, R13, R14, RBX};
static const int XARG[] = {RDI, RSI, RDX, RCX};
static const int XCC[] = {4, 5, 12, 14, 15, 13, 2, 6, 7, 3};
static void k8(uint64_t v) { k4((uint32_t)v); k4((uint32_t)(v >> 32)); }
static void rex(int w, int reg, int index, int base, int always) {
    const int b = 0x40 | w << 3 | (reg >> 3) << 2 | (index >> 3) << 1 | (base >> 3);
    if (b != 0x40 || always) k1((unsigned)b);
}
static void modrm(int reg, int rm) { k1(0xC0u | (unsigned)(reg & 7) << 3 | (unsigned)(rm & 7)); }
static void disp(int mod, int32_t d) { if (mod == 1) k1((unsigned)d & 255); else if (mod == 2) k4((uint32_t)d); }
static void mem(int reg, int base, int32_t d) {                      // [base + d]
    const int b = base & 7, mod = !d && b != 5 ? 0 : d >= -128 && d <= 127 ? 1 : 2;
    k1((unsigned)(mod << 6 | (reg & 7) << 3 | b));
    if (b == 4) k1(0x24);
    disp(mod, d);
}
static void memx(int reg, int base, int index, int scale) {           // [base + index * 2^scale]
    const int b = base & 7, mod = b != 5 ? 0 : 1;
    k1((unsigned)(mod << 6 | (reg & 7) << 3 | 4)); k1((unsigned)(scale << 6 | (index & 7) << 3 | b));
    disp(mod, 0);
}
static void xr(int w, int op, int reg, int rm) { rex(w, reg, 0, rm, 0); k1((unsigned)op); modrm(reg, rm); }
static void x_li(int d, uint64_t k) {
    if (!k) xr(0, 0x31, d, d);
    else if (k <= UINT32_MAX) { rex(0, 0, 0, d, 0); k1(0xB8u | (unsigned)(d & 7)); k4((uint32_t)k); }
    else if ((int64_t)k >= INT32_MIN && (int64_t)k < 0) { rex(1, 0, 0, d, 0); k1(0xC7); modrm(0, d); k4((uint32_t)k); }
    else { rex(1, 0, 0, d, 0); k1(0xB8u | (unsigned)(d & 7)); k8(k); }
}
static void x_at(int op, int reg, int base, int32_t d) { rex(1, reg, 0, base, 0); k1((unsigned)op); mem(reg, base, d); }
static void x_addr(int d, uint64_t v, char kind, const char *name, const char *of) { rex(1, 0, 0, d, 0); k1(0xB8u | (unsigned)(d & 7)); site(kind, name, of); k8(v); }
static void e_addr(int r, const void *p, char kind, const char *name, const char *of) { x_addr(XR[r], (uint64_t)(uintptr_t)p, kind, name, of); }
static void e_st8(int base, int r) { x_at(0x89, XR[r], XR[base], 0); }
static void code_blank(uint8_t *b, const Site *s) { memset(b + s->at, 0, 8); }
static void e_li(int r, uint64_t k) { x_li(XR[r], k); }
static void e_mov(int d, int s) { xr(1, 0x89, XR[s], XR[d]); }
static void e_ld_env(int r, int slot) { x_at(0x8B, XR[r], RBX, 8 * slot); }
static void e_st_env(int slot, int r) { x_at(0x89, XR[r], RBX, 8 * slot); }
static void e_lea_env(int r, int slot) { x_at(0x8D, XR[r], RBX, 8 * slot); }
static void e_ld_tmp(int r, int d) { held(d); x_at(0x8B, XR[r], RSP, 8 * d); }
static void e_st_tmp(int d, int r) { held(d); x_at(0x89, XR[r], RSP, 8 * d); }
static void e_lea_tmp(int r, int d) { held(d); x_at(0x8D, XR[r], RSP, 8 * d); }
static void e_ld(int r, int base, int bytes, int sign) {             // what stands at base, as a register of that many bytes holds it
    const int d = XR[r], b = XR[base];
    if (bytes == 8) { x_at(0x8B, d, b, 0); return; }
    if (bytes == 4) { rex(sign, d, 0, b, 0); k1(sign ? 0x63 : 0x8B); mem(d, b, 0); return; }
    rex(sign, d, 0, b, 0); k1(0x0F); k1((sign ? 0xBEu : 0xB6u) + (bytes == 2)); mem(d, b, 0);
}
static void e_ldx8(int r, int base, int ix) { rex(1, XR[r], XR[ix], XR[base], 0); k1(0x8B); memx(XR[r], XR[base], XR[ix], 3); }
static void e_addx(int d, int ix, int shift) { rex(1, XR[d], XR[ix], XR[d], 0); k1(0x8D); memx(XR[d], XR[d], XR[ix], shift); }
static void e_op(int op, int d, int s) {
    const int D = XR[d], S = XR[s];
    switch (op) {
    case O_ADD: xr(1, 0x01, S, D); break; case O_SUB: xr(1, 0x29, S, D); break; case O_AND: xr(1, 0x21, S, D); break;
    case O_OR: xr(1, 0x09, S, D); break; case O_XOR: xr(1, 0x31, S, D); break;
    case O_MUL: rex(1, D, 0, S, 0); k1(0x0F); k1(0xAF); modrm(D, S); break;
    default:                                                         // a shift is counted in cl, and the processor takes the count round the width
        xr(1, 0x89, S, RCX);
        rex(op >= O_SHL64, 0, 0, D, 0); k1(0xD3); modrm(op == O_SHL32 || op == O_SHL64 ? 4 : op == O_SHR32 || op == O_SHR64 ? 5 : 7, D);
    }
}
static void e_sx32(int r) { xr(1, 0x63, XR[r], XR[r]); }
static void e_zx32(int r) { xr(0, 0x89, XR[r], XR[r]); }
static void e_neg(int r) { rex(1, 0, 0, XR[r], 0); k1(0xF7); modrm(3, XR[r]); }
static void e_not(int r) { rex(1, 0, 0, XR[r], 0); k1(0xF7); modrm(2, XR[r]); }
static void e_fit(int r, int bytes, int sign) {
    const int d = XR[r];
    if (bytes == 8) return;
    if (bytes == 4) { if (sign) e_sx32(r); else e_zx32(r); return; }
    rex(sign, d, 0, d, 1); k1(0x0F); k1((sign ? 0xBEu : 0xB6u) + (bytes == 2)); modrm(d, d);
}
static void x_set(int c) { k1(0x0F); k1(0x90u | (unsigned)c); k1(0xC0); k1(0x0F); k1(0xB6); k1(0xC0); }       // setcc al, and al made a whole number
static void e_set(int cc, int a, int b) { xr(1, 0x39, XR[b], XR[a]); x_set(XCC[cc]); }
static void e_setz(int r) { xr(1, 0x85, XR[r], XR[r]); x_set(4); }
static size_t x_jcc(int c) { k1(0x0F); k1(0x80u | (unsigned)c); k4(0); return K.n - 4; }
static size_t e_jmp(void) { k1(0xE9); k4(0); return K.n - 4; }
static size_t e_jz(int r) { xr(1, 0x85, XR[r], XR[r]); return x_jcc(4); }
static size_t e_jnz(int r) { xr(1, 0x85, XR[r], XR[r]); return x_jcc(5); }
static size_t e_jcc(int cc, int a, int b) { xr(1, 0x39, XR[b], XR[a]); return x_jcc(XCC[cc]); }
static void e_land(size_t site) { p4(site, (uint32_t)(K.n - (site + 4))); }
static size_t e_here(void) { return K.n; }
static void e_back(size_t mark) { k1(0xE9); const size_t next = K.n + 4; k4((uint32_t)(mark - next)); }
static void x_args(int n, const Arg *a) {
    for (int i = 0; i < n; i++) {
        if (a[i].reg >= 0) xr(1, 0x89, XR[a[i].reg], XARG[i]);
        else if (a[i].kind) x_addr(XARG[i], a[i].imm, a[i].kind, a[i].name, a[i].of);
        else x_li(XARG[i], a[i].imm);
    }
}
// a word of the machine is asked through r11, and what it gives stands in rax, where a number is worked out
static void e_call(const void *fn, const char *name, int n, const Arg *a) { x_args(n, a); x_addr(R11, (uint64_t)(uintptr_t)fn, 'w', name, NULL); k1(0x41); k1(0xFF); k1(0xD3); }
// a fn is entered where its own code stands, as far from here as the two are apart: no address is written
static void e_ask(Fn *fn) { xr(1, 0x89, RAX, RDI); k1(0xE8); asking(fn); k4(0); }
static void code_enters(const Asking *a) { p4(a->at, (uint32_t)(a->fn->at - (a->at + 4))); }
static size_t e_enter(void) {
    k1(0x55); xr(1, 0x89, RSP, RBP);                                 // push rbp, and rbp is where the stack stood
    k1(0x53); k1(0x41); k1(0x54); k1(0x41); k1(0x55); k1(0x41); k1(0x56);     // push rbx, r12, r13, r14
    k1(0x48); k1(0x81); k1(0xEC); k4(0);                             // room for what waits, said when the law is written
    const size_t site = K.n - 4;
    xr(1, 0x89, XARG[0], RBX);
    return site;
}
static void e_leave(size_t site, int gives) {
    (void)gives;                                                     // what a fn gives stands in rax already
    x_at(0x8D, RSP, RBP, -32);
    k1(0x41); k1(0x5E); k1(0x41); k1(0x5D); k1(0x41); k1(0x5C); k1(0x5B); k1(0x5D); k1(0xC3);
    p4(site, (uint32_t)((8 * (size_t)K.top + 15) & ~(size_t)15));
}
static void e_guard(const void *floor, const void *roomless) {       // a fn that asks itself looks how far down the stack has gone
    x_addr(RAX, (uint64_t)(uintptr_t)floor, 'm', "floor", NULL); x_at(0x8B, RAX, RAX, 0);
    xr(1, 0x39, RAX, RSP);
    const size_t fine = x_jcc(3);
    e_call(roomless, "roomless", 0, NULL);
    e_land(fine);
}
#else
// ---------------------------------------------------------------- arm64
#define CODE_FOR "arm64"
static const uint32_t A_[] = {9, 20, 21, 22, 19};
static const uint32_t ACC_[] = {0, 1, 11, 13, 12, 10, 3, 9, 8, 2};
static void a_li(uint32_t d, uint64_t k) {
    int any = 0;
    for (uint32_t hw = 0; hw < 4; hw++) {
        const uint32_t c = (uint32_t)(k >> (16 * hw)) & 0xFFFF;
        if (!c) continue;
        k4((any ? 0xF2800000u : 0xD2800000u) | hw << 21 | c << 5 | d); any = 1;
    }
    if (!any) k4(0xD2800000u | d);
}
static void a_off(uint32_t t, uint32_t base, uint64_t off, int store) {      // t and what stands at base + off, one into the other
    const uint32_t op = store ? 0xF9000000u : 0xF9400000u;
    if (off / 8 < 4096) { k4(op | (uint32_t)(off / 8) << 10 | base << 5 | t); return; }
    a_li(16, off); k4(0x8B206000u | 16u << 16 | base << 5 | 16u); k4(op | 16u << 5 | t);
}
static void a_lea(uint32_t d, uint32_t base, uint64_t off) {
    if (off < 4096) { k4(0x91000000u | (uint32_t)off << 10 | base << 5 | d); return; }
    a_li(16, off); k4(0x8B206000u | 16u << 16 | base << 5 | d);
}
static void a_addr(uint32_t d, uint64_t v, char kind, const char *name, const char *of) {   // four instructions, whatever the address is
    site(kind, name, of);
    k4(0xD2800000u | (uint32_t)(v & 0xFFFF) << 5 | d);
    for (uint32_t hw = 1; hw < 4; hw++) k4(0xF2800000u | hw << 21 | (uint32_t)(v >> (16 * hw) & 0xFFFF) << 5 | d);
}
static void e_addr(int r, const void *p, char kind, const char *name, const char *of) { a_addr(A_[r], (uint64_t)(uintptr_t)p, kind, name, of); }
static void e_st8(int base, int r) { k4(0xF9000000u | A_[base] << 5 | A_[r]); }
static void code_blank(uint8_t *b, const Site *s) {
    for (int i = 0; i < 4; i++) { uint32_t w; memcpy(&w, b + s->at + 4 * i, 4); w &= ~(0xFFFFu << 5); memcpy(b + s->at + 4 * i, &w, 4); }
}
static void e_li(int r, uint64_t k) { a_li(A_[r], k); }
static void e_mov(int d, int s) { k4(0xAA0003E0u | A_[s] << 16 | A_[d]); }
static void e_ld_env(int r, int slot) { a_off(A_[r], 19, 8 * (uint64_t)slot, 0); }
static void e_st_env(int slot, int r) { a_off(A_[r], 19, 8 * (uint64_t)slot, 1); }
static void e_lea_env(int r, int slot) { a_lea(A_[r], 19, 8 * (uint64_t)slot); }
static void e_ld_tmp(int r, int d) { held(d); a_off(A_[r], 31, 8 * (uint64_t)d, 0); }
static void e_st_tmp(int d, int r) { held(d); a_off(A_[r], 31, 8 * (uint64_t)d, 1); }
static void e_lea_tmp(int r, int d) { held(d); a_lea(A_[r], 31, 8 * (uint64_t)d); }
static void e_ld(int r, int base, int bytes, int sign) {
    static const uint32_t op[4][2] = {{0x39400000u, 0x39800000u}, {0x79400000u, 0x79800000u}, {0xB9400000u, 0xB9800000u}, {0xF9400000u, 0xF9400000u}};
    k4(op[bytes == 1 ? 0 : bytes == 2 ? 1 : bytes == 4 ? 2 : 3][!!sign] | A_[base] << 5 | A_[r]);
}
static void e_ldx8(int r, int base, int ix) { k4(0xF8607800u | A_[ix] << 16 | A_[base] << 5 | A_[r]); }
static void e_addx(int d, int ix, int shift) { k4(0x8B000000u | A_[ix] << 16 | (uint32_t)shift << 10 | A_[d] << 5 | A_[d]); }
static void e_op(int op, int d, int s) {
    static const uint32_t code[] = {0x8B000000u, 0xCB000000u, 0x9B007C00u, 0x8A000000u, 0xAA000000u, 0xCA000000u,
                                    0x1AC02000u, 0x1AC02400u, 0x1AC02800u, 0x9AC02000u, 0x9AC02400u, 0x9AC02800u};
    k4(code[op] | A_[s] << 16 | A_[d] << 5 | A_[d]);
}
static void e_sx32(int r) { k4(0x93407C00u | A_[r] << 5 | A_[r]); }
static void e_zx32(int r) { k4(0x2A0003E0u | A_[r] << 16 | A_[r]); }
static void e_neg(int r) { k4(0xCB0003E0u | A_[r] << 16 | A_[r]); }
static void e_not(int r) { k4(0xAA2003E0u | A_[r] << 16 | A_[r]); }
static void e_fit(int r, int bytes, int sign) {
    if (bytes == 8) return;
    if (bytes == 4) { if (sign) e_sx32(r); else e_zx32(r); return; }
    k4((bytes == 1 ? (sign ? 0x93401C00u : 0x12001C00u) : (sign ? 0x93403C00u : 0x12003C00u)) | A_[r] << 5 | A_[r]);
}
static void a_cmp(int a, int b) { k4(0xEB00001Fu | A_[b] << 16 | A_[a] << 5); }
static void e_set(int cc, int a, int b) { a_cmp(a, b); k4(0x9A9F07E0u | (ACC_[cc] ^ 1u) << 12 | A_[ACC]); }
static void e_setz(int r) { k4(0xF100001Fu | A_[r] << 5); k4(0x9A9F07E0u | 1u << 12 | A_[ACC]); }
static size_t e_jmp(void) { k4(0x14000000u); return K.n - 4; }      // every jump of a law is one that reaches as far as a law is long
static size_t e_jz(int r) { k4(0xB5000000u | 2u << 5 | A_[r]); return e_jmp(); }
static size_t e_jnz(int r) { k4(0xB4000000u | 2u << 5 | A_[r]); return e_jmp(); }
static size_t e_jcc(int cc, int a, int b) { a_cmp(a, b); k4(0x54000000u | 2u << 5 | (ACC_[cc] ^ 1u)); return e_jmp(); }
static void e_land(size_t site) { p4(site, 0x14000000u | ((uint32_t)((K.n - site) / 4) & 0x03FFFFFFu)); }
static size_t e_here(void) { return K.n; }
static void e_back(size_t mark) { k4(0x14000000u | ((uint32_t)(((int64_t)mark - (int64_t)K.n) / 4) & 0x03FFFFFFu)); }
static void a_args(int n, const Arg *a) {
    for (int i = 0; i < n; i++) {
        if (a[i].reg >= 0) k4(0xAA0003E0u | A_[a[i].reg] << 16 | (uint32_t)i);
        else if (a[i].kind) a_addr((uint32_t)i, a[i].imm, a[i].kind, a[i].name, a[i].of);
        else a_li((uint32_t)i, a[i].imm);
    }
}
// a word of the machine is asked through x16, and what it gives is brought to x9, where a number is worked out
static void e_call(const void *fn, const char *name, int n, const Arg *a) { a_args(n, a); a_addr(16, (uint64_t)(uintptr_t)fn, 'w', name, NULL); k4(0xD63F0200u); k4(0xAA0003E9u); }
// a fn is entered where its own code stands, as far from here as the two are apart: no address is written
static void e_ask(Fn *fn) { k4(0xAA0903E0u); asking(fn); k4(0x94000000u); k4(0xAA0003E9u); }
static void code_enters(const Asking *a) { p4(a->at, 0x94000000u | ((uint32_t)(((int64_t)a->fn->at - (int64_t)a->at) / 4) & 0x03FFFFFFu)); }
static size_t e_enter(void) {
    k4(0xA9BD7BFDu); k4(0x910003FDu); k4(0xA90153F3u); k4(0xA9025BF5u);      // the frame record, then x19 to x22 kept beside it
    const size_t site = K.n;
    k4(0xD10003FFu); k4(0xD14003FFu);                                 // room for what waits, said when the law is written
    k4(0xAA0003F3u);
    return site;
}
static void e_leave(size_t site, int gives) {
    if (gives) k4(0xAA0903E0u);
    k4(0x910003BFu); k4(0xA94153F3u); k4(0xA9425BF5u); k4(0xA8C37BFDu); k4(0xD65F03C0u);
    const size_t frame = (8 * (size_t)K.top + 15) & ~(size_t)15;
    if (frame >> 24) die("a law keeps more waiting at once than its code has room for");
    p4(site, 0xD10003FFu | (uint32_t)(frame & 4095) << 10); p4(site + 4, 0xD14003FFu | (uint32_t)(frame >> 12) << 10);
}
static void e_guard(const void *floor, const void *roomless) {
    k4(0x910003F0u); a_addr(17, (uint64_t)(uintptr_t)floor, 'm', "floor", NULL); k4(0xF9400231u); k4(0xEB11021Fu);
    k4(0x54000000u | 2u << 5 | 3u);                                   // lower than the floor: over the jump, to the stop
    const size_t fine = e_jmp();
    e_call(roomless, "roomless", 0, NULL);
    e_land(fine);
}
#endif

// ---------------------------------------------------------------- the words the code asks of the machine

static Place at_of(const Reg *r, void *p) { Place at = {r, NULL, NULL}; if (r->lent || r->nest) at.w = p; else at.p = p; return at; }
static void GLEAN_EMITTED_ABI h_past(const Reg *r, uint64_t i, uint64_t n) { past(r, i, n); }
static void GLEAN_EMITTED_ABI h_far(void) { stop("%s: each counts as far as 2^63 - 1 and no further", M.law); }
static void GLEAN_EMITTED_ABI h_deep(void) { deep(); }
static void GLEAN_EMITTED_ABI h_roomless(void) { roomless(); }
static uint64_t GLEAN_EMITTED_ABI h_nest_get(const Reg *r, uint64_t at) { return fit(r, glean_nest_get(&M.token, r->key, at)); }
static uint64_t * GLEAN_EMITTED_ABI h_nest_put(const Reg *r, uint64_t at) { return glean_nest_put(&M.token, r->key, at); }
static void GLEAN_EMITTED_ABI h_store(const Reg *r, unsigned char *p, uint64_t v) { store(r, p, v); }
static void GLEAN_EMITTED_ABI h_act(const Step *s, void *p, uint64_t x) { act_at(s, at_of(s->r, p), x); }
static void GLEAN_EMITTED_ABI h_swap(const Step *s, void *a, void *b) { swap_at(at_of(s->r, a), at_of(s->q, b)); }
static void GLEAN_EMITTED_ABI h_trade(const Step *s, void *a, void *b, const uint64_t *by) { trade_at(s, at_of(s->r, a), at_of(s->q, b), (int64_t)by[0], (int64_t)by[1]); }
static uint64_t GLEAN_EMITTED_ABI h_once_out(const Step *s, void *p, uint64_t now) { return (uint64_t)once_out(s, at_of(s->r, p), now); }
static uint64_t GLEAN_EMITTED_ABI h_once_back(const Step *s, void *p, uint64_t now) { return (uint64_t)once_back(s, at_of(s->r, p), now); }
static void GLEAN_EMITTED_ABI h_strike(const Step *s, void *p, uint64_t v) { set(at_of(s->r, p), v); }
static void GLEAN_EMITTED_ABI h_ask(uint64_t so) { ask(so != 0); }
static void GLEAN_EMITTED_ABI h_zero(uint64_t *w, uint64_t n) { memset(w, 0, sizeof *w * (size_t)n); }
static void GLEAN_EMITTED_ABI h_lent(const uint64_t *w, uint64_t n) { for (uint64_t i = 0; i < n; i++) ask(w[i] == 0); }

// ---------------------------------------------------------------- a number, written out

enum {
#define X(name, expr) Q_##name,
    TWO(X)
#undef X
    Q_ALL };
static const struct { int op, after, cc; } MEET[Q_ALL] = {            // what two numbers make: the step, what is made of it after, or the question
    [Q_add_w] = {O_ADD, 0, -1}, [Q_add_i] = {O_ADD, 1, -1}, [Q_add_u] = {O_ADD, 2, -1},
    [Q_sub_w] = {O_SUB, 0, -1}, [Q_sub_i] = {O_SUB, 1, -1}, [Q_sub_u] = {O_SUB, 2, -1},
    [Q_mul_w] = {O_MUL, 0, -1}, [Q_mul_i] = {O_MUL, 1, -1}, [Q_mul_u] = {O_MUL, 2, -1},
    [Q_band] = {O_AND, 0, -1}, [Q_bxor] = {O_XOR, 0, -1}, [Q_bor] = {O_OR, 0, -1},
    [Q_shl_i] = {O_SHL32, 1, -1}, [Q_shl_u] = {O_SHL32, 0, -1}, [Q_shl_w] = {O_SHL64, 0, -1},
    [Q_shr_i] = {O_SAR32, 1, -1}, [Q_shr_u] = {O_SHR32, 0, -1}, [Q_shr_l] = {O_SAR64, 0, -1}, [Q_shr_w] = {O_SHR64, 0, -1},
    [Q_lt_s] = {0, 0, C_LTS}, [Q_lt_u] = {0, 0, C_LTU}, [Q_le_s] = {0, 0, C_LES}, [Q_le_u] = {0, 0, C_LEU},
    [Q_gt_s] = {0, 0, C_GTS}, [Q_gt_u] = {0, 0, C_GTU}, [Q_ge_s] = {0, 0, C_GES}, [Q_ge_u] = {0, 0, C_GEU},
    [Q_eq] = {0, 0, C_EQ}, [Q_ne] = {0, 0, C_NE}};
static const struct { Val f; uint64_t (GLEAN_EMITTED_ABI *q)(uint64_t, uint64_t); const char *name; } OVERS[] = {
    {v_div_i, q_div_i, "div_i"}, {v_div_u, q_div_u, "div_u"}, {v_div_l, q_div_l, "div_l"}, {v_div_w, q_div_w, "div_w"},
    {v_mod_i, q_mod_i, "mod_i"}, {v_mod_u, q_mod_u, "mod_u"}, {v_mod_l, q_mod_l, "mod_l"}, {v_mod_w, q_mod_w, "mod_w"}};

static Fn **called; static size_t ncalled, ccalled;                       // the fns that are asked as calls: each is written once
static void want(Fn *f) {
    if (f->wanted) return;
    f->wanted = 1;
    if (ncalled == ccalled) { ccalled = ccalled ? ccalled * 2 : 16; called = realloc(called, sizeof *called * ccalled); if (!called) die("no room to write the machine's own code in"); }
    called[ncalled++] = f;
}
static int plain(const Node *n) { return n->f == v_num || n->f == v_var; }             // a number written down, or a name: read where it stands
static void read_plain(int r, const Node *n) { if (n->f == v_num) e_li(r, n->k); else e_ld_env(r, n->slot); }
static void gen(const Node *n, int d);
// two numbers, the first in ACC and the second in T1, each worked out in the order the walk works them out
static void pair(const Node *a, const Node *b, int d) {
    gen(a, d);
    if (plain(b)) { read_plain(T1, b); return; }
    e_st_tmp(d, ACC); gen(b, d + 1); e_mov(T1, ACC); e_ld_tmp(ACC, d);
}
// a place is asked for past what is laid or borrowed: the same stop, in the same words
static void within(const Reg *r, uint64_t n) {
    e_li(T1, n);
    const size_t fine = e_jcc(C_LTU, ACC, T1);
    e_call(h_past, "past", 3, (Arg[]){AD(r), AR(ACC), AI(n)});
    e_land(fine);
}
static int shift_of(const Reg *r) { return r->bytes == 1 ? 0 : r->bytes == 2 ? 1 : r->bytes == 4 ? 2 : 3; }
// which place of a laid register, counted along its directions: in ACC
static void which(const Reg *r, const Node *const *ix, int d) {
    for (int k = 0; k < r->dims; k++) {
        gen(ix[k], d + 1); within(r, r->dim[k]);
        if (k) { e_ld_tmp(T1, d); e_li(T2, r->dim[k]); e_op(O_MUL, T1, T2); e_op(O_ADD, ACC, T1); }
        if (k + 1 < r->dims) e_st_tmp(d, ACC);
    }
}
// where a place is: in T1
static void where(const Reg *r, const Node *const *ix, int wire, int wires, int d) {
    if (r->lent) { gen(ix[0], d); within(r, (uint64_t)wires); e_lea_env(T1, wire); e_addx(T1, ACC, 3); }
    else if (r->nest) { gen(ix[0], d); e_call(h_nest_put, "nest_put", 2, (Arg[]){AD(r), AR(ACC)}); e_mov(T1, ACC); }
    else { which(r, ix, d); e_addr(T1, r->world->mem + r->off, 'r', r->name, r->world->name); e_addx(T1, ACC, shift_of(r)); }
}
static void gen(const Node *n, int d) {
    const Val f = n->f;
    if (f == v_num) { e_li(ACC, n->k); return; }
    if (f == v_var) { e_ld_env(ACC, n->slot); return; }
    if (f == v_i32) { gen(n->a, d); e_sx32(ACC); return; }
    if (f == v_u32) { gen(n->a, d); e_zx32(ACC); return; }
    for (int i = 0; i < Q_ALL; i++) {
        const int how = QUICK[i].f == f ? 0 : QUICK[i].k == f ? 1 : QUICK[i].v == f ? 2 : QUICK[i].vk == f ? 3 : -1;
        if (how < 0) continue;
        if (how == 0) pair(n->a, n->b, d);
        else if (how == 1) { gen(n->a, d); e_li(T1, n->k); }
        else if (how == 3) { e_ld_env(ACC, n->slot); e_li(T1, n->k); }
        else if (plain(n->b)) { e_ld_env(ACC, n->slot); read_plain(T1, n->b); }
        else { gen(n->b, d); e_mov(T1, ACC); e_ld_env(ACC, n->slot); }       // the name stands where it stood: nothing the second number does writes it
        if (MEET[i].cc >= 0) { e_set(MEET[i].cc, ACC, T1); return; }
        e_op(MEET[i].op, ACC, T1);
        if (MEET[i].after == 1) e_sx32(ACC); else if (MEET[i].after == 2) e_zx32(ACC);
        return;
    }
    for (size_t i = 0; i < sizeof OVERS / sizeof *OVERS; i++) if (OVERS[i].f == f) { pair(n->a, n->b, d); e_call(OVERS[i].q, OVERS[i].name, 2, (Arg[]){AR(ACC), AR(T1)}); return; }
    if (f == v_and || f == v_or) {                                 // the second is worked out only where the first leaves the answer open
        const int both = f == v_and;
        gen(n->a, d); const size_t one = both ? e_jz(ACC) : e_jnz(ACC);
        gen(n->b, d); const size_t two = both ? e_jz(ACC) : e_jnz(ACC);
        e_li(ACC, (uint64_t)both); const size_t out = e_jmp();
        e_land(one); e_land(two); e_li(ACC, (uint64_t)!both); e_land(out);
        return;
    }
    if (f == v_not) { gen(n->a, d); e_setz(ACC); return; }
    if (f == v_neg_w || f == v_neg_i || f == v_neg_u) { gen(n->a, d); e_neg(ACC); if (f == v_neg_i) e_sx32(ACC); else if (f == v_neg_u) e_zx32(ACC); return; }
    if (f == v_inv_w || f == v_inv_u) { gen(n->a, d); e_not(ACC); if (f == v_inv_u) e_zx32(ACC); return; }
    if (f == v_if) {
        gen(n->a, d); const size_t no = e_jz(ACC);
        gen(n->b, d); const size_t out = e_jmp();
        e_land(no); gen(n->c, d); e_land(out);
        return;
    }
    if (f == v_given) { for (int i = 0; i < n->n; i++) { gen(n->ix[i], d); e_st_env(n->into[i], ACC); } gen(n->a, d); return; }
    if (f == v_call) {                                             // a frame of its own in what waits here, and the fn's code entered with it
        Fn *fn = n->fn; const int room = fn->slots > n->n ? fn->slots : n->n > 0 ? n->n : 1;
        for (int i = 0; i < n->n; i++) { gen(n->ix[i], d + room); e_st_tmp(d + i, ACC); }
        held(d + room - 1); want(fn);
        e_lea_tmp(ACC, d); e_ask(fn);
        return;
    }
    if (f == v_word1 || f == v_word2 || f == v_word3) {
        const int k = f == v_word1 ? 1 : f == v_word2 ? 2 : 3; const Node *of[3] = {n->a, n->b, n->c};
        for (int i = 0; i < k; i++) { gen(of[i], d + i); e_st_tmp(d + i, ACC); }
        for (int i = 0; i < k; i++) e_ld_tmp(T1 + i, d + i);
        for (size_t i = 0; i < sizeof WORDS / sizeof *WORDS; i++) if (WORDS[i].f == n->call) {
            e_call(WORDS[i].coded, WORDS[i].name, k, (Arg[]){AR(T1), AR(T2), AR(T3)});
            return;
        }
        die("a word of the machine has no coded entry");
        return;
    }
    if (f == v_laid1 || f == v_laid) {
        const Reg *r = n->r;
        which(r, n->ix, d); e_addr(T1, r->world->mem + r->off, 'r', r->name, r->world->name); e_addx(T1, ACC, shift_of(r)); e_ld(ACC, T1, r->bytes, r->sign);
        return;
    }
    if (f == v_nest) { gen(n->ix[0], d); e_call(h_nest_get, "nest_get", 2, (Arg[]){AD(n->r), AR(ACC)}); return; }
    if (f == v_wire) {
        gen(n->ix[0], d); within(n->r, (uint64_t)n->wires);
        e_lea_env(T1, n->wire); e_ldx8(ACC, T1, ACC); e_fit(ACC, n->r->bytes, n->r->sign);
        return;
    }
    die("%s: a number the machine's own code has no word for", M.law ? M.law : "a law");
}

// ---------------------------------------------------------------- a step, written out

static void gs(const Step *s, int d);
static void inside(const Step *s, int d) { K.deep++; gs(s, d); K.deep--; }
static void gs(const Step *s, int d) {
    const Do f = s->f;
    if (f == s_skip) return;
    if (f == s_seq) { for (int i = 0; i < s->n; i++) gs(s->s[i], d); return; }
    if (f == s_when) { mark("when", NULL, NULL); gen(s->a, d); const size_t no = e_jz(ACC); inside(s->s[0], d); e_land(no); return; }
    if (f == s_let) { mark("let", NULL, NULL); gen(s->a, d); e_st_env(s->slot, ACC); inside(s->s[0], d); return; }
    if (f == s_each) {                                             // as far as the bound goes, counted in the name's own slot
        mark("each", NULL, NULL);
        gen(s->a, d);
        if (s->a->t == I32) e_sx32(ACC); else if (s->a->t == U32) e_zx32(ACC);
        if (s->a->t == U64) { e_mov(T2, ACC); e_li(T1, 63); e_op(O_SHR64, T2, T1); const size_t fine = e_jz(T2); e_call(h_far, "far", 0, NULL); e_land(fine); }
        e_st_tmp(d, ACC);
        if (s->up) {
            e_li(ACC, 0); e_st_env(s->slot, ACC);
            const size_t top = e_here();
            e_ld_env(ACC, s->slot); e_ld_tmp(T1, d); const size_t out = e_jcc(C_GES, ACC, T1);
            inside(s->s[0], d + 1);
            e_ld_env(ACC, s->slot); e_li(T1, 1); e_op(O_ADD, ACC, T1); e_st_env(s->slot, ACC);
            e_back(top); e_land(out);
        } else {
            const size_t top = e_here();
            e_ld_tmp(ACC, d); e_li(T1, 0); const size_t out = e_jcc(C_LES, ACC, T1);
            e_li(T1, 1); e_op(O_SUB, ACC, T1); e_st_tmp(d, ACC); e_st_env(s->slot, ACC);
            inside(s->s[0], d + 1);
            e_back(top); e_land(out);
        }
        return;
    }
    if (f == s_lend) {                                             // what is lent is nothing when it is borrowed, and asked to be nothing when it is given back
        mark("lend", NULL, NULL);
        if (s->wires <= 8) { e_li(ACC, 0); for (int i = 0; i < s->wires; i++) e_st_env(s->wire + i, ACC); }
        else { e_lea_env(ACC, s->wire); e_call(h_zero, "zero", 2, (Arg[]){AR(ACC), AI(s->wires)}); }
        inside(s->s[0], d);
        if (!s->strung) { e_lea_env(ACC, s->wire); e_call(h_lent, "lent", 2, (Arg[]){AR(ACC), AI(s->wires)}); }
        return;
    }
    if (f == s_act1 || f == s_act) {
        const Reg *r = s->r; const char *what = s->act == ADD ? "add" : s->act == SUB ? "sub" : s->act == FLIP ? "flip" : "turn";
        mark(what, r->name, NULL);
        where(r, s->ix, s->wire, s->wires, d);
        if (s->act == TURN) e_li(ACC, 0);
        else if (plain(s->a)) read_plain(ACC, s->a);
        else { e_st_tmp(d, T1); gen(s->a, d + 1); e_ld_tmp(T1, d); }
        if (f == s_act) { e_call(h_act, "act", 3, (Arg[]){AS(s, what), AR(T1), AR(ACC)}); return; }
        e_ld(T2, T1, r->bytes, r->sign);                             // a whole register laid in one direction: what it held, changed, and stored
        if (s->act == TURN) e_neg(T2); else e_op(s->act == ADD ? O_ADD : s->act == SUB ? O_SUB : O_XOR, T2, ACC);
        e_call(h_store, "store", 3, (Arg[]){AD(r), AR(T1), AR(T2)});
        return;
    }
    if (f == s_swap) {
        mark("swap", s->r->name, s->q->name);
        where(s->r, s->ix, s->wire, s->wires, d); e_st_tmp(d, T1);
        where(s->q, s->jx, s->wire2, s->wires2, d + 1); e_ld_tmp(T2, d);
        e_call(h_swap, "swap", 3, (Arg[]){AS(s, "swap"), AR(T2), AR(T1)});
        return;
    }
    if (f == s_trade) {
        mark("trade", s->r->name, s->q->name);
        gen(s->a, d); e_st_tmp(d, ACC); gen(s->b, d + 2); e_st_tmp(d + 1, ACC);
        where(s->r, s->ix, s->wire, s->wires, d + 2); e_st_tmp(d + 2, T1);
        where(s->q, s->jx, s->wire2, s->wires2, d + 3); e_ld_tmp(T2, d + 2); e_lea_tmp(T3, d);
        e_call(h_trade, "trade", 4, (Arg[]){AS(s, "trade"), AR(T2), AR(T1), AR(T3)});
        return;
    }
    if (f == s_once) {
        mark("once", s->r->name, NULL);
        where(s->r, s->ix, s->wire, s->wires, d); e_st_tmp(d, T1);
        gen(s->b, d + 1); e_st_tmp(d + 1, ACC); e_ld_tmp(T1, d);
        if (s->out) {
            e_call(h_once_out, "once_out", 3, (Arg[]){AS(s, "once"), AR(T1), AR(ACC)}); const size_t no = e_jz(ACC);
            gen(s->a, d + 2); const size_t nor = e_jz(ACC);
            e_ld_tmp(T1, d); e_ld_tmp(T2, d + 1); e_call(h_strike, "strike", 3, (Arg[]){AS(s, "once"), AR(T1), AR(T2)});
            inside(s->s[0], d + 2);
            e_land(no); e_land(nor);
            return;
        }
        e_call(h_once_back, "once_back", 3, (Arg[]){AS(s, "once"), AR(T1), AR(ACC)}); e_st_tmp(d + 1, ACC);
        e_li(T1, 1); const size_t other = e_jcc(C_NE, ACC, T1);
        inside(s->s[0], d + 2);
        where(s->r, s->ix, s->wire, s->wires, d + 2);                // the place again: what the block did may have moved it
        e_call(h_strike, "strike", 3, (Arg[]){AS(s, "once"), AR(T1), AI(s->z)});
        gen(s->a, d + 2); e_call(h_ask, "ask", 1, (Arg[]){AR(ACC)});
        const size_t out = e_jmp();
        e_land(other);
        e_ld_tmp(ACC, d + 1); const size_t neither = e_jz(ACC);
        gen(s->a, d + 2); e_setz(ACC); e_call(h_ask, "ask", 1, (Arg[]){AR(ACC)});
        e_land(neither); e_land(out);
        return;
    }
    die("%s: a step the machine's own code has no word for", M.law ? M.law : "a law");
}

// ---------------------------------------------------------------- a program, written out and laid where it runs

#if defined(GLEAN_WIN_SYSV)
static void code_free(void *memory) {
    if (!VirtualFree(memory, 0, MEM_RELEASE)) die("windows could not release the machine's code");
}

static int code_pages(const void *memory, DWORD protection) {
    MEMORY_BASIC_INFORMATION info;
    return VirtualQuery(memory, &info, sizeof info) == sizeof info && info.Protect == protection && info.RegionSize >= K.n;
}

static void code_release(void) {
    if (!K.runs) return;
    for (size_t i = 0; i < nlaws; i++) laws[i].code = laws[i].code_back = NULL;
    code_free(K.runs);
    K.runs = NULL;
}
#endif

static void *lay(void) {
#if defined(GLEAN_WIN_SYSV)
    void *m = VirtualAlloc(NULL, K.n, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (!m) return NULL;
    if (!code_pages(m, PAGE_READWRITE)) { code_free(m); return NULL; }
    memcpy(m, K.b, K.n);
    DWORD before = 0;
    if (!VirtualProtect(m, K.n, PAGE_EXECUTE_READ, &before) || before != PAGE_READWRITE ||
        !FlushInstructionCache(GetCurrentProcess(), m, K.n) || !code_pages(m, PAGE_EXECUTE_READ)) {
        code_free(m);
        return NULL;
    }
#ifdef GLEAN_STACK_OBSERVE
    fprintf(stderr, "windows code: read-write copy, then read-execute after flush\n");
#endif
#elif defined(__APPLE__) && defined(__aarch64__)
    void *m = mmap(NULL, K.n, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) return NULL;
    pthread_jit_write_protect_np(0); memcpy(m, K.b, K.n); pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, K.n);
#else
    void *m = mmap(NULL, K.n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (m == MAP_FAILED) return NULL;
    memcpy(m, K.b, K.n);
    if (mprotect(m, K.n, PROT_READ | PROT_EXEC)) { munmap(m, K.n); return NULL; }
#if defined(__aarch64__)
    __builtin___clear_cache((char *)m, (char *)m + K.n);
#endif
#endif
    return m;
}
static size_t write_law(const Step *s, size_t *bytes) {
    const size_t at = K.n; K.top = 0; K.deep = 0;
    const size_t site = e_enter(); gs(s, 0); e_leave(site, 0);
    *bytes = K.n - at;
    return at;
}
// a fn that asks itself: the stack is looked at, the asking is counted as one deeper, and it is one less deep when its number is given
static void write_fn(Fn *f) {
    f->at = K.n; K.top = 0; K.deep = 0;
    const size_t site = e_enter();
    e_guard(&M.floor, h_roomless);
    e_addr(T1, &M.open, 'm', "open", NULL); e_ld(ACC, T1, 8, 0); e_li(T2, ASKS);
    const size_t fine = e_jcc(C_LTU, ACC, T2); e_call(h_deep, "deep", 0, NULL); e_land(fine);
    e_li(T2, 1); e_op(O_ADD, ACC, T2); e_st8(T1, ACC);
    gen(f->body, 0);
    e_addr(T1, &M.open, 'm', "open", NULL); e_ld(T2, T1, 8, 0); e_li(T3, 1); e_op(O_SUB, T2, T3); e_st8(T1, T2);
    e_leave(site, 1);
    f->bytes = K.n - f->at;
}
static int code_program(void) {
    K.n = 0; K.sites = K.marks = K.asks = 0; ncalled = 0;
    for (size_t i = 0; i < nlaws; i++) {
        M.law = laws[i].name;
        laws[i].at = write_law(laws[i].step, &laws[i].bytes); laws[i].at_back = write_law(laws[i].back, &laws[i].bytes_back);
    }
    for (size_t i = 0; i < ncalled; i++) { M.law = called[i]->name; write_fn(called[i]); }      // a fn may ask others: the list grows as it is read
    M.law = NULL;
    for (size_t i = 0; i < K.asks; i++) code_enters(&K.ask[i]);
    if (!K.n) { K.why = "there is no law to write"; return 0; }
    unsigned char *m = lay();
    if (!m) { K.why = "the system gives the machine no room that may be run"; return 0; }
    K.laid = K.n; K.runs = m;
    for (size_t i = 0; i < nlaws; i++) { laws[i].code = (Code)(uintptr_t)(m + laws[i].at); laws[i].code_back = (Code)(uintptr_t)(m + laws[i].at_back); }
    return 1;
}
static const char *code_why(void) { return K.why ? K.why : "the laws were not written"; }
static size_t code_bytes(void) { return K.laid; }
static const char *code_for(void) { return CODE_FOR; }
// what was written, with every address read as nothing: the same bytes wherever the machine is laid. they are kept in a file
// where one is named
static char *code_seen(const char *to) {
    uint8_t *b = need(K.n + 1); memcpy(b, K.b, K.n);
    for (size_t i = 0; i < K.sites; i++) code_blank(b, &K.site[i]);
    char *s = sha_of(b, K.n);
    if (to) spit(to, b, K.n);
    free(b);
    return s;
}
// the code, said: how many bytes each law is out and back, where the code of each step begins, and where each address stands
static void code_said(const char *to) {
    static const char *whose[] = {['w'] = "a word of the machine", ['r'] = "where a register stands", ['d'] = "a register, described", ['s'] = "a step, described", ['m'] = "the machine's own count"};
    size_t next = 0, addr = 0;
    printf("the code is for %s: %zu law%s and %zu fn%s in %zu bytes\n", CODE_FOR, nlaws, nlaws == 1 ? "" : "s", ncalled, ncalled == 1 ? "" : "s", K.n);
    for (size_t i = 0; i < 2 * nlaws + ncalled; i++) {
        const int law = i < 2 * nlaws; const Law *l = law ? &laws[i / 2] : NULL; const Fn *f = law ? NULL : called[i - 2 * nlaws];
        const size_t at = law ? (i % 2 ? l->at_back : l->at) : f->at, bytes = law ? (i % 2 ? l->bytes_back : l->bytes) : f->bytes;
        if (law) printf("law %s, %s: %zu bytes at %zu\n", l->name, i % 2 ? "back" : "out", bytes, at);
        else printf("fn %s: %zu bytes at %zu\n", f->name, bytes, at);
        for (; next < K.marks && K.mark[next].at < at + bytes; next++) {
            const Mark *k = &K.mark[next];
            printf("  %*sat %zu: %s%s%s%s%s\n", 2 * k->deep, "", k->at, k->what, k->name ? " " : "", k->name ? k->name : "", k->with ? " and " : "", k->with ? k->with : "");
        }
        for (; addr < K.sites && K.site[addr].at < at + bytes; addr++) {
            const Site *s = &K.site[addr];
            printf("  address at %zu: %s, %s%s%s\n", s->at, whose[(unsigned char)s->kind], s->name ? s->name : "", s->of ? " of " : "", s->of ? s->of : "");
        }
    }
    char *seen = code_seen(to);
    if (to) printf("the bytes are kept in %s, with every address read as nothing\n", to);
    printf("the code: %zu bytes for %s, %zu addresses, sha256 %s with every address read as nothing\n", K.n, CODE_FOR, K.sites, seen);
    free(seen);
}
#else
static int code_program(void) { return 0; }
static const char *code_why(void) { return "this processor is not one glean writes code for"; }
static size_t code_bytes(void) { return 0; }
static const char *code_for(void) { return "no processor"; }
static void code_said(const char *to) { (void)to; printf("the code: this processor is not one glean writes code for, and the laws are walked\n"); }
#endif
