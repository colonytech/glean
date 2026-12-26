#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "platform.h"
#include "audio.h"
#include "ramfb.h"
#include "tablet.h"

static volatile uint32_t *uart(uintptr_t offset) {
    return (volatile uint32_t *)(UINT64_C(0x09000000) + offset);
}

void uart_start(void) {
    *uart(0x30) = 0;
    *uart(0x44) = 0x7ff;
    *uart(0x24) = 13;
    *uart(0x28) = 1;
    *uart(0x2c) = 0x70;
    *uart(0x30) = 0x301;
}

void uart_drain(void) {
    while (*uart(0x18) & 8) {}
}

int fputc(int ch, FILE *file) {
    (void)file;
    while (*uart(0x18) & 0x20) {}
    *uart(0) = (unsigned char)ch;
    return (unsigned char)ch;
}

int fflush(FILE *file) {
    (void)file;
    uart_drain();
    return 0;
}

struct File { int designated; };
static FILE console, optical, touch, sound;
FILE *light_stream(void) { return &optical; }
FILE *touch_stream(void) { return &touch; }
FILE *sound_stream(void) { return &sound; }

size_t fwrite(const void *source, size_t width, size_t count, FILE *stream) {
    if (width != 1) return 0;
    if (stream == &optical && ramfb_submit(source, count)) return count;
    if (stream == &sound && audio_submit(source, count)) return count;
    return 0;
}

size_t fread(void *to, size_t width, size_t count, FILE *stream) {
    if (stream != &touch || width != 1 || !tablet_read(to, count)) return 0;
    return count;
}

int fseek(FILE *stream, long offset, int way) {
    return stream == &touch && offset == 0 && way == SEEK_SET ? 0 : -1;
}
FILE *const stdout = &console;
FILE *const stderr = &console;

void *memcpy(void *to, const void *from, size_t size) {
    unsigned char *target = to;
    const unsigned char *source = from;
    for (size_t i = 0; i < size; ++i) target[i] = source[i];
    return to;
}

void *memset(void *to, int value, size_t size) {
    unsigned char *target = to;
    for (size_t i = 0; i < size; ++i) target[i] = (unsigned char)value;
    return to;
}

int memcmp(const void *left, const void *right, size_t size) {
    const unsigned char *a = left, *b = right;
    for (size_t i = 0; i < size; ++i) if (a[i] != b[i]) return (int)a[i] - (int)b[i];
    return 0;
}

size_t strlen(const char *text) {
    const char *end = text;
    while (*end) ++end;
    return (size_t)(end - text);
}

char *strchr(const char *text, int value) {
    for (; *text; ++text) if ((unsigned char)*text == (unsigned char)value) return (char *)text;
    return (unsigned char)value ? NULL : (char *)text;
}

int strncmp(const char *a, const char *b, size_t size) {
    for (size_t i = 0; i < size; ++i) {
        if (a[i] != b[i]) return (unsigned char)a[i] - (unsigned char)b[i];
        if (!a[i]) break;
    }
    return 0;
}

int strcmp(const char *a, const char *b) {
    return strncmp(a, b, SIZE_MAX);
}

typedef struct {
    _Alignas(16) size_t size;
} Lease;

static _Alignas(16) unsigned char arena[GLEAN_ARENA_MIB * 1024 * 1024];
static size_t occupied;

static void *take(size_t size) {
    const size_t first = (occupied + 15) / 16 * 16;
    if (first > sizeof arena - sizeof(Lease) || size > sizeof arena - first - sizeof(Lease)) return NULL;
    Lease *lease = (Lease *)(arena + first);
    lease->size = size;
    occupied = first + sizeof(Lease) + size;
    return lease + 1;
}

size_t arena_committed(void) {
    return occupied;
}

void *calloc(size_t count, size_t width) {
    if (width && count > SIZE_MAX / width) return NULL;
    const size_t size = count * width;
    return take(size ? size : 1);
}

void free(void *address) {
    if (address) {
        Lease *lease = (Lease *)address - 1;
        memset(lease, 0, sizeof *lease + lease->size);
    }
}

void *realloc(void *old, size_t size) {
    if (!size) { free(old); return NULL; }
    void *next = take(size);
    if (next && old) {
        const Lease *lease = (const Lease *)old - 1;
        memcpy(next, old, lease->size < size ? lease->size : size);
        free(old);
    }
    return next;
}

int errno;

static unsigned long long digits(const char *s, const char **past, unsigned long long maximum) {
    unsigned long long number = 0;
    while (isdigit((unsigned char)*s)) {
        const unsigned digit = (unsigned)(*s - '0');
        if (number > (maximum - digit) / 10) {
            errno = ERANGE;
            number = maximum;
        } else {
            number = number * 10 + digit;
        }
        ++s;
    }
    *past = s;
    return number;
}

unsigned long long strtoull(const char *text, char **end, int radix) {
    if (radix != 10) abort();
    const int negative = *text == '-';
    const char *start = text + (negative || *text == '+'), *past;
    const unsigned long long number = digits(start, &past, ULLONG_MAX);
    if (end) *end = (char *)(past == start ? text : past);
    return negative && !errno ? 0ULL - number : number;
}

long long strtoll(const char *text, char **end, int radix) {
    if (radix != 10) abort();
    const int negative = *text == '-';
    const char *start = text + (negative || *text == '+'), *past;
    const unsigned long long number = digits(start, &past, (unsigned long long)LLONG_MAX + (unsigned)negative);
    if (end) *end = (char *)(past == start ? text : past);
    if (!negative) return (long long)number;
    return number == (unsigned long long)LLONG_MAX + 1 ? LLONG_MIN : -(long long)number;
}

int atoi(const char *text) { return (int)strtoll(text, NULL, 10); }

double strtod(const char *text, char **end) {
    const int negative = *text == '-';
    const char *p = text + negative;
    double number = 0;
    for (; isdigit((unsigned char)*p); ++p) number = number * 10 + (*p - '0');
    if (*p) {
        fprintf(stderr, "glean metal journey: only integer json numerals are admitted by this board\n");
        exit(2);
    }
    if (end) *end = (char *)p;
    return negative ? -number : number;
}

typedef struct {
    FILE *file;
    char *text;
    size_t room;
    size_t written;
} Output;

static void emit(Output *out, int ch) {
    if (out->file) fputc(ch, out->file);
    else if (out->room && out->written < out->room - 1) out->text[out->written] = (char)ch;
    ++out->written;
}

static void number(Output *out, unsigned long long value, unsigned radix, unsigned width, int pad) {
    char backward[24];
    size_t size = 0;
    do {
        const unsigned digit = (unsigned)(value % radix);
        backward[size++] = "0123456789abcdef"[digit];
        value /= radix;
    } while (value);
    for (unsigned i = (unsigned)size; i < width; ++i) emit(out, pad);
    while (size) emit(out, backward[--size]);
}

static int format(Output *out, const char *pattern, va_list args) {
    while (*pattern) {
        if (*pattern != '%') { emit(out, *pattern++); continue; }
        ++pattern;
        int pad = ' ';
        if (*pattern == '0') { pad = '0'; ++pattern; }
        unsigned width = 0;
        while (isdigit((unsigned char)*pattern)) width = width * 10 + (unsigned)(*pattern++ - '0');
        unsigned longs = 0;
        while (*pattern == 'l') { ++longs; ++pattern; }
        const int size = *pattern == 'z';
        if (size) ++pattern;
        const int kind = *pattern++;
        if (kind == 's') {
            const char *text = va_arg(args, const char *);
            if (!text) text = "(null)";
            for (; *text; ++text) emit(out, *text);
        } else if (kind == 'c') {
            emit(out, va_arg(args, int));
        } else if (kind == '%') {
            emit(out, '%');
        } else if (kind == 'd') {
            const long long value = longs == 2 ? va_arg(args, long long) :
                                   longs == 1 ? va_arg(args, long) : va_arg(args, int);
            if (value < 0) { emit(out, '-'); if (width) --width; }
            number(out, value < 0 ? 0ULL - (unsigned long long)value : (unsigned long long)value,
                   10, width, pad);
        } else if (kind == 'u' || kind == 'x') {
            const unsigned long long value = size ? va_arg(args, size_t) :
                longs == 2 ? va_arg(args, unsigned long long) :
                longs == 1 ? va_arg(args, unsigned long) : va_arg(args, unsigned int);
            number(out, value, kind == 'x' ? 16 : 10, width, pad);
        } else {
            abort();
        }
    }
    if (out->room) out->text[out->written < out->room ? out->written : out->room - 1] = 0;
    return (int)out->written;
}

int vsnprintf(char *text, size_t size, const char *pattern, va_list args) {
    Output out = {.text = text, .room = size};
    return format(&out, pattern, args);
}

int vfprintf(FILE *file, const char *pattern, va_list args) {
    Output out = {.file = file};
    return format(&out, pattern, args);
}

int fprintf(FILE *file, const char *pattern, ...) {
    va_list args;
    va_start(args, pattern);
    const int written = vfprintf(file, pattern, args);
    va_end(args);
    return written;
}

int printf(const char *pattern, ...) {
    va_list args;
    va_start(args, pattern);
    const int written = vfprintf(stdout, pattern, args);
    va_end(args);
    return written;
}

_Noreturn void exit(int status) {
    if (status) printf("glean metal journey: refused %d\n", status);
    uart_drain();
    register unsigned long long function asm("x0") = 0x84000008;
    asm volatile("hvc #0" : "+r"(function) : : "memory");
    for (;;) asm volatile("wfe");
}

_Noreturn void abort(void) {
    exit(2);
}
