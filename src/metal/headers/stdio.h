#ifndef GLEAN_BARE_STDIO_H
#define GLEAN_BARE_STDIO_H
#include <stdarg.h>
#include <stddef.h>
typedef struct File FILE;
extern FILE *const stdout;
extern FILE *const stderr;
int printf(const char *, ...);
int fprintf(FILE *, const char *, ...);
int vfprintf(FILE *, const char *, va_list);
int vsnprintf(char *, size_t, const char *, va_list);
int fputc(int, FILE *);
int fflush(FILE *);
size_t fwrite(const void *, size_t, size_t, FILE *);
size_t fread(void *, size_t, size_t, FILE *);
int fseek(FILE *, long, int);
#define SEEK_SET 0
#endif
