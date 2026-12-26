#ifndef GLEAN_BARE_STDLIB_H
#define GLEAN_BARE_STDLIB_H
#include <stddef.h>
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
long long strtoll(const char *, char **, int);
unsigned long long strtoull(const char *, char **, int);
double strtod(const char *, char **);
int atoi(const char *);
_Noreturn void abort(void);
_Noreturn void exit(int);
#endif
