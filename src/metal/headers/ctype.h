#ifndef GLEAN_BARE_CTYPE_H
#define GLEAN_BARE_CTYPE_H
static inline int isdigit(int c) { return c >= '0' && c <= '9'; }
static inline int tolower(int c) { return c >= 'A' && c <= 'Z' ? c + 'a' - 'A' : c; }
static inline int isxdigit(int c) { return isdigit(c) || (tolower(c) >= 'a' && tolower(c) <= 'f'); }
#endif
