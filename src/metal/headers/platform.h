#ifndef GLEAN_BARE_PLATFORM_H
#define GLEAN_BARE_PLATFORM_H
#include <stddef.h>
void uart_start(void);
void uart_drain(void);
size_t arena_committed(void);
#endif
