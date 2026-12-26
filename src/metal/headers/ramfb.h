#ifndef GLEAN_BARE_RAMFB_H
#define GLEAN_BARE_RAMFB_H
#include <stddef.h>
#include <stdio.h>
#ifdef GLEAN_BRIDGE_BOARD
enum { ramfb_width = 64, ramfb_height = 36 };
#else
enum { ramfb_width = 128, ramfb_height = 72 };
#endif
enum { ramfb_stride = ramfb_width * 4 };
int ramfb_open(void);
int ramfb_submit(const void *plane, size_t bytes);
FILE *light_stream(void);
#endif
