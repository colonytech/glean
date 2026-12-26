#ifndef GLEAN_BARE_TABLET_H
#define GLEAN_BARE_TABLET_H
#include <stddef.h>
#include <stdio.h>
int tablet_open(void);
int tablet_read(void *to, size_t bytes);
void tablet_close(void);
FILE *touch_stream(void);
#endif
