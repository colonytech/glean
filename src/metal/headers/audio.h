#ifndef GLEAN_BARE_AUDIO_H
#define GLEAN_BARE_AUDIO_H
#include <stddef.h>
#include <stdio.h>
#ifdef GLEAN_BRIDGE_BOARD
enum { pcm_frames = 400, pcm_channels = 1 };
#else
enum { pcm_frames = 800, pcm_channels = 2 };
#endif
enum { pcm_sample_bytes = 2, pcm_period = pcm_frames * pcm_channels * pcm_sample_bytes };
int audio_open(void);
int audio_submit(const void *samples, size_t bytes);
int audio_close(void);
FILE *sound_stream(void);
#endif
