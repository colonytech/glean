// The panel stays behind the user's windows and accepts no events.
#import <AppKit/AppKit.h>
#import <AudioToolbox/AudioToolbox.h>
#include <stdatomic.h>

static NSAutoreleasePool *pool;
static NSPanel *panel;
static NSBitmapImageRep *frame;
static NSImageView *view;
static AudioQueueRef audio;
static AudioQueueBufferRef band;
static atomic_bool done;

static void played(void *context, AudioQueueRef q, AudioQueueBufferRef b) {
    (void)context; (void)q; (void)b;
    atomic_store(&done,1);
}

static const char *host_close(void) {
    OSStatus status = audio ? AudioQueueDispose(audio, true) : 0;
    [panel orderOut:nil];
    [panel close];
    [panel release];
    [view release];
    [frame release];
    [pool drain];
    return status ? "could not release the playback device" : NULL;
}

static const char *host_open(void) {
    pool = [[NSAutoreleasePool alloc] init];
    [NSApplication sharedApplication];
    [NSApp setActivationPolicy:NSApplicationActivationPolicyProhibited];
    if (![NSScreen screens].count) return "no active macOS display";
    NSRect box = NSMakeRect(0,0,128,72);
    panel = [[NSPanel alloc] initWithContentRect:box
             styleMask:NSWindowStyleMaskBorderless | NSWindowStyleMaskNonactivatingPanel
             backing:NSBackingStoreBuffered defer:NO];
    panel.releasedWhenClosed = NO;
    panel.ignoresMouseEvents = YES;
    panel.hidesOnDeactivate = NO;
    panel.hasShadow = NO;
    panel.animationBehavior = NSWindowAnimationBehaviorNone;
    frame = [[NSBitmapImageRep alloc] initWithBitmapDataPlanes:NULL pixelsWide:128 pixelsHigh:72
             bitsPerSample:8 samplesPerPixel:4 hasAlpha:YES isPlanar:NO colorSpaceName:NSDeviceRGBColorSpace
             bytesPerRow:512 bitsPerPixel:32];
    view = [[NSImageView alloc] initWithFrame:box];
    if (!panel || !frame.bitmapData || !view) return "could not create a display plane";
    panel.contentView = view;
    [panel orderBack:nil];
    if (!panel.visible || !panel.screen) return "could not present the macOS panel";
    AudioStreamBasicDescription format = {48000,kAudioFormatLinearPCM,
        kLinearPCMFormatFlagIsSignedInteger | kLinearPCMFormatFlagIsPacked,4,1,4,2,16,0};
    if (AudioQueueNewOutput(&format,played,NULL,NULL,NULL,0,&audio) ||
        AudioQueueAllocateBuffer(audio,3200,&band)) return "could not open stereo playback";
    return NULL;
}

static const char *host_touch(void *plane) {
    NSPoint here = [NSEvent mouseLocation];
    for (NSScreen *screen in [NSScreen screens]) {
        NSRect rect = screen.frame;
        if (!NSPointInRect(here,rect)) continue;
        uint32_t x = (uint32_t)((here.x - NSMinX(rect)) * (128*256) / rect.size.width);
        uint32_t y = (uint32_t)((here.y - NSMinY(rect)) * (72*256) / rect.size.height);
        if (x >= 128*256 || y >= 72*256) break;
        uint32_t glass[64] = {x,72*256-1-y,1,(uint32_t)([NSEvent pressedMouseButtons] & 1)};
        memcpy(plane,glass,sizeof glass);
        return NULL;
    }
    return "the pointer has no display";
}

static const char *host_light(const void *plane) {
    @autoreleasepool {
        unsigned char *rgba = frame.bitmapData;
        for (size_t i=0;i<128*72;i++) {
            uint32_t pixel;
            memcpy(&pixel,(const unsigned char *)plane+4*i,4);
            rgba[4*i] = (unsigned char)(pixel >> 2);
            rgba[4*i+1] = (unsigned char)(pixel >> 12);
            rgba[4*i+2] = (unsigned char)(pixel >> 22);
            rgba[4*i+3] = 255;
        }
        NSImage *image = [[NSImage alloc] initWithSize:NSMakeSize(128,72)];
        [image addRepresentation:frame];
        view.image = image;
        [image release];
        [view display];
        if (!panel.visible || !panel.screen || !view.image) return "the display is unavailable";
    }
    return NULL;
}

static const char *host_sound(const void *plane) {
    memcpy(band->mAudioData,plane,3200);
    band->mAudioDataByteSize = 3200;
    atomic_store(&done,0);
    if (AudioQueueEnqueueBuffer(audio,band,0,NULL) || AudioQueueStart(audio,NULL))
        return "could not play a band";
    for (int k=0;k<5000 && !atomic_load(&done);k++) [NSThread sleepForTimeInterval:0.001];
    return atomic_load(&done) ? NULL : "playback did not return a band";
}
