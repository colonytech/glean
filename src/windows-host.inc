// Windows device boundary for the stage. Keep the window, the held point and the playback
// buffer on the runner's thread. Only the law supplies pixels and samples.
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <mmsystem.h>
#include <stdint.h>
#include <string.h>

enum { WIN_COLS = 128, WIN_ROWS = 72, WIN_FRAMES = 800 };
static const WCHAR win_class[] = L"glean.stage";
static struct {
    ATOM registered;
    HWND window;
    uint32_t pixels[WIN_COLS * WIN_ROWS];
    int painted;
    HANDLE finished;
    HWAVEOUT output;
    WAVEHDR band;
    int16_t samples[WIN_FRAMES * 2];
} win_stage;

static LRESULT CALLBACK win_paint(HWND window, UINT message, WPARAM w, LPARAM l) {
    if (message == WM_NCHITTEST) return HTTRANSPARENT;
    if (message == WM_MOUSEACTIVATE) return MA_NOACTIVATEANDEAT;
    if (message != WM_PAINT) return DefWindowProcW(window, message, w, l);
    BITMAPINFO image = {0};
    image.bmiHeader.biSize = sizeof image.bmiHeader;
    image.bmiHeader.biWidth = WIN_COLS;
    image.bmiHeader.biHeight = -WIN_ROWS;    // the first row of the stage is the top of the window
    image.bmiHeader.biPlanes = 1;
    image.bmiHeader.biBitCount = 32;
    image.bmiHeader.biCompression = BI_RGB;
    PAINTSTRUCT paint;
    HDC dc = BeginPaint(window, &paint);
    if (dc) {
        int rows = SetDIBitsToDevice(dc, 0, 0, WIN_COLS, WIN_ROWS, 0, 0, 0, WIN_ROWS,
                                     win_stage.pixels, &image, DIB_RGB_COLORS);
        BOOL done = GdiFlush();
        win_stage.painted = EndPaint(window, &paint) && done && rows == WIN_ROWS;
    }
    return 0;
}

static const char *host_close(void) {
    const char *error = NULL;
    if (win_stage.output) {
        if ((win_stage.band.dwFlags & WHDR_INQUEUE) && waveOutReset(win_stage.output))
            error = "waveOut could not return the pending band";
        if ((win_stage.band.dwFlags & WHDR_PREPARED) &&
            waveOutUnprepareHeader(win_stage.output, &win_stage.band, sizeof win_stage.band))
            error = "waveOut could not release the playback buffer";
        if (waveOutClose(win_stage.output)) error = "waveOut could not close the device";
        else win_stage.output = NULL;
    }
    if (win_stage.finished && !win_stage.output) {
        if (!CloseHandle(win_stage.finished)) error = "the playback event could not be closed";
        else win_stage.finished = NULL;
    }
    if (win_stage.window) {
        if (!DestroyWindow(win_stage.window)) error = "the stage window could not be closed";
        else win_stage.window = NULL;
    }
    if (win_stage.registered) {
        if (!UnregisterClassW(win_class, GetModuleHandleW(NULL))) error = "the stage class is still in use";
        else win_stage.registered = 0;
    }
    return error;
}

static const char *host_open(void) {
    if (win_stage.registered || win_stage.finished) return "the stage is already open";
    WNDCLASSW wc = {0};
    wc.lpfnWndProc = win_paint;
    wc.hInstance = GetModuleHandleW(NULL);
    wc.lpszClassName = win_class;
    win_stage.registered = RegisterClassW(&wc);
    if (!win_stage.registered) return "Windows could not register the stage window";
    const char *error = "Windows could not open the stage window";
    win_stage.window = CreateWindowExW(WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW | WS_EX_TRANSPARENT,
        win_class, L"glean", WS_POPUP, 0, 0, WIN_COLS, WIN_ROWS, NULL, NULL, wc.hInstance, NULL);
    if (!win_stage.window) goto fail;
    error = "Windows could not create a playback event";
    win_stage.finished = CreateEventW(NULL, FALSE, FALSE, NULL);
    if (!win_stage.finished) goto fail;
    WAVEFORMATEX format = {WAVE_FORMAT_PCM, 2, 48000, 48000 * 4, 4, 16, 0};
    error = "waveOut could not open 48000 Hz signed 16 bit stereo playback";
    if (waveOutOpen(&win_stage.output, WAVE_MAPPER, &format, (DWORD_PTR)win_stage.finished,
                    0, CALLBACK_EVENT)) goto fail;
    win_stage.band = (WAVEHDR){.lpData = (LPSTR)win_stage.samples, .dwBufferLength = sizeof win_stage.samples};
    error = "waveOut could not prepare the playback buffer";
    if (waveOutPrepareHeader(win_stage.output, &win_stage.band, sizeof win_stage.band)) goto fail;
    memset(win_stage.pixels, 0, sizeof win_stage.pixels);
    error = "Windows could not show the stage without changing focus";
    if (!SetWindowPos(win_stage.window, HWND_BOTTOM, 0, 0, WIN_COLS, WIN_ROWS,
                      SWP_NOACTIVATE | SWP_SHOWWINDOW)) goto fail;
    return NULL;
fail:
    host_close();
    return error;
}

static const char *host_touch(void *plane) {
    POINT point;
    if (!GetCursorPos(&point)) return "Windows could not sample the pointer";
    const int down = (GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0;
    const int64_t x = (int64_t)point.x - GetSystemMetrics(SM_XVIRTUALSCREEN);
    const int64_t y = (int64_t)point.y - GetSystemMetrics(SM_YVIRTUALSCREEN);
    const int width = GetSystemMetrics(SM_CXVIRTUALSCREEN), height = GetSystemMetrics(SM_CYVIRTUALSCREEN);
    if (x < 0 || x >= width || y < 0 || y >= height) return "the pointer is outside the Windows desktop";
    const int32_t glass[16][4] = {{(int32_t)(x * WIN_COLS * 256 / width),
                                    (int32_t)(y * WIN_ROWS * 256 / height), 1, down}};
    memcpy(plane, glass, sizeof glass);
    return NULL;
}

static const char *host_light(const void *plane) {
    for (size_t i = 0; i < WIN_COLS * WIN_ROWS; ++i) {
        uint32_t pixel;
        memcpy(&pixel, (const unsigned char *)plane + sizeof pixel * i, sizeof pixel);
        win_stage.pixels[i] = (((pixel >> 2) & 255u) << 16) |
                              (((pixel >> 12) & 255u) << 8) | ((pixel >> 22) & 255u);
    }
    win_stage.painted = 0;
    if (!RedrawWindow(win_stage.window, NULL, NULL, RDW_INVALIDATE | RDW_UPDATENOW) || !win_stage.painted)
        return "Windows did not paint the whole stage";
    return NULL;
}

static const char *host_sound(const void *plane) {
    // waveOut owns this copy until the band has played. An event can also report device open.
    if (!ResetEvent(win_stage.finished)) return "Windows could not arm the playback event";
    memcpy(win_stage.samples, plane, sizeof win_stage.samples);
    if (waveOutWrite(win_stage.output, &win_stage.band, sizeof win_stage.band))
        return "waveOut refused the band";
    if (WaitForSingleObject(win_stage.finished, 5000) != WAIT_OBJECT_0 ||
        !(win_stage.band.dwFlags & WHDR_DONE) || (win_stage.band.dwFlags & WHDR_INQUEUE))
        return "waveOut did not finish the band";
    return NULL;
}
