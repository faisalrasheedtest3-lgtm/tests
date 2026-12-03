"""
Smart Screen Recorder (Windows) - local web UI
-----------------------------------------------
Run via run.bat. A small local server starts and your browser opens the control panel.

KEEP RULE (applied to the final video):
  * Pen / pointer activity -> that portion is kept, even if you are silent.
  * No pen activity        -> that portion is kept ONLY if you are speaking.
  * Everything else (no pen + no voice) is trimmed out.
  * Every kept portion gets 0.2 s extra before and after (adjustable in the UI).

Global hotkey F10 also stops a recording (handy when the browser isn't in front).
"""
import argparse
import ctypes
import ctypes.wintypes as wt
import datetime
import json
import math
import mimetypes
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import webbrowser
import wave
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from types import SimpleNamespace
from urllib.parse import urlparse, parse_qs

try:  # real pixel coordinates on HiDPI screens
    ctypes.windll.shcore.SetProcessDpiAwareness(2)
except Exception:
    try:
        ctypes.windll.user32.SetProcessDPIAware()
    except Exception:
        pass

try:
    import cv2
    import mss
    import numpy as np
    import sounddevice as sd
    from pynput import keyboard, mouse
except ImportError as e:
    sys.exit(f"Missing package: {e.name}. Run run.bat (it installs everything).")

AUTO_ERR = ""
try:  # optional: needed to list / switch browser tabs
    import uiautomation as auto
except Exception as e:
    auto = None
    AUTO_ERR = f"{type(e).__name__}: {e}"
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_DIR = os.path.join(HERE, "recordings")
SESS_DIR = os.path.join(OUT_DIR, "_sessions")   # raw takes kept while you fix marked mistakes
user32 = ctypes.windll.user32
dwmapi = ctypes.windll.dwmapi
user32.GetAsyncKeyState.restype = ctypes.c_short


# --------------------------------------------------------------------------
# Windows helpers
# --------------------------------------------------------------------------
def list_windows():
    out = []
    proc = ctypes.WINFUNCTYPE(wt.BOOL, wt.HWND, wt.LPARAM)

    def cb(hwnd, _):
        if user32.IsWindowVisible(hwnd) and not user32.IsIconic(hwnd):
            n = user32.GetWindowTextLengthW(hwnd)
            if n > 0:
                buf = ctypes.create_unicode_buffer(n + 1)
                user32.GetWindowTextW(hwnd, buf, n + 1)
                out.append({"hwnd": int(hwnd), "title": buf.value})
        return True

    user32.EnumWindows(proc(cb), 0)
    return out


def window_rect(hwnd):
    r = wt.RECT()
    if dwmapi.DwmGetWindowAttribute(hwnd, 9, ctypes.byref(r), ctypes.sizeof(r)) != 0:  # extended frame bounds
        user32.GetWindowRect(hwnd, ctypes.byref(r))
    return r.left, r.top, r.right, r.bottom


# --------------------------------------------------------------------------
# Browser tab helpers (Chrome / Edge / Brave ... via Windows UI Automation)
# --------------------------------------------------------------------------
k32 = ctypes.WinDLL("kernel32", use_last_error=True)
k32.OpenProcess.restype = wt.HANDLE
k32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
k32.QueryFullProcessImageNameW.argtypes = [wt.HANDLE, wt.DWORD, wt.LPWSTR, ctypes.POINTER(wt.DWORD)]
k32.CloseHandle.argtypes = [wt.HANDLE]

BROWSERS = {"chrome.exe": "Chrome", "msedge.exe": "Edge", "brave.exe": "Brave",
            "vivaldi.exe": "Vivaldi", "opera.exe": "Opera"}
_uia_lock = threading.Lock()


def proc_name(hwnd):
    pid = wt.DWORD()
    user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
    h = k32.OpenProcess(0x1000, False, pid.value)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not h:
        return ""
    try:
        buf = ctypes.create_unicode_buffer(520)
        n = wt.DWORD(520)
        ok = k32.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(n))
        return os.path.basename(buf.value).lower() if ok else ""
    finally:
        k32.CloseHandle(h)


def browser_windows():
    res = []
    proc = ctypes.WINFUNCTYPE(wt.BOOL, wt.HWND, wt.LPARAM)

    def cb(hwnd, _):
        if user32.IsWindowVisible(hwnd) and user32.GetWindowTextLengthW(hwnd) > 0:
            cls = ctypes.create_unicode_buffer(256)
            user32.GetClassNameW(hwnd, cls, 256)
            if cls.value == "Chrome_WidgetWin_1":
                exe = proc_name(hwnd)
                if exe in BROWSERS:
                    res.append((int(hwnd), BROWSERS[exe]))
        return True

    user32.EnumWindows(proc(cb), 0)
    return res


_uia_pool = None
_uia_ctx = None


def _uia_init():
    global _uia_ctx
    _uia_ctx = auto.UIAutomationInitializerInThread()


def uia_run(fn, *a):
    """All UI Automation (COM) work runs on ONE dedicated thread - COM objects can't hop between threads."""
    global _uia_pool
    with _uia_lock:
        if _uia_pool is None:
            _uia_pool = ThreadPoolExecutor(max_workers=1, initializer=_uia_init)
    return _uia_pool.submit(fn, *a).result(timeout=40)


def win_title(hwnd):
    n = user32.GetWindowTextLengthW(hwnd)
    buf = ctypes.create_unicode_buffer(n + 1)
    user32.GetWindowTextW(hwnd, buf, n + 1)
    return buf.value


def _find_tabs(ctrl, depth, found):
    """Collect TabItem controls (the browser's tab strip) without descending into web pages."""
    if depth > 14:
        return
    try:
        children = ctrl.GetChildren()
    except Exception:
        return
    for ch in children:
        try:
            t = ch.ControlTypeName
        except Exception:
            continue
        if t == "TabItemControl":
            found.append(ch)
        elif t != "DocumentControl":
            _find_tabs(ch, depth + 1, found)


def _scan_impl():
    out, diag = [], []
    wins = browser_windows()
    if not wins:
        diag.append("No Chrome / Edge / Brave window found (it must be open and visible).")
    for hwnd, name in wins:
        found = []
        try:
            for _ in range(3):  # browsers switch accessibility on the first time something asks
                found = []
                _find_tabs(auto.ControlFromHandle(hwnd), 0, found)
                if found:
                    break
                time.sleep(1.0)
        except Exception as e:
            diag.append(f"{name}: {type(e).__name__}: {e}")
        tabs = []
        for i, c in enumerate(found):
            active = False
            try:
                active = bool(c.GetSelectionItemPattern().IsSelected)
            except Exception:
                pass
            tabs.append({"index": i, "title": c.Name or "(untitled)", "active": active})
        if tabs:
            out.append({"hwnd": hwnd, "browser": name, "tabs": tabs})
        else:  # fall back to the whole window so something is always selectable
            out.append({"hwnd": hwnd, "browser": name, "fallback": True,
                        "tabs": [{"index": -1, "title": win_title(hwnd), "active": True}]})
            diag.append(f"{name}: could not read the tab strip.")
    return {"available": True, "windows": out, "diag": diag}


def scan_tabs():
    if auto is None:
        return {"available": False, "windows": [], "diag": [f"uiautomation could not be loaded: {AUTO_ERR}"]}
    try:
        return uia_run(_scan_impl)
    except Exception as e:
        return {"available": True, "windows": [], "diag": [f"Scan failed: {type(e).__name__}: {e}"]}


def _select_impl(hwnd, index, title):
    if user32.IsIconic(hwnd):
        user32.ShowWindow(hwnd, 9)  # SW_RESTORE
        time.sleep(0.25)
    if index >= 0:
        found = []
        _find_tabs(auto.ControlFromHandle(hwnd), 0, found)
        named = [c for c in found if c.Name == title]
        if len(named) == 1:
            tgt = named[0]
        elif index < len(found):
            tgt = found[index]
        else:
            raise RuntimeError("Tab not found - press refresh to rescan.")
        try:
            tgt.GetSelectionItemPattern().Select()
        except Exception:
            tgt.Click(simulateMove=False)
    user32.SetForegroundWindow(hwnd)
    time.sleep(0.2)


# --- keyboard-based tab scanning (works even when the browser hides its tab strip) ---------
_keys_lock = threading.Lock()
VK_CTRL, VK_TAB = 0x11, 0x09


def _key(vk, up=False):
    user32.keybd_event(vk, 0, 2 if up else 0, 0)


def press_combo(mods, vk):
    for m in mods:
        _key(m)
    _key(vk)
    _key(vk, True)
    for m in reversed(mods):
        _key(m, True)


def focus_window(hwnd):
    if user32.IsIconic(hwnd):
        user32.ShowWindow(hwnd, 9)
        time.sleep(0.3)
    for attempt in range(3):
        if attempt:  # a tap on Alt lets SetForegroundWindow through Windows' focus lock
            user32.keybd_event(0x12, 0, 0, 0)
            user32.keybd_event(0x12, 0, 2, 0)
        user32.SetForegroundWindow(hwnd)
        time.sleep(0.2)
        if user32.GetForegroundWindow() == hwnd:
            return True
    return False


_SUFFIX = re.compile(r"\s[-–—]\s(Google Chrome|Microsoft.{0,3}Edge|Brave|Vivaldi|Opera).*$", re.I)


def clean_title(raw):
    return _SUFFIX.sub("", raw).strip() or raw


def select_keys(hwnd, index):
    if not focus_window(hwnd):
        raise RuntimeError("Could not bring the browser to the front.")
    if index < 0:
        return
    if index < 8:
        press_combo([VK_CTRL], 0x31 + index)  # Ctrl+1 ... Ctrl+8
    else:
        press_combo([VK_CTRL], 0x31)
        time.sleep(0.1)
        for _ in range(index):
            press_combo([VK_CTRL], VK_TAB)
            time.sleep(0.05)
    time.sleep(0.25)


def cycle_scan(hwnd):
    """Visit every tab with Ctrl+Tab and read the window title each time, then go back to the
    tab that was open. No accessibility support needed."""
    with _keys_lock:
        if not focus_window(hwnd):
            raise RuntimeError("Could not bring the browser to the front.")
        name = next((n for h, n in browser_windows() if h == hwnd), "Browser")
        cur = lambda: clean_title(win_title(hwnd))

        def wait_change(prev, timeout=0.7):
            t0 = time.time()
            while time.time() - t0 < timeout:
                time.sleep(0.05)
                if cur() != prev:
                    break
            time.sleep(0.12)
            return cur()

        orig = cur()
        press_combo([VK_CTRL], 0x39)  # Ctrl+9 = jump to the LAST tab
        last = wait_change(orig, 0.5)
        titles, prev = [], last
        for _ in range(80):
            press_combo([VK_CTRL], VK_TAB)  # wraps round to the first tab, then walks right
            t = wait_change(prev)
            titles.append(t)
            prev = t
            if t == last:
                break
        active = titles.index(orig) if orig in titles else -1
        if active >= 0:
            select_keys(hwnd, active)
    tabs = [{"index": i, "title": t or "(untitled)", "active": i == active} for i, t in enumerate(titles)]
    return {"hwnd": hwnd, "browser": name, "keys": True, "tabs": tabs}


def select_tab(hwnd, index, title, keys=False):
    if keys:
        with _keys_lock:
            select_keys(hwnd, index)
        return
    if auto is None:
        raise RuntimeError("uiautomation could not be loaded: " + AUTO_ERR)
    return uia_run(_select_impl, hwnd, index, title)


def _debug_impl():
    lines = []
    wins = browser_windows()
    lines.append(f"browser windows: {wins}")

    def dump(ctrl, depth):
        if depth > 7 or len(lines) > 500:
            return
        try:
            kids = ctrl.GetChildren()
        except Exception as e:
            lines.append("  " * depth + f"!! {e}")
            return
        for ch in kids:
            try:
                lines.append("  " * depth + f"{ch.ControlTypeName} | {ch.Name[:50]!r} | {ch.ClassName}")
                if ch.ControlTypeName != "DocumentControl":
                    dump(ch, depth + 1)
            except Exception:
                continue

    for hwnd, name in wins[:1]:
        lines.append(f"--- {name} {win_title(hwnd)!r}")
        dump(auto.ControlFromHandle(hwnd), 0)
    return "\n".join(lines)


def tabs_debug():
    if auto is None:
        return "uiautomation could not be loaded: " + AUTO_ERR
    try:
        return uia_run(_debug_impl)
    except Exception as e:
        return f"{type(e).__name__}: {e}"


# --------------------------------------------------------------------------
# Interval helpers
# --------------------------------------------------------------------------
def merge(iv, gap=0.0):
    out = []
    for a, b in sorted(iv):
        if out and a - out[-1][1] <= gap:
            out[-1][1] = max(out[-1][1], b)
        else:
            out.append([a, b])
    return [(a, b) for a, b in out]


def voice_intervals(levels, dt, thr, gap, min_len):
    iv = merge([(i * dt, (i + 1) * dt) for i, v in enumerate(levels) if v > thr], gap)
    return [(a, b) for a, b in iv if b - a >= min_len]


# --------------------------------------------------------------------------
# Pen / pointer tracking
# --------------------------------------------------------------------------
class PenTracker:
    """Global mouse/pen hook. Real pen events carry a Windows signature in
    dwExtraInfo (0xFF5157xx), so pen can be told apart from a normal mouse."""

    def __init__(self, mode, get_rect, get_t):
        self.mode, self.get_rect, self.get_t = mode, get_rect, get_t
        self.points, self.down_iv = [], []
        self._down_at = None
        self.last_t = -99.0
        self.pen_seen = False
        self.listener = mouse.Listener(win32_event_filter=self._filter)

    def _filter(self, msg, data):
        try:
            is_pen = (data.dwExtraInfo & 0xFFFFFF00) == 0xFF515700
            self.pen_seen |= is_pen
            if self.mode == "pen" and not is_pen:
                return False
            rect = self.get_rect()
            if rect:
                l, t, r, b = rect
                if not (l <= data.pt.x <= r and t <= data.pt.y <= b):
                    return False
            now = self.get_t()
            self.last_t = now
            if msg == 0x0201:                                   # tip / button down
                self._down_at = now
            elif msg == 0x0202 and self._down_at is not None:   # up
                self.down_iv.append((self._down_at, now))
                self._down_at = None
            else:                                               # move / hover / wheel / other
                self.points.append(now)
        except Exception:
            pass
        return False  # never block input or forward to pynput handlers

    def finish(self, end_t):
        if self._down_at is not None:
            self.down_iv.append((self._down_at, end_t))
            self._down_at = None

    def start(self):
        self.listener.start()

    def stop(self):
        self.listener.stop()


# --------------------------------------------------------------------------
# Recorder
# --------------------------------------------------------------------------
class Recorder:
    def __init__(self):
        self.state = "idle"  # idle | calibrating | recording | processing | done | error
        self.msg = ""
        self.level = 0.0
        self.thr = 0.0
        self.t0 = 0.0
        self.elapsed = 0.0
        self.last_voice = -99.0
        self.pen = None
        self.cfg = None
        self.result = None
        self.markers = []   # recording-clock times (s) of mistake marks
        self.pauses, self.paused_at, self.discard = [], None, False
        self.notice = ""    # short message for the UI (e.g. why a hotkey could not start)
        self.last_saved = None  # newest finished video - what the Continue key adds to
        self.pending = None     # take with marks that has not been exported yet
        self.stop_ev = threading.Event()
        self.thread = None

    # ---- control
    def busy(self):
        return self.state in ("calibrating", "recording", "processing")

    def start(self, cfg):
        if self.busy():
            return False, "Already running"
        if not shutil.which("ffmpeg"):
            return False, "ffmpeg not found on PATH (winget install Gyan.FFmpeg)"
        base = getattr(cfg, "append_to", None)
        if base and not os.path.isfile(os.path.join(OUT_DIR, base)):
            return False, f"Can't continue: {base} no longer exists in the recordings folder."
        if base and self.pending:
            return False, "Export or discard the marked take before you continue."
        self.cfg = cfg
        self.notice = ""
        self.stop_ev.clear()
        self.result, self.msg, self.pen = None, "", None
        self.markers = []
        self.pauses, self.paused_at, self.discard = [], None, False
        self.level, self.last_voice, self.elapsed = 0.0, -99.0, 0.0
        self.state = "calibrating"
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()
        return True, ""

    def stop(self):
        if self.state in ("calibrating", "recording"):
            self.stop_ev.set()

    def toggle_pause(self):
        if self.state != "recording":
            return False
        now = time.perf_counter() - self.t0
        if self.paused_at is None:
            self.paused_at = now
        else:
            self.pauses.append((self.paused_at, now))
            self.paused_at = None
        return True

    def cancel(self):
        if self.state in ("calibrating", "recording"):
            self.discard = True
            self.stop_ev.set()

    def paused_total(self, now):
        return sum(b - a for a, b in self.pauses) + (now - self.paused_at if self.paused_at is not None else 0.0)

    def mark(self):
        if self.state == "recording" and self.paused_at is None:
            self.markers.append(time.perf_counter() - self.t0)
            return True
        return False

    def status(self):
        now = time.perf_counter()
        rec = self.state == "recording"
        pen_on = voice_on = False
        if rec and self.cfg:
            p = self.pen
            pen_on = bool(p and (p._down_at is not None or (now - self.t0) - p.last_t < self.cfg.pen_gap))
            voice_on = (now - self.last_voice) < self.cfg.voice_gap
        return {
            "state": self.state, "msg": self.msg,
            "elapsed": round((now - self.t0 - self.paused_total(now - self.t0)) if rec else self.elapsed, 2),
            "paused": rec and self.paused_at is not None,
            "level": round(self.level, 5), "thr": round(self.thr, 5),
            "pen": pen_on, "voice": voice_on, "result": self.result,
            "trim": bool(self.cfg.trim) if self.cfg else True,
            "marks": len(self.markers),
            "append": getattr(self.cfg, "append_to", None) if self.cfg else None,
            "notice": self.notice, "last_saved": self.last_saved, "hotkeys": PREFS["hotkeys"],
        }

    # ---- worker
    def _run(self):
        work = tempfile.mkdtemp(prefix="smartrec_")
        try:
            rec = self._record(work)
            if rec is None or self.discard:
                self.state = "idle"
                return
            self.state = "processing"
            self._finish(rec)
        except Exception as e:
            self.state, self.msg = "error", f"{type(e).__name__}: {e}"
        finally:
            shutil.rmtree(work, ignore_errors=True)

    def _record(self, work):
        c = self.cfg
        sct = mss.mss()
        last_rect = [None]

        if c.target["type"] == "window":
            hwnd = c.target["hwnd"]

            def get_rect():
                try:
                    r = window_rect(hwnd)
                    if r[0] > -30000 and r[2] > r[0] and r[3] > r[1]:
                        last_rect[0] = r
                except Exception:
                    pass
                return last_rect[0]

            r = get_rect()
            if not r:
                raise RuntimeError("Window not available (minimised or closed).")
            w, h = (r[2] - r[0]) // 2 * 2, (r[3] - r[1]) // 2 * 2
        else:
            mons = sct.monitors
            mon = mons[min(max(1, c.target.get("monitor", 1)), len(mons) - 1)]
            get_rect = lambda: None
            w, h = mon["width"] // 2 * 2, mon["height"] // 2 * 2
        if w < 16 or h < 16:
            raise RuntimeError("Recording area is too small.")

        dev = c.mic
        sr = int(sd.query_devices(dev, "input")["default_samplerate"])
        blk = sr // 50  # 20 ms blocks

        # noise floor calibration
        x = sd.rec(int(0.8 * sr), samplerate=sr, channels=1, dtype="float32", device=dev)
        sd.wait()
        n = len(x) // blk
        rms = [float(np.sqrt(np.mean(x[i * blk:(i + 1) * blk] ** 2))) for i in range(n)]
        noise = float(np.percentile(rms, 90)) if rms else 0.0
        self.thr = max(noise * c.sens, 0.004)
        if self.stop_ev.is_set():
            return None

        vpath = os.path.join(work, "raw_video.mp4")
        apath = os.path.join(work, "raw_audio.pcm")   # raw int16 mono, streamed to disk (low RAM for long takes)
        levels = []
        afile = open(apath, "wb")

        def acb(indata, frames, ti, status):
            r = float(np.sqrt(np.mean(indata ** 2)))
            levels.append(r)
            afile.write((np.clip(indata[:, 0], -1, 1) * 32767).astype("<i2").tobytes())
            self.level = r
            if r > self.thr:
                self.last_voice = time.perf_counter()

        stream = sd.InputStream(samplerate=sr, channels=1, dtype="float32",
                                blocksize=blk, device=dev, callback=acb)
        self.pen = PenTracker(c.input, get_rect, lambda: time.perf_counter() - self.t0)

        # ---- capture thread: grabs frames at the target rate; never waits for encoding -------------
        win_target = c.target["type"] == "window"
        latest = {"img": None}
        cap_err = []
        cap_stop = threading.Event()
        first = threading.Event()

        def capture_loop():
            grabber = None
            try:
                sct2 = mss.mss()  # mss handles are per-thread
                if win_target and c.win_capture:
                    grabber = WindowGrabber(hwnd)
                interval = 1.0 / c.fps
                nxt = time.perf_counter()
                last = None
                while not cap_stop.is_set():
                    r = get_rect()
                    if win_target:
                        region = {"left": r[0], "top": r[1], "width": w, "height": h}
                    else:
                        region = {"left": mon["left"], "top": mon["top"], "width": w, "height": h}
                    img = None
                    if win_target and c.win_capture:
                        if user32.IsIconic(hwnd):
                            img = last  # minimised: hold the last good frame
                        elif r:
                            try:  # always take the window's OWN pixels, so popups/overlays from other windows
                                  # (e.g. Chrome's "Press Esc to exit full screen") never end up in the video
                                img = grabber.grab()
                            except Exception:
                                img = None
                            if img is not None and img[::8, ::8].max() == 0:
                                img = None  # blank (some GPU apps) -> use the screen copy
                    if img is None:  # uncovered window / full screen: fast screen copy
                        img = np.ascontiguousarray(np.array(sct2.grab(region))[:, :, :3])
                    if img.shape[0] != h or img.shape[1] != w:
                        img = cv2.resize(img, (w, h))
                    last = img
                    if c.cursor:
                        pt = wt.POINT()
                        user32.GetCursorPos(ctypes.byref(pt))
                        cx, cy = pt.x - region["left"], pt.y - region["top"]
                        if 0 <= cx < w and 0 <= cy < h:
                            cv2.circle(img, (cx, cy), 9, (0, 0, 255), 2)
                    latest["img"] = img
                    first.set()
                    nxt += interval
                    d = nxt - time.perf_counter()
                    if d > 0:
                        precise_sleep(d)
                    else:
                        nxt = time.perf_counter()  # fell behind: don't try to catch up in a burst
            except Exception as e:
                cap_err.append(e)
                first.set()
            finally:
                if grabber:
                    grabber.close()

        # ffmpeg encodes in its own process (real time, uses other cores)
        # A keyframe every 0.5 s (exact, no scene-cut keyframes) lets the trim step cut by stream copy
        # (no re-encode), which is what makes trimming take seconds instead of minutes.
        gop = max(1, c.fps // 2)
        ffcmd = ["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "bgr24",
                 "-s", f"{w}x{h}", "-r", str(c.fps), "-i", "-",
                 "-c:v", "libx264", "-preset", "ultrafast", "-crf", "20", "-pix_fmt", "yuv420p",
                 "-x264-params", f"keyint={gop}:min-keyint={gop}:scenecut=0", vpath]
        proc = subprocess.Popen(ffcmd, stdin=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                creationflags=0x08000000)  # CREATE_NO_WINDOW
        cap = threading.Thread(target=capture_loop, daemon=True)
        cap.start()
        winmm.timeBeginPeriod(1)  # 1 ms timer resolution
        k32.SetPriorityClass.argtypes = [wt.HANDLE, wt.DWORD]
        k32.GetCurrentProcess.restype = wt.HANDLE
        k32.SetPriorityClass(k32.GetCurrentProcess(), 0x8000)  # ABOVE_NORMAL
        written = 0
        dur = 0.0
        try:
            first.wait(5)
            if cap_err:
                raise cap_err[0]
            if latest["img"] is None:
                raise RuntimeError("Could not capture the selected window.")
            # frame 0: this write blocks until ffmpeg is actually reading, so the clock starts after it
            proc.stdin.write(memoryview(latest["img"]).cast("B"))
            written = 1
            self.t0 = time.perf_counter()
            self.state = "recording"
            stream.start()
            self.pen.start()
            while not self.stop_ev.is_set():
                if cap_err:
                    raise cap_err[0]
                due = int((time.perf_counter() - self.t0) * c.fps) + 1  # frames owed by the wall clock
                img = latest["img"]
                mv = memoryview(img).cast("B")
                while written < due:
                    proc.stdin.write(mv)
                    written += 1
                precise_sleep(written / c.fps - (time.perf_counter() - self.t0))
        finally:
            dur = time.perf_counter() - self.t0 if written else 0.0
            self.elapsed = dur
            cap_stop.set()
            try:
                stream.stop(); stream.close()
            except Exception:
                pass
            if self.pen:
                try:
                    self.pen.finish(dur); self.pen.stop()
                except Exception:
                    pass
            try:
                proc.stdin.close()
            except Exception:
                pass
            try:
                proc.wait(timeout=120)
            except Exception:
                proc.kill()
            winmm.timeEndPeriod(1)
            k32.SetPriorityClass(k32.GetCurrentProcess(), 0x20)  # back to NORMAL
            cap.join(timeout=3)

        try:
            afile.close()
        except Exception:
            pass
        return dict(vpath=vpath, apath=apath, dur=dur, dt=blk / sr, levels=levels, thr=self.thr,
                    work=work, sr=sr, frames=written, gop=gop)

    def _finish(self, rec):
        c = self.cfg
        pen = self.pen
        pen_iv = merge([(p, p) for p in pen.points], c.pen_gap) + pen.down_iv
        pen_iv = merge(pen_iv, 0.0)
        voice_iv = voice_intervals(rec["levels"], rec["dt"], rec["thr"], c.voice_gap, 0.06)
        marks = sorted(self.markers)
        fps, gop, total = c.fps, rec["gop"], rec["frames"]
        if c.trim:   # a little footage around every mark is always kept so the needle has something to sit on
            keep = merge([(max(0.0, a - c.pad), min(rec["dur"], b + c.pad))
                          for a, b in pen_iv + voice_iv + [(m - 0.3, m) for m in marks]])
        else:  # trimming off: keep the whole recording
            keep = [(0.0, rec["dur"])]
        # Work in whole frames. Starts snap back to the previous keyframe (<= 0.5 s extra lead-in) so the
        # video can be cut by stream copy; gaps shorter than 0.5 s are bridged to avoid choppy micro-cuts.
        segs = []
        for a, b in keep:
            s = int(a * fps) // gop * gop
            e = min(total, math.ceil(b * fps))
            if e > s:
                segs.append([s, e])
        segs = merge(segs, fps * 0.5) if c.trim else segs
        segs = [(int(s), int(e)) for s, e in segs]
        pauses = list(self.pauses)
        if self.paused_at is not None:
            pauses.append((self.paused_at, rec["dur"]))
        for a, b in pauses:   # paused time is removed; footage resumes on the next keyframe
            pa, pb = int(a * fps), math.ceil(math.ceil(b * fps) / gop) * gop
            left = []
            for s, e in segs:
                if min(e, pa) - s >= 2:
                    left.append((s, min(e, pa)))
                if e - max(s, pb) >= 2:
                    left.append((max(s, pb), e))
            segs = left
        cut = c.trim or bool(pauses)
        keep = [(s / fps, e / fps) for s, e in segs]
        kept = sum(b - a for a, b in keep)

        offs, cum = [], 0
        for s, e in segs:
            offs.append(cum)
            cum += e - s

        def to_out(t):   # recording time -> position in the trimmed video (a mark in a cut gap = the cut point)
            f = t * fps
            for (s, e), o in zip(segs, offs):
                if f < s:
                    return o / fps
                if f <= e:
                    return (o + f - s) / fps
            return cum / fps

        stamp = f"rec_{datetime.datetime.now():%Y%m%d_%H%M%S}"
        clip_name = stamp + ".mp4"
        base = getattr(c, "append_to", None)   # "Continue recording": this clip is joined onto the end of base
        name = base or title_name(getattr(c, "title", ""), clip_name)
        # a continuation is rendered in the same format as the video it joins, so joining is a fast copy
        quality = read_info(os.path.join(OUT_DIR, base)).get("quality", c.quality) if base else c.quality
        sid, sdir, mk_out = None, None, []
        if segs and marks:   # keep the raw take: nothing is exported until you have fixed the marked mistakes
            sid = stamp
            sdir = os.path.join(SESS_DIR, sid)
            os.makedirs(sdir, exist_ok=True)
            nv, na = os.path.join(sdir, "raw_video.mp4"), os.path.join(sdir, "raw_audio.pcm")
            shutil.move(rec["vpath"], nv)
            shutil.move(rec["apath"], na)
            rec["vpath"], rec["apath"] = nv, na
            mk_out = [round(to_out(m), 2) for m in marks]
            if base:   # snapshot the earlier video now, so exporting again never appends twice
                bp = os.path.join(OUT_DIR, base)
                shutil.copy(bp, os.path.join(sdir, "base.mp4"))
                if os.path.isfile(info_path(bp)):
                    shutil.copy(info_path(bp), info_path(os.path.join(sdir, "base.mp4")))
            with open(os.path.join(sdir, "meta.json"), "w") as f:
                json.dump({"fps": fps, "sr": rec["sr"], "quality": quality, "segs": segs, "name": name,
                           "markers": mk_out, "duration": cum / fps, "append_to": base}, f)

        res = {
            "duration": round(rec["dur"], 2), "kept": round(kept, 2),
            "trimmed": round(rec["dur"] - kept, 2), "segments": len(keep),
            "pen_seen": pen.pen_seen, "file": None, "name": None,
            "session": sid, "markers": mk_out, "out_duration": round(cum / fps, 2),
            "preview": None, "export_name": None, "appended_to": base, "total_duration": None,
            "timeline": {
                "pen": [[round(a, 2), round(b, 2)] for a, b in pen_iv],
                "voice": [[round(a, 2), round(b, 2)] for a, b in voice_iv],
                "keep": [[round(a, 2), round(b, 2)] for a, b in keep],
            },
        }
        if c.input == "pen" and not pen.pen_seen:
            res["warning"] = "No pen events detected - your tablet driver may be in mouse mode. Use 'Pen or mouse'."
        if segs:
            os.makedirs(OUT_DIR, exist_ok=True)
            sr = rec["sr"]
            if sid:   # quick stream-copy preview to edit on; the real export happens when you click Export
                render_video(rec["work"], rec["vpath"], rec["apath"], segs, fps, sr, "fast",
                             os.path.join(sdir, "preview.mp4"), cut_audio=cut)
                res["preview"], res["export_name"] = f"/session/{sid}/preview.mp4", name
            elif base:
                out = os.path.join(OUT_DIR, base)
                clip = os.path.join(rec["work"], "clip.mp4")
                q = render_video(rec["work"], rec["vpath"], rec["apath"], segs, fps, sr, quality, clip, cut_audio=cut)
                total = append_video(out, clip, out, rec["work"], q, sr)
                res["file"], res["name"], res["total_duration"] = out, base, round(total, 2)
            else:
                out = os.path.join(OUT_DIR, name)
                q = render_video(rec["work"], rec["vpath"], rec["apath"], segs, fps, sr, quality, out, cut_audio=cut)
                write_info(out, q, sr)
                res["file"], res["name"] = out, name
            if c.keep_raw:
                shutil.copy(rec["vpath"], os.path.join(OUT_DIR, "raw_" + clip_name))
                with open(rec["apath"], "rb") as src, \
                        wave.open(os.path.join(OUT_DIR, "raw_" + clip_name.replace(".mp4", ".wav")), "wb") as wf:
                    wf.setnchannels(1); wf.setsampwidth(2); wf.setframerate(sr)
                    while True:
                        b = src.read(1 << 22)
                        if not b:
                            break
                        wf.writeframes(b)
        else:
            res["warning"] = "Nothing to keep: no pen activity and no voice detected."
        if res.get("name"):
            self.last_saved = res["name"]
        if sid:
            self.pending = sid
        self.result = res
        self.state = "done"


REC = Recorder()
# output size setting -> (x264 preset, crf); "fast" = stream copy (no re-encode)
QUALITY = {"fast": None, "balanced": ("veryfast", "23"), "small": ("medium", "26")}


def render_video(work, vpath, apath, segs, fps, sr, quality, out, cut_audio=True, exact=False):
    """Cut the raw take into the given frame segments and write the final mp4.
    exact=True forces a re-encode so cuts land on the exact frame (needed when a mistake is removed)."""
    nsamp = os.path.getsize(apath) // 2
    if cut_audio:   # audio: slice the raw PCM with numpy at exactly the same frame boundaries as the video
        mm = np.memmap(apath, dtype="<i2", mode="r", shape=(nsamp,))
        cut = os.path.join(work, "cut_audio.pcm")
        with open(cut, "wb") as f:
            for s, e in segs:
                a0, a1 = int(round(s / fps * sr)), min(nsamp, int(round(e / fps * sr)))
                if a1 > a0:
                    f.write(mm[a0:a1].tobytes())
        del mm
    else:
        cut = apath
    lst = os.path.join(work, "list.txt")   # video: concat demuxer with in/out points
    vp = vpath.replace("\\", "/").replace("'", "'\\''")
    with open(lst, "w") as f:
        for s, e in segs:
            f.write(f"file '{vp}'\ninpoint {s / fps:.6f}\noutpoint {e / fps:.6f}\n")
    cmd = ["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", lst,
           "-f", "s16le", "-ar", str(sr), "-ac", "1", "-i", cut, "-map", "0:v", "-map", "1:a"]
    q = QUALITY.get(quality)
    eff = quality if quality in QUALITY else "balanced"
    if exact and not q:
        q, eff = QUALITY["balanced"], "balanced"
    if q:   # re-encode the kept parts with better compression (smaller file, takes longer)
        cmd += ["-c:v", "libx264", "-preset", q[0], "-crf", q[1], "-pix_fmt", "yuv420p"]
    else:   # "fast": stream copy, instant but the file stays large
        cmd += ["-c:v", "copy"]
    cmd += ["-c:a", "aac", "-b:a", "128k", "-shortest", "-avoid_negative_ts", "make_zero",
            "-movflags", "+faststart", out]
    subprocess.run(cmd, check=True, capture_output=True, creationflags=0x08000000)
    return eff   # the format the file actually ended up in


# --------------------------------------------------------------------------
# Continue recording: join a new clip onto the end of an earlier video
# --------------------------------------------------------------------------
def info_path(p):
    return p + ".json"   # small sidecar: which format a recording was written in


def read_info(p):
    try:
        with open(info_path(p)) as f:
            return json.load(f)
    except Exception:
        return {}


def write_info(p, quality, sr):
    try:
        with open(info_path(p), "w") as f:
            json.dump({"quality": quality, "sr": sr}, f)
    except Exception:
        pass


def video_props(p):
    cap = cv2.VideoCapture(p)
    try:
        w, h = int(cap.get(cv2.CAP_PROP_FRAME_WIDTH)), int(cap.get(cv2.CAP_PROP_FRAME_HEIGHT))
        fps, n = float(cap.get(cv2.CAP_PROP_FPS) or 0), float(cap.get(cv2.CAP_PROP_FRAME_COUNT) or 0)
    finally:
        cap.release()
    return w, h, fps, (n / fps if fps > 0 else 0.0)


def replace_file(src, dst):
    for _ in range(40):   # the browser may be reading the old file for a moment
        try:
            os.replace(src, dst)
            return
        except PermissionError:
            time.sleep(0.25)
    os.replace(src, dst)


def append_video(base, clip, out, work, clip_quality, clip_sr):
    """Write base + clip (one after the other) to out; out may be base itself. Returns the total length (s).
    Same size / frame rate / format -> instant stream copy; otherwise (or if the copy fails) the clip is
    fitted to the first video's size and both are re-encoded together."""
    if not os.path.isfile(base):
        raise RuntimeError(f"Can't continue: {os.path.basename(base)} no longer exists.")
    bi = read_info(base)
    bw, bh, bf, _ = video_props(base)
    cw, ch, cf, _ = video_props(clip)
    if not bw or not bh:
        bw, bh, bf = cw, ch, cf
    same = (bi.get("quality") == clip_quality and bi.get("sr") == clip_sr
            and (bw, bh) == (cw, ch) and abs(bf - cf) < 0.01)
    tmp = os.path.join(os.path.dirname(out), "_tmp_join.mp4")
    run = lambda cmd: subprocess.run(cmd, check=True, capture_output=True, creationflags=0x08000000)
    try:
        done = False
        if same:   # fast path: no re-encode
            lst = os.path.join(work, "join.txt")
            with open(lst, "w") as f:
                for p in (base, clip):
                    f.write("file '" + p.replace("\\", "/").replace("'", "'\\''") + "'\n")
            try:
                run(["ffmpeg", "-y", "-loglevel", "error", "-f", "concat", "-safe", "0", "-i", lst,
                     "-c", "copy", "-movflags", "+faststart", tmp])
                q, sr, done = clip_quality, clip_sr, True
            except subprocess.CalledProcessError:
                done = False
        if not done:
            sr = bi.get("sr") or clip_sr
            fps = round(bf if bf > 0 else cf, 3)
            fit = (f"scale={bw}:{bh}:force_original_aspect_ratio=decrease,"
                   f"pad={bw}:{bh}:(ow-iw)/2:(oh-ih)/2,setsar=1,fps={fps}")
            fc = (f"[0:v]{fit}[v0];[1:v]{fit}[v1];[0:a]aresample={sr}[a0];[1:a]aresample={sr}[a1];"
                  f"[v0][a0][v1][a1]concat=n=2:v=1:a=1[v][a]")
            run(["ffmpeg", "-y", "-loglevel", "error", "-i", base, "-i", clip, "-filter_complex", fc,
                 "-map", "[v]", "-map", "[a]", "-c:v", "libx264", "-preset", "veryfast", "-crf", "23",
                 "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "128k", "-ar", str(sr),
                 "-movflags", "+faststart", tmp])
            q = "balanced"
        replace_file(tmp, out)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except Exception:
                pass
    write_info(out, q, sr)
    return video_props(out)[3]


def title_name(title, fallback):
    """File name made from the lecture title; never overwrites an existing or not-yet-exported video."""
    t = re.sub(r"[\\/:*?\"<>|'\x00-\x1f]+", " ", str(title or ""))
    t = re.sub(r"\s+", " ", t).strip(" .")[:90].strip(" .")
    while t.lower().startswith(("raw_", "_tmp_")):
        t = t.split("_", 1)[1].strip(" .")
    if not t:
        return fallback
    if re.fullmatch(r"(?i)(con|prn|aux|nul|com\d|lpt\d)(\..*)?", t):
        t = "Video " + t
    used = set()
    if os.path.isdir(OUT_DIR):
        used |= {n.lower() for n in os.listdir(OUT_DIR)}
    if os.path.isdir(SESS_DIR):
        for d in os.listdir(SESS_DIR):
            try:
                with open(os.path.join(SESS_DIR, d, "meta.json")) as f:
                    used.add(str(json.load(f)["name"]).lower())
            except Exception:
                pass
    name, n = t + ".mp4", 2
    while name.lower() in used:
        name, n = f"{t} ({n}).mp4", n + 1
    return name


def make_cfg(body):
    cfg = SimpleNamespace(
        target=body["target"], fps=int(body.get("fps", 30)),
        pad=float(body.get("pad", 0.2)), input=body.get("input", "any"),
        pen_gap=float(body.get("pen_gap", 0.4)), voice_gap=float(body.get("voice_gap", 0.25)),
        sens=float(body.get("sens", 3.0)), mic=body.get("mic"),
        cursor=bool(body.get("cursor", True)), keep_raw=bool(body.get("keep_raw", False)),
        trim=bool(body.get("trim", True)), quality=body.get("quality", "balanced"),
        mark_key=body.get("mark_key", "m"),
        title=str(body.get("title") or ""),
        win_capture=bool(body.get("win_capture", True)),
        append_to=(os.path.basename(body.get("append_to") or "") or None))
    if cfg.append_to and not cfg.append_to.lower().endswith(".mp4"):
        cfg.append_to = None
    return cfg


# settings last chosen in the browser page, so the S / C keys can start a recording on their own
PREFS = {"body": None, "start_key": "s", "cont_key": "c", "hotkeys": False,   # S / C stay OFF until switched on
         "window_only": True}   # ... and then only work while the window being recorded is in front


def hotkey_window_ok():
    """With 'only in the selected window' on: True only if the selected (or recording) window is in front.
    Full-screen recording has no single window, so the keys work everywhere then."""
    if not PREFS["window_only"]:
        return True
    t = (REC.cfg.target if REC.busy() and REC.cfg else (PREFS["body"] or {}).get("target")) or {}
    hwnd = t.get("hwnd")
    if t.get("type") == "full" or not hwnd:
        return True
    fg = user32.GetForegroundWindow()
    if not fg:
        return False
    root = int(user32.GetAncestor(fg, 2) or fg)  # GA_ROOT
    if root == int(hwnd):
        return True
    t2 = win_title(root)
    return "Smart Recorder" in t2 or STUDIO_TITLE in t2   # the recorder's own page counts too (e.g. C right after stopping)
STUDIO_TITLE = "Admin Law \u00b7 MCQ"   # window title of the studio page
HOTKEY_VK = {"s": 0x53, "c": 0x43, "f7": 0x76, "f8": 0x77}


def hotkey_start(append):
    """Start (or continue) a recording from the keyboard, with the settings currently shown in the page."""
    try:
        if REC.busy():
            return
        b = PREFS["body"]
        if not b:
            REC.notice = "Open the recorder page once so it knows what to record, then press the key again."
            return
        b = dict(b)
        t = b.get("target") or {}
        if t.get("type") == "tab":   # switch to the chosen tab first, then record its browser window
            select_tab(int(t["hwnd"]), int(t.get("index", -1)), t.get("title", ""), bool(t.get("keys")))
            time.sleep(0.4)
            b["target"] = {"type": "window", "hwnd": int(t["hwnd"])}
        elif t.get("type") == "window" and not t.get("hwnd"):
            REC.notice = "Pick a window in the recorder page first."
            return
        b["append_to"] = None
        if append and REC.pending:
            REC.notice = "Export or discard the marked take before you continue."
            return
        if append:
            name = REC.last_saved
            if not name or not os.path.isfile(os.path.join(OUT_DIR, name)):
                recs = list_recordings()
                name = recs[0]["name"] if recs else None
            if not name:
                REC.notice = "Nothing to continue yet - record a video first."
                return
            b["append_to"] = name
        ok, err = REC.start(make_cfg(b))
        if not ok:
            REC.notice = err
    except Exception as e:
        REC.notice = f"Could not start: {e}"
    if REC.notice:
        print("Hotkey:", REC.notice)


def cut_file(name, removes):
    """Cut the given [start, end] ranges (seconds) out of a saved video. The previous version is kept in
    recordings/_backup so a bad cut can be undone by hand."""
    name = os.path.basename(str(name))
    p = os.path.join(OUT_DIR, name)
    if not (os.path.isfile(p) and name.lower().endswith(".mp4")):
        raise RuntimeError("That video no longer exists.")
    dur = video_props(p)[3] or 1e9
    rem = merge([(max(0.0, float(a)), min(dur, float(b))) for a, b in removes if float(b) > float(a)])
    rem = [(a, b) for a, b in rem if b - a >= 0.05]
    if not rem:
        raise RuntimeError("Nothing is marked for removal.")
    if dur - sum(b - a for a, b in rem) < 0.2:
        raise RuntimeError("Nothing would be left after removing those parts.")
    expr = "+".join(f"between(t,{a:.3f},{b:.3f})" for a, b in rem)
    info = read_info(p)
    preset, crf, q = ("medium", "26", "small") if info.get("quality") == "small" else ("veryfast", "23", "balanced")
    tmp = os.path.join(OUT_DIR, "_tmp_cut.mp4")
    cmd = ["ffmpeg", "-y", "-loglevel", "error", "-i", p,
           "-vf", f"select='not({expr})',setpts=N/FRAME_RATE/TB",
           "-af", f"aselect='not({expr})',asetpts=N/SR/TB",
           "-c:v", "libx264", "-preset", preset, "-crf", crf, "-pix_fmt", "yuv420p",
           "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart", tmp]
    try:
        subprocess.run(cmd, check=True, capture_output=True, creationflags=0x08000000)
        bdir = os.path.join(OUT_DIR, "_backup")
        os.makedirs(bdir, exist_ok=True)
        shutil.copy(p, os.path.join(bdir, name))
        replace_file(tmp, p)
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except Exception:
                pass
    write_info(p, q, info.get("sr"))
    return {"name": name, "duration": round(video_props(p)[3], 2), "removed": len(rem)}


def session_dir(sid):
    d = os.path.join(SESS_DIR, os.path.basename(str(sid)))
    if not os.path.isfile(os.path.join(d, "meta.json")):
        raise RuntimeError("That recording's raw data is no longer available (it was already discarded).")
    return d


def export_session(sid, removes):
    """Export the take WITHOUT the removed ranges. removes: [[start, end], ...] in seconds on the preview video."""
    d = session_dir(sid)
    with open(os.path.join(d, "meta.json")) as f:
        meta = json.load(f)
    fps, sr = meta["fps"], meta["sr"]
    segs = [tuple(x) for x in meta["segs"]]
    rem = merge([(max(0, round(a * fps)), round(b * fps)) for a, b in removes if b > a])
    new, o = [], 0
    for s, e in segs:
        a0, a1 = o, o + (e - s)
        cur = s
        for ra, rb in rem:
            if rb <= a0 or ra >= a1:
                continue
            cs, ce = s + max(ra, a0) - a0, s + min(rb, a1) - a0
            if cs > cur:
                new.append((cur, cs))
            cur = max(cur, ce)
        if cur < e:
            new.append((cur, e))
        o = a1
    new = [(s, e) for s, e in new if e - s >= max(2, int(fps * 0.1))]
    if not new:
        raise RuntimeError("Nothing would be left after removing those parts.")
    os.makedirs(OUT_DIR, exist_ok=True)
    work = tempfile.mkdtemp(prefix="smartrec_exp_")
    dest = os.path.join(OUT_DIR, meta["name"])
    base = meta.get("append_to")
    try:
        if base:   # continuation: earlier video (snapshot) + this clip -> the earlier video's file
            clip = os.path.join(work, "clip.mp4")
            q = render_video(work, os.path.join(d, "raw_video.mp4"), os.path.join(d, "raw_audio.pcm"),
                             new, fps, sr, meta["quality"], clip, exact=bool(rem))
            total = append_video(os.path.join(d, "base.mp4"), clip, dest, work, q, sr)
            return {"name": meta["name"], "duration": round(total, 2), "appended": True}
        q = render_video(work, os.path.join(d, "raw_video.mp4"), os.path.join(d, "raw_audio.pcm"),
                         new, fps, sr, meta["quality"], dest, exact=bool(rem))
        write_info(dest, q, sr)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return {"name": meta["name"], "duration": round(sum(e - s for s, e in new) / fps, 2)}


# --------------------------------------------------------------------------
# Web server
# --------------------------------------------------------------------------
def get_info():
    wins = [w for w in list_windows() if w["title"] not in ("Program Manager",)]
    with mss.mss() as s:
        mons = [{"id": i, "w": m["width"], "h": m["height"]} for i, m in enumerate(s.monitors) if i > 0]
    mics = []
    try:
        dflt = sd.default.device[0]
        hapi = sd.query_devices(dflt)["hostapi"] if dflt is not None and dflt >= 0 else None
        for i, d in enumerate(sd.query_devices()):
            if d["max_input_channels"] > 0 and (hapi is None or d["hostapi"] == hapi):
                mics.append({"id": i, "name": d["name"], "default": i == dflt})
    except Exception:
        pass
    return {"windows": wins, "monitors": mons, "mics": mics,
            "ffmpeg": bool(shutil.which("ffmpeg")), "outdir": OUT_DIR,
            "tabs_available": auto is not None}


def list_recordings():
    os.makedirs(OUT_DIR, exist_ok=True)
    items = []
    for n in os.listdir(OUT_DIR):
        if n.lower().endswith(".mp4") and not n.startswith(("raw_", "_tmp_")):
            p = os.path.join(OUT_DIR, n)
            items.append({"name": n, "size": os.path.getsize(p), "mtime": os.path.getmtime(p)})
    return sorted(items, key=lambda x: -x["mtime"])


# --- capture one window's own pixels, even when other windows cover it -------------
gdi32 = ctypes.windll.gdi32
user32.GetDC.restype = wt.HDC
user32.GetDC.argtypes = [wt.HWND]
user32.ReleaseDC.argtypes = [wt.HWND, wt.HDC]
user32.PrintWindow.argtypes = [wt.HWND, wt.HDC, wt.UINT]
gdi32.CreateCompatibleDC.restype = wt.HDC
gdi32.CreateCompatibleDC.argtypes = [wt.HDC]
gdi32.CreateCompatibleBitmap.restype = wt.HBITMAP
gdi32.CreateCompatibleBitmap.argtypes = [wt.HDC, ctypes.c_int, ctypes.c_int]
gdi32.SelectObject.restype = ctypes.c_void_p
gdi32.SelectObject.argtypes = [wt.HDC, ctypes.c_void_p]
gdi32.DeleteObject.argtypes = [ctypes.c_void_p]
gdi32.DeleteDC.argtypes = [wt.HDC]
gdi32.GetDIBits.argtypes = [wt.HDC, wt.HBITMAP, wt.UINT, wt.UINT, ctypes.c_void_p, ctypes.c_void_p, wt.UINT]


class BITMAPINFOHEADER(ctypes.Structure):
    _fields_ = [("biSize", wt.DWORD), ("biWidth", wt.LONG), ("biHeight", wt.LONG), ("biPlanes", wt.WORD),
                ("biBitCount", wt.WORD), ("biCompression", wt.DWORD), ("biSizeImage", wt.DWORD),
                ("biXPelsPerMeter", wt.LONG), ("biYPelsPerMeter", wt.LONG),
                ("biClrUsed", wt.DWORD), ("biClrImportant", wt.DWORD)]


def capture_window(hwnd):
    """BGR image of the window itself (PrintWindow + PW_RENDERFULLCONTENT), not what's on screen."""
    wr = wt.RECT()
    user32.GetWindowRect(hwnd, ctypes.byref(wr))
    w, h = wr.right - wr.left, wr.bottom - wr.top
    if w <= 0 or h <= 0:
        return None
    hdc = user32.GetDC(None)
    mdc = gdi32.CreateCompatibleDC(hdc)
    bmp = gdi32.CreateCompatibleBitmap(hdc, w, h)
    old = gdi32.SelectObject(mdc, bmp)
    try:
        user32.PrintWindow(hwnd, mdc, 2)  # 2 = PW_RENDERFULLCONTENT
        bi = BITMAPINFOHEADER()
        bi.biSize, bi.biWidth, bi.biHeight = ctypes.sizeof(bi), w, -h
        bi.biPlanes, bi.biBitCount, bi.biCompression = 1, 32, 0
        buf = (ctypes.c_ubyte * (w * h * 4))()
        gdi32.GetDIBits(mdc, bmp, 0, h, buf, ctypes.byref(bi), 0)
    finally:
        gdi32.SelectObject(mdc, old)
        gdi32.DeleteObject(bmp)
        gdi32.DeleteDC(mdc)
        user32.ReleaseDC(None, hdc)
    img = np.frombuffer(buf, np.uint8).reshape(h, w, 4)[:, :, :3]
    fr = window_rect(hwnd)  # trim the invisible resize border
    l, t = max(0, fr[0] - wr.left), max(0, fr[1] - wr.top)
    r, b = min(w, l + (fr[2] - fr[0])), min(h, t + (fr[3] - fr[1]))
    if r - l > 8 and b - t > 8:
        img = img[t:b, l:r]
    return np.ascontiguousarray(img)


# --- smooth-recording helpers ---------------------------------------------------------------
gdi32.CreateDIBSection.restype = wt.HBITMAP
gdi32.CreateDIBSection.argtypes = [wt.HDC, ctypes.c_void_p, wt.UINT, ctypes.POINTER(ctypes.c_void_p),
                                   wt.HANDLE, wt.DWORD]
user32.WindowFromPoint.restype = wt.HWND
user32.WindowFromPoint.argtypes = [wt.POINT]
user32.GetAncestor.restype = wt.HWND
user32.GetAncestor.argtypes = [wt.HWND, wt.UINT]
winmm = ctypes.windll.winmm


def precise_sleep(d):
    """Sleep ~d seconds accurately (timer resolution is set to 1 ms while recording; last bit is spun)."""
    end = time.perf_counter() + d
    while True:
        rem = end - time.perf_counter()
        if rem <= 0:
            return
        if rem > 0.002:
            time.sleep(rem - 0.0015)


def window_unobscured(hwnd, rect):
    """True when nothing covers the window at 5 sample points -> a plain screen copy is correct (and fast)."""
    l, t, r, b = rect
    w, h = r - l, b - t
    pts = [(l + w // 2, t + h // 2), (l + w // 4, t + h // 4), (l + 3 * w // 4, t + h // 4),
           (l + w // 4, t + 3 * h // 4), (l + 3 * w // 4, t + 3 * h // 4)]
    for x, y in pts:
        hit = user32.WindowFromPoint(wt.POINT(x, y))
        if not hit or user32.GetAncestor(hit, 2) != hwnd:  # 2 = GA_ROOT
            return False
    return True


class WindowGrabber:
    """Re-usable PrintWindow capture into a persistent DIB section (no per-frame GDI allocations)."""

    def __init__(self, hwnd):
        self.hwnd = hwnd
        self.hdc = user32.GetDC(None)
        self.mdc = gdi32.CreateCompatibleDC(self.hdc)
        self.bmp = self.old = self.view = None
        self.w = self.h = 0

    def _alloc(self, w, h):
        if self.bmp:
            gdi32.SelectObject(self.mdc, self.old)
            gdi32.DeleteObject(self.bmp)
            self.bmp = None
        bi = BITMAPINFOHEADER()
        bi.biSize, bi.biWidth, bi.biHeight = ctypes.sizeof(bi), w, -h
        bi.biPlanes, bi.biBitCount, bi.biCompression = 1, 32, 0
        bits = ctypes.c_void_p()
        bmp = gdi32.CreateDIBSection(self.hdc, ctypes.byref(bi), 0, ctypes.byref(bits), None, 0)
        if not bmp or not bits.value:
            raise RuntimeError("CreateDIBSection failed")
        self.bmp = bmp
        self.old = gdi32.SelectObject(self.mdc, bmp)
        buf = (ctypes.c_ubyte * (w * h * 4)).from_address(bits.value)
        self.view = np.frombuffer(buf, np.uint8).reshape(h, w, 4)
        self.w, self.h = w, h

    def grab(self):
        wr = wt.RECT()
        user32.GetWindowRect(self.hwnd, ctypes.byref(wr))
        w, h = wr.right - wr.left, wr.bottom - wr.top
        if w <= 0 or h <= 0 or wr.left < -30000:
            return None
        if (w, h) != (self.w, self.h):
            self._alloc(w, h)
        user32.PrintWindow(self.hwnd, self.mdc, 2)  # 2 = PW_RENDERFULLCONTENT
        gdi32.GdiFlush()
        fr = window_rect(self.hwnd)
        l, t = max(0, fr[0] - wr.left), max(0, fr[1] - wr.top)
        r, b = min(w, l + fr[2] - fr[0]), min(h, t + fr[3] - fr[1])
        v = self.view
        if r - l > 8 and b - t > 8:
            v = v[t:b, l:r]
        return np.ascontiguousarray(v[:, :, :3])

    def close(self):
        try:
            if self.bmp:
                gdi32.SelectObject(self.mdc, self.old)
                gdi32.DeleteObject(self.bmp)
            gdi32.DeleteDC(self.mdc)
            user32.ReleaseDC(None, self.hdc)
        except Exception:
            pass


def _grab_screen(q):
    with mss.mss() as s:
        if q.get("target", ["full"])[0] == "window":
            r = window_rect(int(q["hwnd"][0]))
            if r[0] < -30000 or r[2] <= r[0] or r[3] <= r[1]:
                return None
            region = {"left": r[0], "top": r[1], "width": r[2] - r[0], "height": r[3] - r[1]}
        else:
            mons = s.monitors
            m = mons[min(max(1, int(q.get("monitor", ["1"])[0])), len(mons) - 1)]
            region = {"left": m["left"], "top": m["top"], "width": m["width"], "height": m["height"]}
        return np.array(s.grab(region))[:, :, :3]


def make_preview(q):
    img = None
    if q.get("target", ["full"])[0] == "window":
        hwnd = int(q["hwnd"][0])
        r = window_rect(hwnd)
        if r[0] < -30000 or r[2] <= r[0] or r[3] <= r[1]:
            return None
        try:
            img = capture_window(hwnd)
        except Exception:
            img = None
        if img is not None and (img.size == 0 or img.max() == 0):  # blank result -> fall back
            img = None
    if img is None:
        img = _grab_screen(q)
        if img is None:
            return None
    hh, ww = img.shape[:2]
    if ww > 640:
        img = cv2.resize(img, (640, max(1, int(hh * 640 / ww))))
    ok, buf = cv2.imencode(".jpg", img, [cv2.IMWRITE_JPEG_QUALITY, 70])
    return buf.tobytes() if ok else None


class Handler(BaseHTTPRequestHandler):
    server_version = "SmartRec/1.0"

    def log_message(self, *a):
        pass

    def _send(self, code, body, ctype="application/json", extra=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body).encode()
        elif isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self._cors()
        self.end_headers()
        self.wfile.write(body)

    def _origin_ok(self):
        # only pages served from this computer (the recorder itself, or the studio on localhost)
        o = self.headers.get("Origin")
        return not o or bool(re.fullmatch(r"https?://(127\.0\.0\.1|localhost)(:\d+)?", o.rstrip("/")))

    def _cors(self):
        o = self.headers.get("Origin")
        if o and self._origin_ok():
            self.send_header("Access-Control-Allow-Origin", o)
            self.send_header("Vary", "Origin")

    def do_OPTIONS(self):
        if not self._origin_ok():
            return self._send(403, {"error": "forbidden"})
        self._send(204, b"", extra={"Access-Control-Allow-Methods": "GET, POST, OPTIONS",
                                    "Access-Control-Allow-Headers": "Content-Type",
                                    "Access-Control-Allow-Private-Network": "true"})

    def _serve_video(self, path):
        size = os.path.getsize(path)
        start, end, code = 0, size - 1, 200
        rng = self.headers.get("Range")
        if rng and rng.startswith("bytes="):
            a, _, b = rng[6:].partition("-")
            if a:
                start = int(a)
                end = min(int(b), size - 1) if b else size - 1
            elif b:
                start = max(0, size - int(b))
            code = 206
        length = end - start + 1
        self.send_response(code)
        self.send_header("Content-Type", mimetypes.guess_type(path)[0] or "video/mp4")
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(length))
        if code == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        self.end_headers()
        try:
            with open(path, "rb") as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(65536, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionError):
            pass

    def do_GET(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        try:
            if u.path in ("/", "/index.html"):
                with open(os.path.join(HERE, "ui.html"), "rb") as f:
                    self._send(200, f.read(), "text/html; charset=utf-8")
            elif u.path == "/studio":
                with open(os.path.join(HERE, "lecture_studio.html"), "rb") as f:
                    self._send(200, f.read(), "text/html; charset=utf-8")
            elif u.path == "/api/info":
                d = get_info(); d["recordings"] = list_recordings()
                self._send(200, d)
            elif u.path == "/api/status":
                self._send(200, REC.status())
            elif u.path == "/api/recordings":
                self._send(200, list_recordings())
            elif u.path == "/api/tabs":
                self._send(200, scan_tabs())
            elif u.path == "/api/tabs-debug":
                self._send(200, tabs_debug(), "text/plain; charset=utf-8")
            elif u.path == "/api/preview":
                jpg = make_preview(q)
                if jpg:
                    self._send(200, jpg, "image/jpeg")
                else:
                    self._send(404, {"error": "no preview"})
            elif u.path.startswith("/session/"):
                parts = u.path.split("/")   # /session/<id>/preview.mp4
                p = os.path.join(SESS_DIR, os.path.basename(parts[2]), "preview.mp4") if len(parts) >= 4 else ""
                if os.path.isfile(p):
                    self._serve_video(p)
                else:
                    self._send(404, {"error": "not found"})
            elif u.path.startswith("/recordings/"):
                p = os.path.join(OUT_DIR, os.path.basename(u.path))
                if os.path.isfile(p):
                    self._serve_video(p)
                else:
                    self._send(404, {"error": "not found"})
            else:
                self._send(404, {"error": "not found"})
        except Exception as e:
            self._send(500, {"error": str(e)})

    def do_POST(self):
        if not self._origin_ok():
            return self._send(403, {"error": "forbidden"})
        u = urlparse(self.path)
        try:
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(n) or b"{}")
            if u.path == "/api/start":
                cfg = make_cfg(body)
                ok, err = REC.start(cfg)
                self._send(200 if ok else 400, {"ok": ok, "error": err})
            elif u.path == "/api/prefs":   # the page tells us its current settings (used by the S / C keys)
                if isinstance(body.get("body"), dict) and body["body"].get("target"):
                    PREFS["body"] = body["body"]
                if "hotkeys" in body:
                    PREFS["hotkeys"] = bool(body["hotkeys"])
                if "window_only" in body:
                    PREFS["window_only"] = bool(body["window_only"])
                for k in ("start_key", "cont_key"):
                    if body.get(k) in list(HOTKEY_VK) + ["none"]:
                        PREFS[k] = body[k]
                self._send(200, {"ok": True})
            elif u.path == "/api/tabs-cycle":
                try:
                    self._send(200, {"ok": True, "window": cycle_scan(int(body["hwnd"]))})
                except Exception as e:
                    self._send(200, {"ok": False, "error": str(e)})
            elif u.path == "/api/tab-select":
                try:
                    select_tab(int(body["hwnd"]), int(body.get("index", -1)), body.get("title", ""), bool(body.get("keys")))
                    self._send(200, {"ok": True})
                except Exception as e:
                    self._send(200, {"ok": False, "error": str(e)})
            elif u.path == "/api/stop":
                REC.stop()
                self._send(200, {"ok": True})
            elif u.path == "/api/pause":
                self._send(200, {"ok": REC.toggle_pause()})
            elif u.path == "/api/cancel":
                REC.cancel()
                self._send(200, {"ok": True})
            elif u.path == "/api/mark":
                self._send(200, {"ok": REC.mark(), "marks": len(REC.markers)})
            elif u.path == "/api/export":
                try:
                    if REC.busy():
                        raise RuntimeError("Wait until the current recording has finished.")
                    r = export_session(body.get("session", ""), body.get("remove", []))
                    REC.last_saved = r["name"]
                    REC.pending = None
                    self._send(200, dict(r, ok=True))
                except subprocess.CalledProcessError as e:
                    self._send(200, {"ok": False, "error": "ffmpeg failed: " + (e.stderr or b"").decode(errors="ignore")[-300:]})
                except Exception as e:
                    self._send(200, {"ok": False, "error": str(e)})
            elif u.path == "/api/cut-file":
                try:
                    if REC.busy():
                        raise RuntimeError("Wait until the current recording has finished.")
                    self._send(200, dict(cut_file(body.get("name", ""), body.get("remove", [])), ok=True))
                except subprocess.CalledProcessError as e:
                    self._send(200, {"ok": False, "error": "ffmpeg failed: " + (e.stderr or b"").decode(errors="ignore")[-300:]})
                except Exception as e:
                    self._send(200, {"ok": False, "error": str(e)})
            elif u.path == "/api/session-done":
                try:
                    shutil.rmtree(session_dir(body.get("session", "")), ignore_errors=True)
                    if REC.pending == body.get("session"):
                        REC.pending = None
                except Exception:
                    pass
                self._send(200, {"ok": True})
            elif u.path == "/api/delete":
                p = os.path.join(OUT_DIR, os.path.basename(body.get("name", "")))
                if os.path.isfile(p) and p.lower().endswith(".mp4"):
                    os.remove(p)
                    if os.path.isfile(info_path(p)):
                        os.remove(info_path(p))
                self._send(200, {"ok": True})
            elif u.path == "/api/open-folder":
                os.makedirs(OUT_DIR, exist_ok=True)
                os.startfile(OUT_DIR)
                self._send(200, {"ok": True})
            else:
                self._send(404, {"error": "not found"})
        except Exception as e:
            self._send(500, {"error": str(e)})


# --------------------------------------------------------------------------
# Floating control bar (always on top, never takes focus, hidden from the recording)
# --------------------------------------------------------------------------
def control_bar():
    try:
        import tkinter as tk
        root = tk.Tk()
    except Exception as e:
        print("Control bar not available:", e)
        return
    root.withdraw()
    root.title("Smart Recorder controls")
    root.overrideredirect(True)
    root.attributes("-topmost", True)
    root.configure(bg="#2a2140", padx=8, pady=6)
    info = tk.Label(root, bg="#2a2140", fg="white", font=("Segoe UI", 11, "bold"), width=22, anchor="w", cursor="fleur")
    info.pack(side="left")
    armed = [0.0]

    def button(text, color, cmd):
        b = tk.Button(root, text=text, command=cmd, bg=color, fg="white", activebackground=color,
                      activeforeground="white", relief="flat", font=("Segoe UI", 10, "bold"), padx=10, takefocus=0)
        b.pack(side="left", padx=3)
        return b

    def discard():
        if time.time() - armed[0] < 3:
            armed[0] = 0.0
            REC.cancel()
        else:
            armed[0] = time.time()

    pause_b = button("Pause (P)", "#7c3aed", lambda: REC.toggle_pause())
    mark_b = button("Mark (M)", "#c26a00", lambda: REC.mark())
    button("Stop (S)", "#d32f2f", lambda: REC.stop())
    drop_b = button("Discard", "#555065", discard)

    drag = [0, 0]
    info.bind("<Button-1>", lambda e: drag.__setitem__(slice(None), [e.x_root - root.winfo_x(), e.y_root - root.winfo_y()]))
    info.bind("<B1-Motion>", lambda e: root.geometry(f"+{e.x_root - drag[0]}+{e.y_root - drag[1]}"))
    shown, placed = [False], [False]

    def hide_from_capture():
        try:
            root.update_idletasks()
            h = user32.GetAncestor(root.winfo_id(), 2) or root.winfo_id()
            style = user32.GetWindowLongW(h, -20)
            user32.SetWindowLongW(h, -20, style | 0x08000000 | 0x00000080)   # no focus stealing, no taskbar entry
            return bool(user32.SetWindowDisplayAffinity(h, 0x11))            # excluded from screen capture
        except Exception:
            return False

    def tick():
        try:
            active = REC.state in ("calibrating", "recording")
            if active and not shown[0]:
                if not placed[0]:
                    root.update_idletasks()
                    root.geometry(f"+{max(0, (root.winfo_screenwidth() - root.winfo_reqwidth()) // 2)}"
                                  f"+{root.winfo_screenheight() - 120}")
                    placed[0] = True
                root.deiconify()
                hidden = hide_from_capture()
                shown[0] = True
                full = bool(REC.cfg and REC.cfg.target.get("type") == "full")
                if full and not hidden:   # older Windows: the bar would appear in a full-screen video
                    root.withdraw()
            elif not active and shown[0]:
                root.withdraw()
                shown[0] = False
            if active:
                st = REC.status()
                s = int(st["elapsed"])
                if st["state"] == "calibrating":
                    text = "Stay quiet..."
                else:
                    head = "PAUSED" if st["paused"] else "REC"
                    mic = "  voice" if st["voice"] and not st["paused"] else ""
                    text = f"{head} {s // 60}:{s % 60:02d}  marks {st['marks']}{mic}"
                info.config(text=text)
                pause_b.config(text="Resume (P)" if st["paused"] else "Pause (P)")
                drop_b.config(text="Sure? Discard" if time.time() - armed[0] < 3 else "Discard")
        except Exception:
            pass
        root.after(200, tick)

    tick()
    root.mainloop()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=8772)
    ap.add_argument("--no-browser", action="store_true")
    ap.add_argument("--studio", action="store_true", help="open the lecture studio instead of the recorder page")
    a = ap.parse_args()

    srv = None
    for port in range(a.port, a.port + 20):
        try:
            srv = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            break
        except OSError:
            continue
    if not srv:
        sys.exit("Could not open a local port.")

    keyboard.GlobalHotKeys({"<f10>": REC.stop}).start()

    # Keys handled while the recorder runs (only when Ctrl / Alt / Shift / Win are NOT held, so Ctrl+S,
    # Ctrl+C, capital letters etc. keep working normally):
    #   mistake key (M / F9) - while recording: flag a mistake
    #   start key   (S / F7) - start a recording, or stop the one that is running
    #   continue key (C / F8) - when idle: record another clip onto the end of the last video
    # A key press that triggers an action is swallowed, so it is not typed into your app.
    MARK_VK = {"m": 0x4D, "f9": 0x78}
    held = {}

    def kfilter(msg, data):
        swallow = False
        try:
            vk = data.vkCode
            down, up = msg in (0x100, 0x104), msg in (0x101, 0x105)
            if up:
                if held.pop(vk, False):
                    swallow = True
            elif down:
                if held.get(vk):   # auto-repeat while the key is held: ignore but keep swallowing
                    swallow = True
                else:
                    mods = (user32.GetAsyncKeyState(0x11) | user32.GetAsyncKeyState(0x12) |
                            user32.GetAsyncKeyState(0x10) | user32.GetAsyncKeyState(0x5B) |
                            user32.GetAsyncKeyState(0x5C)) & 0x8000
                    if not mods:
                        mark_vk = MARK_VK.get(getattr(REC.cfg, "mark_key", "m")) if REC.cfg else None
                        # start / continue keys only work while switched on in the page (and, if chosen, only
                        # while the selected window is in front)
                        on = PREFS["hotkeys"] and vk in (HOTKEY_VK.get(PREFS["start_key"]),
                                                         HOTKEY_VK.get(PREFS["cont_key"])) and hotkey_window_ok()
                        start_vk = HOTKEY_VK.get(PREFS["start_key"]) if on else None
                        cont_vk = HOTKEY_VK.get(PREFS["cont_key"]) if on else None
                        act = None
                        if REC.state == "recording" and vk == mark_vk:
                            act = REC.mark
                        elif REC.state == "recording" and vk == 0x50:   # P = pause / resume
                            act = REC.toggle_pause
                        elif vk == start_vk and REC.state in ("calibrating", "recording"):
                            act = REC.stop
                        elif vk == start_vk and not REC.busy():
                            act = lambda: threading.Thread(target=hotkey_start, args=(False,), daemon=True).start()
                        elif vk == cont_vk and not REC.busy():
                            act = lambda: threading.Thread(target=hotkey_start, args=(True,), daemon=True).start()
                        if act:
                            held[vk] = True
                            swallow = True
                            act()
        except Exception:
            pass
        if swallow:
            sup = getattr(kl, "suppress_event", None)
            if sup:
                sup()

    kl = keyboard.Listener(win32_event_filter=kfilter)
    kl.start()
    threading.Thread(target=control_bar, daemon=True).start()
    url = f"http://127.0.0.1:{srv.server_port}/"
    print(f"Smart Recorder is running at {url}")
    print("Keep this window open. Press Ctrl+C (or close it) to quit.")
    print("Keys: S = start / stop, C = continue (switch them on in the page first), M = mark a mistake, F10 = stop.")
    if not a.no_browser:
        webbrowser.open(url + "studio" if a.studio else url)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        REC.stop()


if __name__ == "__main__":
    main()
