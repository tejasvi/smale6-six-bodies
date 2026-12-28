"""What a whole box needs from a cell: the names of boxes, halving, and following the solutions from a start point to the middle of a box."""
import contextlib
import io
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
import npa_kt4_emit_s6f_pm_v3 as EM
MODE = os.environ.get('MODE', 'FU')
if MODE == 'U4':
    import npa_kt4_emit_s6f_pm_v4 as EM4

KB = os.path.dirname(HERE)
GX = os.path.join(KB, 'data', 'equations_s.json')
ONLY = {'A': 'PFcP,PFcM,PFf,PFcTPM,PFcTMP', 'B': 'PFdP,PFdM,PFdTPM,PFdTMP', 'E': 'PFe'}
REF = (Fr(1, 512), Fr(1, 100), Fr(94, 4096)) if MODE != 'U4' else (Fr(1, 128), Fr(1, 50), Fr(188, 4096))
if os.environ.get('REF'):
    REF = tuple(Fr(x) for x in os.environ['REF'].split())


SC = EM.SC
PY = sys.executable


def name_of(c):
    w0, w1, q0, q1, s0, s1 = c
    f = lambda x, d: int(x * d) if (x * d).denominator == 1 else int(x * d * 1000)
    return 'W%dX%dQ%dX%dS%dX%d' % (f(w0, 2 ** 20), f(w1 - w0, 2 ** 20), f(q0, 102400), f(q1 - q0, 102400), f(s0, 2 ** 20), f(s1 - s0, 2 ** 20))


def walk(fam, c, src, dst, steps):
    box = EM.boxes(*c)[fam]
    env = dict(os.environ, ONLY=ONLY[fam])
    r = subprocess.run([PY, '-I', os.path.join(HERE, 'npa_seedwalk_v1.py'), GX, src, box, dst, str(steps)], env=env, stdin=subprocess.DEVNULL,
                       capture_output=True, text=True, timeout=1800)
    return r.returncode == 0 and os.path.exists(dst), (r.stdout + r.stderr).strip().splitlines()[-1:] if (r.stdout + r.stderr).strip() else []


def halves(c, ax):
    c = list(c)
    lo, hi = c[2 * ax], c[2 * ax + 1]
    m = (lo + hi) / 2
    a, b = list(c), list(c)
    a[2 * ax + 1] = m
    b[2 * ax] = m
    return tuple(a), tuple(b)
