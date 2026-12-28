"""i_start_v1.py: start values of the eight large zeros O_40 .. O_47 in the unknowns of kind I (U2, V3, p, q, al, be, ga, 1/3) at any pins (e, s, v):
Newton along the line from the nearest cell that has them (h_start_v1.follow, step control), the next nearest if a zero is lost or two zeros fall together."""
import json, math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from h_start_v1 import follow
T = []


def load(f=None):
    if T: return T
    for k, z in json.load(open(f or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'starts_large_solutions.json'))).items():
        e0, e1, v0, v1, sl = [int(x) for x in k.split(',')]; qa, qb = 351 + 32 * (sl - 11), 385 + 32 * (sl - 11); T.append(((e0 + e1) / 2048., (qa ** 4 + qb ** 4) / 2.0 ** 41, (v0 + v1) / 2048., k, {n: np.array([complex(*c) for c in w] + [1 / 3.], complex) for n, w in z.items()}))
    return T


def dist(p, t): return 3 * abs(math.log(p[0] / t[0])) + abs(math.log(p[1] / t[1])) + 4 * abs(p[2] - t[2])


def apart(Z):
    """least distance of two of the zeros (also of one from the negative of another), largest unknown difference in units of its size"""
    n, m = sorted(Z), 9.
    for i, a in enumerate(n):
        for b in n[i + 1:]:
            for sg in (1, -1):
                y = Z[b].copy(); y[4:7] *= sg; m = min(m, float(np.max(np.abs(Z[a][2:7] - y[2:7]) / np.maximum(np.abs(Z[a][2:7]), .05))))
    return m


def starts(ch, p, tries=6):
    """dict name -> zero at the pins p, info"""
    info = []
    for t in sorted(load(), key=lambda t: dist(p, t))[:tries]:
        q = [t[0], t[1], t[2]]; o = {}
        for n, x in t[4].items():
            y, rr = ch.KJ.zero(np.array(q), x); o[n] = follow(ch.KJ, y, q, p) if rr < 1e-8 and np.max(np.abs(y - x) / np.maximum(np.abs(x), .02)) < .2 else None
        lost = [n for n in o if o[n] is None]
        if lost: info.append('%s lost %s' % (t[3], ' '.join(lost))); continue
        a = apart(o)
        if a < 1e-3: info.append('%s two zeros together %.1e' % (t[3], a)); continue
        return o, 'from %s, least distance %.3f' % (t[3], a)
    return {('O_%d' % k): None for k in range(40, 48)}, '; '.join(info)


