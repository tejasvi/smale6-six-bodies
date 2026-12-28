#!/usr/bin/env python3
"""numr_x2.py LINES [NP] [DMAX NMAX] (2026-12-24; INPUT 3, hD, leaf 68, kind XT): the earlier exact twin numr_v1 with ONE change in the size test szE: |X|^2 is bounded by re^2 + im^2 (+ remainder) in place of (max + min/2)^2, which is up to 25 percent too large where X is far from both axes. Whole search (tree over the box) for every line; count closed / open."""
import sys, os, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import numr_v1 as N; import klf as K
T = 1 << 64
def nsqU(X): c = X[0]; rho = K.l_(X) + X[5]; return c[0] * c[0] + c[1] * c[1] + 2 * rho * (K.nU(c) + 1) + rho * rho          # upper bound of |X|^2, scale 2^128
def szE2(r, R, m, X, W, L, out=None):
    mag, low = K.mag, K.low; m1 = mag(m); m0 = max(0, low(m)); rU = mag(r); RU = mag(R); rL = max(0, low(r)); RL = max(0, low(R)); Ll = max(0, low(L)); M1 = T + rU + RU + m1; w = mag(W); P = rL + RL + (rL * RL >> 64) + ((T + rL + RL) * m0 >> 64)
    c1 = 10000 * m1 <= 2528 * (T + rL + RL + m1); a, b = M1 * w ** 3 * nsqU(X), (P * Ll) ** 3
    if out is not None: out.update(ratio=a / max(1, b), old=M1 * w ** 3 * mag(X) ** 2 / max(1, b), kap=int(c1))
    return c1 and a < b
N.szE = szE2
def one(l):
    nm, sd, cls, nu, pc, h, P = N.parse(l); t, n, O = N.search('XT', pc, h, P, dmax=DM, nmax=NM); q3 = -pc[2] * T // h[2]; F = []
    for a in range(-4, 5):
        for b in range(-4, 5):
            o = {}; c = (a * T // 4, 1 << 40, b * T // 4, 1 << 40, q3 + (1 << 30), 1 << 30)
            try: N.box('XT', pc, h, P, c, o)
            except Exception: continue
            if 'ratio' in o: F.append((o['ratio'], o['old']))
    return nm, t is not None, n, len(O), max((x[0] for x in F), default=None), max((x[1] for x in F), default=None), len(F)
if __name__ == '__main__':
    NP = int(sys.argv[2]) if len(sys.argv) > 2 else 8; DM = int(sys.argv[3]) if len(sys.argv) > 3 else 14; NM = int(sys.argv[4]) if len(sys.argv) > 4 else 400; c = o = 0
    with mp.get_context('fork').Pool(NP) as P:
        for nm, ok, n, op, r2, r1, nf in P.imap(one, [l for l in open(sys.argv[1]) if l.split(' ', 2)[1] == 'S']):
            c += ok; o += not ok; print(nm, 'CLOSED' if ok else 'OPEN', 'boxes', n, 'open boxes', op, 'on the face: ratio new %s old %s at %d points' % ('%.4f' % r2 if r2 else '-', '%.4f' % r1 if r1 else '-', nf), flush=True)
    print('END closed', c, 'open', o)
