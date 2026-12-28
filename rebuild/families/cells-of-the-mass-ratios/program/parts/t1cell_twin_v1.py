#!/usr/bin/env python3
"""input 33b, region A1; unknowns P): T1 at a box with three zeros by CELLS, sharp version, exact whole-number twin of PZT1T.CellV1: parts A of the masses (ends in sixteenths) and over each part a quadtree of squares (centre a, b, half side e, units 2^-64) in the plane of the roots s of s^3 = P s + Q.
Over a part every unknown lies in a DISC (centre, radius rho with ra^2 + rb^2 <= rho^2, real and imaginary range apart).  For |s - s0| <= dl (dl >= sqrt 2 e):
  "ex": lower bound of |s0^3 - P0 s0 - Q0| > dl N(3 s0^2 - P0) + 3 dl^2 N(s0) + dl^3 + rP m + rQ     (m = N(s0) + dl);

Everything at the scale 2^192 without rounding; N(a, b) = max + min / 2 >= |a + i b|.
run: t1cell_twin_v1.py NP OUT.tsv COVER .."""
import sys, os, time; sys.set_int_max_str_digits(0)
import fwb1_t1box_v1 as TB, gb_hold3_v1 as H3
from math import isqrt
T64, T128 = 1 << 64, 1 << 128
def N(a, b): a, b = abs(a), abs(b); return a + (b + 1) // 2 if a >= b else b + (a + 1) // 2
def csq(n): r = isqrt(n); return r + (r * r < n)
cm = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def dl(e): return (99 * e + 69) // 70 + 1
class Box:
    def __init__(s, C, ci, hi, EX, J, qmax=9, most=20000, fine=1):
        s.C, s.c, s.h, s.EX, s.J, s.qmax, s.most, s.fine = C, [int(v) for v in ci], [int(v) for v in hi], EX, J, qmax, most, fine; s.js = H3.jsT('P', J); s.D = {j: (TB.digs(C['cen_st'][j][0][0]), TB.digs(C['cen_st'][j][0][1])) for j in s.js}; s.n = s.k = s.x = 0; s.why = []; s.deep = 0
    def data(s, A):
        W = TB.weights(A); Y = [((0, 0), 0)] * 30; RY = {}
        for j in s.js: a, ra = TB.rgw(W, s.D[j][0], int(s.C['rinN'][j])); b, rb = TB.rgw(W, s.D[j][1], int(s.C['rinN'][30 + j])); Y[j] = ((a, b), csq(ra * ra + rb * rb)); RY[j] = (ra, rb)
        lo = [(16 * c + h * a[0]) // 16 for c, h, a in zip(s.c, s.h, A)]; hi = [-(-(16 * c + h * a[1]) // 16) for c, h, a in zip(s.c, s.h, A)]; c2 = [(l + u) // 2 for l, u in zip(lo, hi)]; h2 = [max(c - l, u - c) for c, l, u in zip(c2, lo, hi)]
        X = lambda j: (Y[j], ((T64, 0), 0) if j == s.J else Y[H3.vpl(s.J, j)], ((0, 0), 0) if j == s.J else Y[H3.wpl(s.J, j)]); R = [X(4 + k) for k in range(6)]; mp, mq = N(*Y[28][0]) + Y[28][1], N(*Y[29][0]) + Y[29][1]; w = H3.root(mp, mq); return Y, RY, R, TB.masses(c2, h2, s.EX), c2, h2, w
    def ex(s, Y, a, b, d):
        s0 = (a, b); P, rP = Y[28]; Q, rQ = Y[29]; s2 = cm(s0, s0); s3 = cm(s2, s0); Ps = cm(P, s0); F = (s3[0] - Ps[0] * T64 - Q[0] * T128, s3[1] - Ps[1] * T64 - Q[1] * T128); n = N(a, b); B = d * N(3 * s2[0] - P[0] * T64, 3 * s2[1] - P[1] * T64) + 3 * d * d * n + d ** 3 + rP * (n + d) * T64 + rQ * T128
        u, v = abs(F[0]), abs(F[1]); return max(u, v) > B or 12 * (u + v) > 17 * B
    def ent(s, R, a, b, d):
        s0 = (a, b); m = N(a, b) + d; s2 = cm(s0, s0); o = []
        for (E, rE), (O, rO), (W, rW) in R:
            u, v = cm(s0, O), cm(s2, W); c = (E[0] * T128 + u[0] * T64 + v[0], E[1] * T128 + u[1] * T64 + v[1]); t = cm(s0, W); r = rE * T128 + m * rO * T64 + m * m * rW + d * N(O[0] * T64 + 2 * t[0], O[1] * T64 + 2 * t[1]) + d * d * N(*W); cr = (c[0] + T128 // 2) >> 128, (c[1] + T128 // 2) >> 128; r += N(c[0] - cr[0] * T128, c[1] - cr[1] * T128); o.append((cr[0], cr[1], -(-r >> 128)))
        return o
    def quad(s, Y, R, M, a, b, e, k):
        d = dl(e)
        if s.ex(Y, a, b, d): s.x += 1; return ('ex',)
        U = s.ent(R, a, b, d); q = dict(ml=M[0], mh=M[1], cr=[u[0] for u in U], ci=[u[1] for u in U], r=[u[2] for u in U]); v = TB.value(q)
        if v < 1:
            D = TB.disc(M, U, q['r'])
            if D: s.k += 1; s.deep = max(s.deep, k); return ('kl', D)
        if k == s.qmax or s.k > s.most: s.why.append((round(v, 2), k)); return None
        f = e // 2; o = []
        for x, y in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
            t = s.quad(Y, R, M, a + x * f, b + y * f, f, k + 1)
            if t is None: return None
            o.append(t)
        return ('nd', *o)
    def part(s, A, tryq=True):
        Y, RY, R, M, c2, h2, w = s.data(A)
        if not M: return None
        e0 = (w >> s.qmax) + 1; e = e0 << s.qmax; k0, x0 = s.k, s.x; t = s.quad(Y, R, M, 0, 0, e, 0) if tryq else None
        if t is not None: s.n += 1; return dict(kind='Q', A=A, Y=Y, RY=RY, R=R, M=M, c2=c2, h2=h2, e0=e0, w=w, t=t, k=s.k - k0, x=s.x - x0)
        s.k, s.x = k0, x0; best = None
        for a in range(3):
            l, u = A[a]
            if u - l <= s.fine: continue
            m = (l + u) // 2; r = 0
            for q in ((l, m), (m, u)):
                B = tuple(q if b == a else A[b] for b in range(3)); Y, _, R, _, _, _, w = s.data(B); r += sum(z[0][1] / (abs(z[0][0][0]) + abs(z[0][0][1]) + 1) + z[1][1] * w / T64 / (abs(z[0][0][0]) + abs(z[0][0][1]) + 1) for z in R) + 3 * (Y[28][1] + Y[29][1]) / T64
            if best is None or r < best[0]: best = (r, a, m)
        if best is None: return None
        _, a, m = best; l, u = A[a]; L = s.part(tuple((l, m) if b == a else A[b] for b in range(3)))
        if L is None: return None
        U = s.part(tuple((m, u) if b == a else A[b] for b in range(3))); return None if U is None else (a, m, L, U)
    def run(s): return s.part(((-16, 16),) * 3)
    def best(s):      # fewest kills over some depths
        o = None
        for q in (3, 4, 5, 6, 7):
            s.qmax = q; s.n = s.k = s.x = 0; s.why = []; s.most = o[0] if o else 20000; t = s.run()
            if t is not None and (o is None or s.k + s.x // 4 < o[0]): o = (s.k + s.x // 4, q, t, s.n, s.k, s.x)
        return o
def work(a):
    import gzip, pickle
    f, i = a; d = pickle.load(gzip.open(f)); b = d['boxes'][i]; EX = [list(map(int, r)) for r in d['EX']]; J = int(b['J']); t0 = time.time(); B = Box(b['C'], b['ci'], b['hi_'], EX, J); o = B.best(); return (f, i, o and o[1], o and o[3], o and o[4], o and o[5], time.time() - t0, B.why[-3:] if o is None else '')
if __name__ == '__main__':
    import gzip, pickle
    from multiprocessing import Pool
    J_ = []
    for f in sys.argv[3:]:
        g, _, ix = f.partition(':'); d = pickle.load(gzip.open(g)); J_ += [(g, i) for i, b in enumerate(d['boxes']) if str(b['kind']).lower() == 'three' and (not ix or str(i) in ix.split(','))]
    with Pool(int(sys.argv[1])) as p, open(sys.argv[2], 'w') as o:
        for r in p.imap_unordered(work, J_, 1): print(os.path.basename(r[0]).replace('.pkl.gz', ''), 'box', r[1], 'depth', r[2], 'parts', r[3], 'kills', r[4], 'without root', r[5], '%.1f s' % r[6], r[7], flush=True); o.write('\t'.join(map(str, r)) + '\n')
