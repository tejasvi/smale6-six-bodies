0
from functools import lru_cache
DEG = 8
_M = {}
def monoF(XG, P):
    key = (id(XG), P)
    if key in _M: return _M[key]
    if len(_M) > 64: _M.clear()
    D = XG.D; pw = []
    for i in range(3):
        A = [0] * 10; A[0], A[1 + i] = int(P[i] * D // 1), int(P[3 + i] * D // 1); q = XG.GQ(0, A, [0] * 10, 2); l = [XG.gint(1), q]
        for n in range(DEG - 1): l.append(XG.mul(l[-1], q))
        pw.append(l)
    _M[key] = {(a, b, c): XG.mul(XG.mul(pw[0][a], pw[1][b]), pw[2][c]) for a in range(DEG + 1) for b in range(DEG + 1 - a) for c in range(DEG + 1 - a - b)}
    return _M[key]
def pieceF(XG, o, ep, en, dR, dI, rR, rI, P):
    M = monoF(XG, P); a, b, r = [0] * 10, [0] * 10, (rR + rI) * XG.D
    for t in set(dR) | set(dI):
        g, x, y = M[t], dR.get(t, 0), dI.get(t, 0); r += (abs(x) + abs(y)) * g.r
        for k in range(10): a[k] += x * g.a[k]; b[k] += y * g.a[k]
    sh = 64 + en; return XG.GQ(o, [(v << ep) >> sh for v in a], [(v << ep) >> sh for v in b], ((r << ep) >> sh) + 22)
def piece_HF(XG, WS, polys, rin, box, ts6, EX, E2, cls, side, m, h):
    S, Cd, td, tH, _ = WS.piece_H(polys, rin, box, ts6, EX, E2, cls, side, m, h); P = tuple(m) + tuple(h)
    return S, Cd, td, tH, [pieceF(XG, EX[j], max(E2[j], 0), max(-E2[j], 0), polys[j][0], polys[j][1], rin[j], rin[6 + j], P) for j in range(6)]

from fractions import Fraction as Fr
from math import comb
TRI = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
_B = {}
def _tab(P):
    0
    if P in _B: return _B[P]
    if len(_B) > 64: _B.clear()
    m, h = P[:3], P[3:]; c = [[[comb(n, i) * m[a] ** (n - i) * h[a] ** i if i <= n else Fr(0) for i in range(3)] for n in range(DEG + 1)] for a in range(3)]; Q = [abs(m[a]) + h[a] for a in range(3)]; T = {}
    for a in range(DEG + 1):
        for b in range(DEG + 1 - a):
            for d in range(DEG + 1 - a - b): e = [c[0][a][i] * c[1][b][j] * c[2][d][k] for i, j, k in TRI]; T[a, b, d] = (e, Q[0] ** a * Q[1] ** b * Q[2] ** d - sum(abs(x) for x in e))
    _B[P] = T; return T
def _fl(x): return x.numerator // x.denominator
def pieceB(XG, o, ep, en, dR, dI, rR, rI, P):
    T = _tab(P); sc = Fr(2 ** ep, 2 ** (4 + en)); E = []
    for d in (dR, dI): E.append([_fl(sum((x * T[t][0][n] for t, x in d.items()), Fr(0)) * sc) for n in range(10)])
    rest = sum((abs(x) * T[t][1] for d in (dR, dI) for t, x in d.items()), Fr(0)); r = (rest + rR + rI) * sc; return XG.GQ(o, E[0], E[1], max(-_fl(-r), 0) + 21)
def piece_HB(XG, WS, polys, rin, box, ts6, EX, E2, cls, side, m, h):
    S, Cd, td, tH, _ = WS.piece_H(polys, rin, box, ts6, EX, E2, cls, side, m, h); P = tuple(Fr(x) for x in m) + tuple(Fr(x) for x in h)
    return S, Cd, td, tH, [pieceB(XG, EX[j], max(E2[j], 0), max(-E2[j], 0), polys[j][0], polys[j][1], rin[j], rin[6 + j], P) for j in range(6)]

def ip_of(P):
    0
    e = max(Fr(x).denominator for x in P).bit_length() - 1; W = 2 ** e; v = [Fr(x) * W for x in P]; assert all(x.denominator == 1 for x in v), 'not dyadic'; return (e,) + tuple(int(x) for x in v)
def tab_rows(I, ts):
    e, M, H, W = I[0], I[1:4], I[4:7], 2 ** I[0]; c = [[[comb(n, i) * M[a] ** (n - i) * H[a] ** i if i <= n else 0 for i in range(3)] for n in range(DEG + 1)] for a in range(3)]; out = []
    for a, b, d in ts:
        w = W ** (6 - a - b - d); r = [c[0][a][i] * c[1][b][j] * c[2][d][k] * w for i, j, k in TRI]; out.append((a, b, d) + tuple(r) + ((abs(M[0]) + H[0]) ** a * (abs(M[1]) + H[1]) ** b * (abs(M[2]) + H[2]) ** d * w - sum(abs(x) for x in r),))
    return out
def z_(v): return '(%d)' % v if v < 0 else '%d' % v
def ip_lean(I): return '⟨%s⟩' % ', '.join(z_(x) for x in I)
def tab_lean(I, ts): return '[%s]' % ', '.join('⟨%s⟩' % ', '.join(z_(x) for x in r) for r in tab_rows(I, ts))

def ip2_of(P, ts): return (max(sum(t) for t in ts),) + ip_of(P)
def tab2_rows(I, ts):
    g, e, M, H, W = I[0], I[1], I[2:5], I[5:8], 2 ** I[1]; c = [[[comb(n, i) * M[a] ** (n - i) * H[a] ** i if i <= n else 0 for i in range(3)] for n in range(g + 1)] for a in range(3)]; out = []
    for a, b, d in ts:
        w = W ** (g - a - b - d); r = [c[0][a][i] * c[1][b][j] * c[2][d][k] * w for i, j, k in TRI]; out.append((a, b, d) + tuple(r) + ((abs(M[0]) + H[0]) ** a * (abs(M[1]) + H[1]) ** b * (abs(M[2]) + H[2]) ** d * w - sum(abs(x) for x in r),))
    return out
def tab2_lean(I, ts): return '[%s]' % ', '.join('⟨%s⟩' % ', '.join(z_(x) for x in r) for r in tab2_rows(I, ts))
