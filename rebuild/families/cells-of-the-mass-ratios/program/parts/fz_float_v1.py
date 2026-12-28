#!/usr/bin/env python3
"""float twin of the box checks of FZLT.BoxV1 (certificate with the residual part exact or by norms, slopes in degree DM; kill test), for ALL boxes of a tree at once (numpy).
Same formulas for the errors as PKLF.FastV3 (per real part: n_x e_y + n_y e_x + e_x e_y, degree tails of the product, rounding).  Used to CHOOSE the form of every box, the inner radii rinN (upper bounds) and the centres of the kill; Lean checks everything exactly.
choose(P, O, KP, KO, boxes, joins) -> per box dict(nrm, km, km2, rin (20 whole numbers), cs, val, kill)."""
import numpy as np, re
S64 = 2.0 ** -64
def monos(D): return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
_T = {}
class Tab:
    def __init__(s, D):
        s.D = D; s.m = monos(D); s.n = len(s.m); ix = {t: i for i, t in enumerate(s.m)}; s.deg = np.array([sum(t) for t in s.m]); s.cnt = [int((s.deg <= d).sum()) for d in range(D + 1)]
        s.ks = [np.array([ix[tuple(a + b for a, b in zip(t, u))] for u in s.m[:s.cnt[D - sum(t)]]]) for t in s.m]; s.G = np.zeros((D + 1, s.n)); s.G[s.deg, np.arange(s.n)] = 1; s.up = np.array([[1.0 if i + j > D else 0.0 for j in range(D + 1)] for i in range(D + 1)]); s.rd = 2 * s.n * S64
def tab(D):
    if D not in _T: _T[D] = Tab(D)
    return _T[D]
class M:   # model: coefficients (.., n) complex; errors of real and imaginary part; outer error
    __slots__ = ('c', 'er', 'ei', 'E', '_n')
    def __init__(s, c, er, ei, E): s.c, s.er, s.ei, s.E, s._n = c, er, ei, E, None
    def nd(s, t):
        if s._n is None: s._n = (np.abs(s.c.real) @ t.G.T, np.abs(s.c.imag) @ t.G.T)
        return s._n
    def mag(s): return np.abs(s.c.real).sum(-1) + np.abs(s.c.imag).sum(-1) + s.er + s.ei + s.E
def cut(t, x, T):   # model of degree t.D cast to T.D: the higher part goes into the errors
    if T.D == t.D: return x
    hi = x.c[..., T.n:]; return M(x.c[..., :T.n], x.er + np.abs(hi.real).sum(-1), x.ei + np.abs(hi.imag).sum(-1), x.E)
def mul(t, a, b):
    sh = np.broadcast_shapes(a.c.shape[:-1], b.c.shape[:-1]); o = np.zeros(sh + (t.n,), complex); nz = np.nonzero(np.abs(a.c).reshape(-1, t.n).any(0))[0]; nb = np.nonzero(np.abs(b.c).reshape(-1, t.n).any(0))[0]
    if len(nb) < len(nz): return mul(t, b, a)
    for i in nz: k = t.ks[i]; o[..., k] += a.c[..., i:i + 1] * b.c[..., :len(k)]
    ar, ai = a.nd(t); br, bi = b.nd(t); hi = lambda x, y: np.einsum('...i,ij,...j->...', x, t.up, y); s = lambda x: x.sum(-1); cr = lambda nx, ex, ny, ey: (s(nx) + ex) * ey + s(ny) * ex
    er = cr(ar, a.er, br, b.er) + cr(ai, a.ei, bi, b.ei) + hi(ar, br) + hi(ai, bi) + t.rd; ei = cr(ar, a.er, bi, b.ei) + cr(ai, a.ei, br, b.er) + hi(ar, bi) + hi(ai, br) + t.rd
    ma, mb = s(ar) + s(ai) + a.er + a.ei, s(br) + s(bi) + b.er + b.ei; return M(o, er, ei, a.E * mb + b.E * ma + a.E * b.E)
def add(a, b, sg=1): return M(a.c + sg * b.c, a.er + b.er, a.ei + b.ei, a.E + b.E)
def km(a, r, i): return M(a.c * complex(r, i), abs(r) * a.er + abs(i) * a.ei, abs(r) * a.ei + abs(i) * a.er, a.E * (abs(r) + abs(i)))
def cst(t, B, r, i): c = np.zeros((B, t.n), complex); c[:, 0] = complex(r, i); z = np.zeros(B); return M(c, z, z, z)
def run(t, env, P, B):
    g = []
    for q in P:
        k = q[0]
        if k == 'var': v = env[q[1]]
        elif k == 'cst': v = cst(t, B, q[1], q[2])
        elif k == 'add': v = add(g[q[1]], g[q[2]])
        elif k == 'sub': v = add(g[q[1]], g[q[2]], -1)
        elif k == 'mul': v = mul(t, g[q[1]], g[q[2]])
        elif k == 'neg': v = km(g[q[1]], -1, 0)
        elif k == 'kmul': v = km(g[q[1]], q[2], q[3])
        else: raise ValueError(q)
        g.append(v)
    return g
def lift(x): return M(x.c[:, None, :], x.er[:, None], x.ei[:, None], x.E[:, None])
def runS(t, env, P, B, N):   # values and slopes (.., N unknowns)
    g, s = [], []; z = np.zeros((B, N))
    for q in P:
        k = q[0]
        if k == 'var':
            v = env[q[1]]; c = np.zeros((B, N, t.n), complex)
            if q[1] >= N + 3: c[:, q[1] - N - 3, 0] = 1
            d = M(c, z, z, z) if q[1] >= N + 3 else None
        elif k == 'cst': v, d = cst(t, B, q[1], q[2]), None
        elif k in ('add', 'sub'):
            sg = 1 if k == 'add' else -1; v = add(g[q[1]], g[q[2]], sg); a, b = s[q[1]], s[q[2]]; d = (None if b is None else km(b, sg, 0)) if a is None else a if b is None else add(a, b, sg)
        elif k == 'mul':
            A, B_ = g[q[1]], g[q[2]]; v = mul(t, A, B_); a, b = s[q[1]], s[q[2]]; d = None
            if b is not None: d = mul(t, lift(A), b)
            if a is not None: e = mul(t, a, lift(B_)); d = e if d is None else add(d, e)
        elif k == 'neg': v = km(g[q[1]], -1, 0); d = None if s[q[1]] is None else km(s[q[1]], -1, 0)
        elif k == 'kmul': v = km(g[q[1]], q[2], q[3]); d = None if s[q[1]] is None else km(s[q[1]], q[2], q[3])
        else: raise ValueError(q)
        g.append(v); s.append(d)
    return g, s
def dec(v, n):   # n fields of 96 bits, sign in the last bit -> floats of scale 2^-64
    b = np.frombuffer(int(v).to_bytes(12 * n, 'little'), dtype='<u4').reshape(n, 3).astype(float); lo = np.frombuffer(int(v).to_bytes(12 * n, 'little'), dtype='<u4').reshape(n, 3)[:, 0]; m = (np.floor(b[:, 0] / 2) + b[:, 1] * 2.0 ** 31 + b[:, 2] * 2.0 ** 63) * S64; return np.where(lo & 1, -m, m)
def prog2(txt):
    pt = re.search(r'prog2 : List Ins := \[(.*?)\]\n', txt, re.S).group(1); return [(a,) + tuple(int(v.strip('()')) for v in b.split()) for a, b in re.findall(r'\.(\w+)((?: \(?-?\d+\)?)+)', pt)], [int(v) for v in re.search(r'out2 : List Nat := \[(.*?)\]', txt).group(1).split(',')]
def choose(P, O, KP, KO, C, joins, psi, mar=1e-6, forms=((1, 4), (1, 5), (0, 4), (0, 5), (1, 6), (0, 6)), kkits=(4, 5, 6, 8, 10)):
    """C: list of dict(ci, hi, cen_st, Y_st, radN, rinN); joins: (i, j, P) with i -> j (inner location of i); psi: (B, 35 or 165) floats of the eleventh polynomial in the order of monos(8)"""
    B, N = len(C), 10; t8 = tab(8); T = tab(10); z = np.zeros(B); rad = np.array([[float(int(v)) for v in c['radN']] for c in C]) * S64; rin0 = np.array([[float(int(v)) for v in c['rinN']] for c in C]) * S64; cen = np.zeros((B, 10, T.n), complex); Y = np.zeros((B, 10, 10, 20), complex); cc = np.array([[float(int(v)) for v in c['ci']] for c in C]) * S64; hh = np.array([[float(int(v)) for v in c['hi']] for c in C]) * S64
    for b, c in enumerate(C):
        for l in range(10): cen[b, l, :t8.n] = dec(c['cen_st'][l][0][0], t8.n) + 1j * dec(c['cen_st'][l][0][1], t8.n)
        for a in range(10):
            for j in range(10): Y[b, a, j] = dec(c['Y_st'][a][j][0][0], 20) + 1j * dec(c['Y_st'][a][j][0][1], 20)
    par = []
    for k in range(3): q = np.zeros((B, T.n), complex); q[:, 0] = cc[:, k]; q[:, 1 + k] = hh[:, k]; par.append(M(q, z, z, z))
    zero = M(np.zeros((B, T.n), complex), z, z, z); C10 = [M(cen[:, l], z, z, z) for l in range(10)]; g = run(T, par + [zero] * 10 + C10, P, B); F = [g[o] for o in O]; nF = np.array([f.mag() for f in F]).T; nY = np.abs(Y.real).sum(-1) + np.abs(Y.imag).sum(-1); ns = 1e-14 * nY.sum(-1); ns = np.concatenate([ns, ns], 1); An = np.einsum('baj,bj->ba', nY, nF); Ae = np.zeros((B, 10))
    for a in range(10):
        q = None
        for j in range(10): y = np.zeros((B, T.n), complex); y[:, :20] = Y[:, a, j]; p = mul(T, M(y, z, z, z), F[j]); q = p if q is None else add(q, p)
        Ae[:, a] = q.mag()
    Bm = {}; r2 = rad[:, :10] + rad[:, 10:]
    for D in sorted({d for _, d in forms}):
        t = tab(D); env = [cut(T, x, t) for x in par] + [cut(T, zero, t)] * 10 + [M(x.c, x.er, x.ei, x.E + r2[:, l]) for l, x in enumerate(cut(T, x, t) for x in C10)]; _, s = runS(t, env, P, B, N); Sm = [s[o] for o in O]; c = np.zeros((B, 10, 10, t.n), complex); er = np.zeros((B, 10, 10)); ei = er.copy(); E = er.copy(); c[:, range(10), range(10), 0] = 1
        y20 = min(20, t.n); Yr, Yi = np.abs(Y.real), np.abs(Y.imag); G4 = tab(3).G; yr, yi = Yr @ G4.T, Yi @ G4.T; up = t.up[:4]
        for j in range(10):
            x = Sm[j]
            if x is None: continue
            for i in range(20): k = t.ks[i]; c[..., k] -= Y[:, :, j, i][:, :, None, None] * x.c[:, None, :, :len(k)]
            sr, si = x.nd(t); hi = lambda p, q: np.einsum('bai,ij,bcj->bac', p, up, q); u = lambda p: p.sum(-1)[:, :, None]; er += u(yr[:, :, j]) * x.er[:, None] + u(yi[:, :, j]) * x.ei[:, None] + hi(yr[:, :, j], sr) + hi(yi[:, :, j], si) + t.rd; ei += u(yr[:, :, j]) * x.ei[:, None] + u(yi[:, :, j]) * x.er[:, None] + hi(yr[:, :, j], si) + hi(yi[:, :, j], sr) + t.rd; E += (u(yr[:, :, j]) + u(yi[:, :, j])) * x.E[:, None]
        Bm[D] = np.abs(c.real).sum(-1) + np.abs(c.imag).sum(-1) + er + ei + E
    # room of the joins: rin_i < rad_j - |v_i - v_j| at the common point
    room = np.full((B, 20), np.inf); E8 = np.array(t8.m)
    for i, j, P_ in joins:
        v = []
        for q in (i, j): x = np.array([(int(P_[k]) - int(C[q]['ci'][k])) / int(C[q]['hi'][k]) for k in range(3)]); w = np.prod(x[None, :] ** E8, axis=1); v.append(cen[q, :, :t8.n] @ w)
        d = v[0] - v[1]; room[i] = np.minimum(room[i], rad[j] - np.concatenate([np.abs(d.real), np.abs(d.imag)]))
    out = [None] * B
    for nrm, D in forms:
        val = (An if nrm else Ae) + np.einsum('bac,bc->ba', Bm[D], r2); v2 = np.concatenate([val, val], 1) * (1 + mar) + 40 * S64 + ns   # ns: the rounding of this float program and of the kits, seen through Y (matters for radii below 1e-8)
        for b in range(B):
            if out[b] is None and (v2[b] < rad[b] * (1 - mar)).all() and (v2[b] < room[b] * (1 - 1e-3)).all(): out[b] = dict(nrm=nrm, km=D, rin=[int(np.ceil(x / S64)) + 1 for x in v2[b]], val=float((v2[b] / rad[b]).max()))
    for b in range(B):
        if out[b] is None: out[b] = dict(nrm=0, km=6, rin=[int(v) for v in C[b]['rinN']], val=9.0)   # the maker's own form and radii
    # kill
    ps = np.zeros((B, T.n), complex); ps[:, :psi.shape[1]] = psi; left = list(range(B)); K10 = M(ps, z, z, z)
    for D in kkits:
        t = tab(D); sl = lambda x: M(x.c[left], x.er[left], x.ei[left], x.E[left]); w = lambda x, l: M(x.c, x.er, x.ei, x.E + r2[left][:, l]); env = [sl(cut(T, x, t)) for x in par] + [sl(cut(T, zero, t))] * 11 + [w(sl(cut(T, x, t)), l) for l, x in enumerate(C10)] + [sl(cut(T, K10, t))]; g = run(t, env, KP, len(left)); keep = []
        X = [g[o] for o in KO]; R = np.array([(x.mag() - np.abs(x.c[:, 0].real) - np.abs(x.c[:, 0].imag)) / x.c[:, 0].real for x in X]).T; pos = np.array([x.c[:, 0].real > 0 for x in X]).all(0)
        for q, b in enumerate(left):
            m = float(R[q].max()) if pos[q] else 9.
            if m < .97 or D == kkits[-1]: out[b].update(km2=D, kill=m if m > 0 else 9., cs=[(int(round(float(x.c[q, 0].real) * 2.0 ** 64)), int(round(float(x.c[q, 0].imag) * 2.0 ** 64))) for x in X])
            else: keep.append(b)
        left = keep
        if not left: break
    return out
