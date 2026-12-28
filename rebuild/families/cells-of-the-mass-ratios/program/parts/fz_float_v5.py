#!/usr/bin/env python3
"""v4 with ROOM per form): float twin of the certificate FZLT.Dt.certX (exact dot products, real and imaginary bound apart, exact residual with the first kz monomials of Y) and of the kill test posF, for any number N of unknowns.
Used to CHOOSE the form of every box (cheapest that passes); Lean checks everything exactly.
full(body, outs, N): program of the kit for a chart program;  choose(P, O, KP, KO, N, C, ..) -> per box dict(nrm, km, ty, kz, rin, val, km2, cs, kill) or None in a field that does not pass."""
import numpy as np, re, ast, sys
from fz_float_v1 import S64, tab, M, cut, mul, add, km, cst, run, runS, dec, prog2
sys.set_int_max_str_digits(0)
TY = (4, 10, 20)
LIM = 2.0 ** 28 * (1 - 1e-3)   # FZLT.Dt.certX (BoxV3): norm of every factor (inverse Y, slope S, residual F) at most 2^28
LIY, LIS = 2.0 ** 20 * (1 - 1e-3), 2.0 ** 36 * (1 - 1e-3)   # FZLT.Dt.certE (BoxV4, two zeros only): Y at most 2^20, S and F at most 2^36; out['wide'] says that this form is needed
def full(body, outs, N):
    inp = lambda q: 2 * N + 3 + q if q < N else q - N; r = lambda q: inp(q) if q < N + 3 else 3 * N + 3 + q - N - 3; P = [('var', i) for i in range(2 * N + 3)] + [('add', 3 + j, N + 3 + j) for j in range(N)]
    for q in body:
        k = q[0]
        if k == 'var': P.append(('var', q[1])); raise ValueError('var in a body')
        elif k in ('cst', 'cstD'): P.append(q)
        elif k in ('add', 'sub', 'mul'): P.append((k, r(q[1]), r(q[2])))
        elif k == 'neg': P.append((k, r(q[1])))
        elif k in ('kmul', 'pow'): P.append((k, r(q[1])) + tuple(q[2:]))
        else: raise ValueError(q)
    return P, [r(o) for o in outs]
def body_of(txt, nb='nzB', no='nzO'):   # program and outputs of the kill from the text of a chart module
    pt = re.search(r'def %s : List Ins := \[(.*?)\]\n' % nb, txt, re.S).group(1); return [(a,) + tuple(int(v.strip('()')) for v in b.split()) for a, b in re.findall(r'\.(\w+)((?: \(?-?\d+\)?)+)', pt)], [int(v) for v in re.search(r'def %s : List (?:Nat|ℕ) := \[(.*?)\]' % no, txt).group(1).split(',')]
ROOM = {0: .999, 1: .97, 4: .999, 10: .999, 20: .999}   # v5: part of the limit a form may use;
def cost(N, nrm, D, ty, kz):   # processor-seconds of the certificate, one box (one machine, load 1.2)
    if N <= 10: return {3: 2., 4: 2.3, 5: 2.7, 6: 3.2}[D] + {4: .05, 10: .1, 20: .35}[ty] + (0. if nrm else {1: .25, 4: .55, 10: .75, 20: 1.1}[kz])
    return {3: 4., 4: 5.3, 5: 8.4, 6: 11.5}[D] + {4: .2, 10: .45, 20: .9}[ty] * (D / 4.) ** .5 + (0. if nrm else {1: .5, 4: 1.2, 10: 3.2, 20: 6.}[kz])
NOY = {(3, 4), (6, 4)}   # no theorem y31, y61
def forms(N): return sorted([(cost(N, 1, D, ty, 0), 1, D, ty, 0) for D in (3, 4, 5, 6) for ty in TY if (D, ty) not in NOY] + [(cost(N, 0, D, ty, kz), 0, D, ty, kz) for D in (3, 4, 5, 6) for ty in TY if (D, ty) not in NOY for kz in (1, 4, 10, 20) if kz <= ty])
YN = lambda f: 'FZLT.y%d%d' % (f['km'], {4: 1, 10: 2, 20: 3}[f['ty']])   # name of the theorem KitY
def rooms(C, joins, N):   # room of the joins: rin_i < rad_j - |v_i - v_j| at the common point, (B, 2 N) array
    t8 = tab(8); E8 = np.array(t8.m); B = len(C); R = np.full((B, 2 * N), np.inf); cen = {}
    def ce(q):
        if q not in cen: cen[q] = np.array([dec(C[q]['cen_st'][l][0][0], t8.n) + 1j * dec(C[q]['cen_st'][l][0][1], t8.n) for l in range(N)])
        return cen[q]
    for i, j, p in joins:
        v = []
        for q in (i, j): x = np.array([(int(p[k]) - int(C[q]['ci'][k])) / int(C[q]['hi'][k]) for k in range(3)]); v.append(ce(q) @ np.prod(x[None, :] ** E8, axis=1))
        d = v[0] - v[1]; R[i] = np.minimum(R[i], np.array([float(int(x)) for x in C[j]['radN']]) * S64 - np.concatenate([np.abs(d.real), np.abs(d.imag)]))
    return R
def choose(P, O, KP, KO, N, C, limit=None, psi=None, mar=1e-6, kkits=(2, 3, 4, 5, 6, 7, 8, 10), lay=None, bs=None):
    """C: list of dict(ci, hi, cen_st, Y_st, radN, rinN); limit: 'rin' = inner radii stay as given, or (B, 2 N) array of upper limits for new inner radii (room of the joins); psi: list per box of the extra polynomials (floats in the order of monos)"""
    bs = bs or (48 if N <= 10 else 12)
    if len(C) > bs: return sum((choose(P, O, KP, KO, N, C[i:i + bs], limit if isinstance(limit, str) or limit is None else limit[i:i + bs], None if psi is None else psi[i:i + bs], mar, kkits, lay, bs) for i in range(0, len(C), bs)), [])
    B = len(C); t8 = tab(8); T = tab(10); z = np.zeros(B); f_ = lambda k: np.array([[float(int(v)) for v in c[k]] for c in C]) * S64; rad = f_('radN'); rin0 = f_('rinN'); cen = np.zeros((B, N, T.n), complex); Y = np.zeros((B, N, N, 20), complex); cc, hh = f_('ci'), f_('hi')
    for b, c in enumerate(C):
        for l in range(N): cen[b, l, :t8.n] = dec(c['cen_st'][l][0][0], t8.n) + 1j * dec(c['cen_st'][l][0][1], t8.n)
        for a in range(N):
            for j in range(N): Y[b, a, j] = dec(c['Y_st'][a][j][0][0], 20) + 1j * dec(c['Y_st'][a][j][0][1], 20)
    par = []
    for k in range(3): q = np.zeros((B, T.n), complex); q[:, 0] = cc[:, k]; q[:, 1 + k] = hh[:, k]; par.append(M(q, z, z, z))
    zero = M(np.zeros((B, T.n), complex), z, z, z); C10 = [M(cen[:, l], z, z, z) for l in range(N)]; g = run(T, par + [zero] * N + C10, P, B); F = [g[o] for o in O]
    Yr, Yi = np.abs(Y.real), np.abs(Y.imag); nY = {k: Yr[..., :k].sum(-1) + Yi[..., :k].sum(-1) for k in (0, 1, 4, 10, 20)}; Fc = np.stack([f.c for f in F], 1); mF = np.stack([f.mag() for f in F], 1); eF = np.stack([f.er + f.ei + f.E for f in F], 1); G3 = tab(3).G   # degree of the 20 monomials
    dg = lambda W, k: W[..., :k] @ G3[:, :k].T
    # residual parts
    Fr, Fi = np.stack([f.nd(T)[0] for f in F], 1), np.stack([f.nd(T)[1] for f in F], 1); up = T.up[:4]; AE = {}; c = np.zeros((B, N, T.n), complex)
    for i in range(20):
        k = T.ks[i]; c[..., k] += np.einsum('baj,bjm->bam', Y[..., i], Fc[..., :len(k)])
        if i + 1 in (1, 4, 10, 20):
            yr, yi = dg(Yr, i + 1), dg(Yi, i + 1); h = lambda p, q: np.einsum('baji,ik,bjk->ba', p, up, q); e = np.einsum('baj,bj->ba', nY[i + 1], eF); AE[i + 1] = (np.abs(c.real).sum(-1) + h(yr, Fr) + h(yi, Fi) + e, np.abs(c.imag).sum(-1) + h(yr, Fi) + h(yi, Fr) + e)
    ns = 1e-14 * nY[20].sum(-1); ns = np.concatenate([ns, ns], 1); BM = {}; SL = {}; nF = mF.max(1); rR, rI = rad[:, :N], rad[:, N:]; r2 = rR + rI
    def contr(D):   # (B, 2 N) sums of the contraction part for the three lengths of Y
        if D in BM: return BM[D]
        t = tab(D); env = [cut(T, x, t) for x in par] + [cut(T, zero, t)] * N + [M(x.c, x.er, x.ei, x.E + r2[:, l]) for l, x in enumerate(cut(T, x, t) for x in C10)]; _, s = runS(t, env, P, B, N); Sm = [s[o] for o in O]
        Sc = np.stack([np.zeros((B, N, t.n), complex) if x is None else np.broadcast_to(x.c, (B, N, t.n)) for x in Sm], 1); eS = np.stack([np.zeros((B, N)) if x is None else np.broadcast_to(x.er + x.ei + x.E, (B, N)) for x in Sm], 1)
        Sr, Si = np.abs(Sc.real) @ t.G.T, np.abs(Sc.imag) @ t.G.T; up = t.up[:4]; c = np.zeros((B, N, N, t.n), complex); c[:, range(N), range(N), 0] = 1; R = {}
        for i in range(20):
            if sum(t.m[i]) > D: continue
            k = t.ks[i]; c[..., k] -= np.einsum('baj,bjcm->bacm', Y[..., i], Sc[..., :len(k)])
            if i + 1 in TY:
                yr, yi = dg(Yr, i + 1), dg(Yi, i + 1); h = lambda p, q: np.einsum('baji,ik,bjck->bac', p, up, q, optimize=True); e = np.einsum('baj,bjc->bac', nY[i + 1], eS); br = np.abs(c.real).sum(-1) + h(yr, Sr) + h(yi, Si) + e; bi = np.abs(c.imag).sum(-1) + h(yr, Si) + h(yi, Sr) + e
                R[i + 1] = np.concatenate([np.einsum('bac,bc->ba', br, rR) + np.einsum('bac,bc->ba', bi, rI), np.einsum('bac,bc->ba', bi, rR) + np.einsum('bac,bc->ba', br, rI)], 1)
        nS = (np.abs(Sc.real).sum(-1) + np.abs(Sc.imag).sum(-1)).max((1, 2)); BM[D] = R; SL[D] = nS; return R
    lim = np.minimum(rin0, rad * (1 - mar)) if isinstance(limit, str) else rad * (1 - mar) if limit is None else np.minimum(rad * (1 - mar), limit * (1 - 1e-3)); out = [None] * B
    for w, nrm, D, ty, kz in forms(N):
        if all(o is not None for o in out): break
        R = contr(D)[ty]
        if nrm: a = np.einsum('baj,bj->ba', nY[ty], mF); A = np.concatenate([a, a], 1)
        else: rest = np.einsum('baj,bj->ba', nY[ty] - nY[kz], mF); A = np.concatenate([AE[kz][0] + rest, AE[kz][1] + rest], 1)
        v = (A + R) * (1 + mar) + 40 * S64 + ns; fit = (nY[ty].max((1, 2)) < LIM) & (SL[D] < LIM) & (np.ones(B, bool) if nrm else (nY[kz].max((1, 2)) < LIM) & (nF < LIM))
        wide = (nY[ty].max((1, 2)) < LIY) & (SL[D] < LIS) & (np.ones(B, bool) if nrm else (nY[kz].max((1, 2)) < LIY) & (nF < LIS)) & (N == 20)
        for b in range(B):
            if out[b] is None and (fit[b] or wide[b]) and (v[b] < lim[b] * ROOM[kz]).all(): out[b] = dict(wide=not fit[b], nrm=nrm, km=D, ty=ty, kz=kz, rin=[int(np.ceil(x / S64)) + 1 for x in v[b]], val=float((v[b] / rad[b]).max()), cost=w)
            if lay is not None: lay.append((b, nrm, D, ty, kz, float((v[b] / lim[b]).max())))
    for b in range(B):
        if out[b] is None: out[b] = dict(nrm=None, val=9.)
    if KP is None: return out
    ne = len(psi[0]); xs = []
    for i in range(ne): ps = np.zeros((B, T.n), complex); w = np.array([psi[b][i] for b in range(B)]); ps[:, :w.shape[1]] = w; xs.append(M(ps, z, z, z))
    left = list(range(B))
    for D in kkits:
        t = tab(D); sl = lambda x: M(x.c[left], x.er[left], x.ei[left], x.E[left]); w = lambda x, l: M(x.c, x.er, x.ei, x.E + r2[left][:, l]); env = [sl(cut(T, x, t)) for x in par] + [sl(cut(T, zero, t))] * (N + ne) + [w(sl(cut(T, x, t)), l) for l, x in enumerate(C10)] + [sl(cut(T, x, t)) for x in xs]; g = run(t, env, KP, len(left)); keep = []
        X = [g[o] for o in KO]; R = np.array([(x.mag() - np.abs(x.c[:, 0].real) - np.abs(x.c[:, 0].imag)) / x.c[:, 0].real for x in X]).T; pos = np.array([x.c[:, 0].real > 0 for x in X]).all(0)
        for q, b in enumerate(left):
            m = float(R[q].max()) if pos[q] else 9.
            if m < .97 or D == kkits[-1]: out[b].update(km2=D, kill=m if m > 0 else 9., cs=[(int(round(float(x.c[q, 0].real) * 2.0 ** 64)), int(round(float(x.c[q, 0].imag) * 2.0 ** 64))) for x in X])
            else: keep.append(b)
        left = keep
        if not left: break
    return out
