import sys, math, itertools
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v6 as V6
from hkill_emit_v6 import *
from hkill_emit_v5 import packp, scale_of, S2
V5 = V6.V5; _t5 = V3.tests; _expo = S2.Kill.expo; PERM = np.array(list(itertools.permutations(range(6))))


def limit(o, k):

    return int(4 / max(abs(float(np.log(o.xs[CEN, k]))), .02))


def rowpow(o, k, q, es):

    m = -min(e[k] for e in es); q = int(round(q)); return q if abs(q - m) <= limit(o, k) else m


def expo7(o, w):
    e = _expo(o, w); return tuple(v if o.lz[k] else max(-limit(o, k), min(limit(o, k), v)) for k, v in enumerate(e))


def lowslope(o, L, k):

    lx = np.log(o.xs[:-1, k]).reshape(6, 6, 6); g = np.moveaxis(L[:-1].reshape((6, 6, 6) + L.shape[1:]), k, 0); h = np.moveaxis(lx, k, 0); a, b = (5, 4) if h[5].mean() < h[0].mean() else (0, 1); d = (h[b] - h[a]).reshape((6, 6) + (1,) * (L.ndim - 1)); return np.median(((g[b] - g[a]) / d).reshape((36,) + L.shape[1:]), axis=0)


def colweights(o, A, r, mode, PVm=None):

    Aa = np.abs(A); n = len(Aa); LA = np.log(Aa + 1e-300); m1 = o.v[M1].real; lx = np.log(o.xs)
    def piv(PV_):
        N = np.zeros((n, 8, 8))
        for l, u in enumerate(PV_): N[:, u] = Aa[:, l] / Aa[:, l, u][:, None]; N[:, u, u] = 0
        N[:, 1, 0] = N[:, 6, 7] = r / m1; return N
    if mode == 2: N = piv(PVm)
    else:
        B = A / Aa.max(axis=2)[:, :, None]; c = np.abs(B).max(axis=1); c[c == 0] = 1; X = np.abs(np.linalg.solve((B / c[:, None, :])[:, :, PIV], B / c[:, None, :])) * c[:, None, :] / c[:, PIV][:, :, None]; N = np.zeros((n, 8, 8)); N[:, PIV] = X
        for u in PIV: N[:, u, PIV] = 0
        N[:, 1, 0] = N[:, 6, 7] = r / m1
    def pos(N, e): 
        w = np.ones(N.shape[:-1]); c = (.95 / np.maximum(e, 1e-12))[..., None]
        for _ in range(300): w = 1 + c * np.einsum('...ij,...j->...i', N, w)
        return w
    L = np.log(pos(N, np.abs(np.linalg.eigvals(N)).max(axis=1))); L = L - L[:, 7:]; q = np.linalg.lstsq(np.c_[np.ones(n), lx], L, rcond=None)[0][1:]; f = np.round(q).astype(int)
    for k in range(3):
        if not o.lz[k]: continue
        sl = lowslope(o, LA, k); lo = LA[:-1].reshape(6, 6, 6, 6, 8); g = np.moveaxis(lo, k, 0); h = np.moveaxis(lx[:-1, k].reshape(6, 6, 6), k, 0); a = 5 if h[5].mean() < h[0].mean() else 0
        G = np.where(Aa[CEN] > 0, g[a].reshape(36, 6, 8).mean(axis=0), -1e9)[:, PIV]; pv = [PIV[j] for j in PERM[int(np.argmax(G[np.arange(6)[None], PERM].sum(axis=1)))]]; eN = np.full((8, 8), 1e6)
        for l, u in enumerate(pv):
            for j in range(8):
                if j != u and Aa[CEN, l, j] > 0: eN[u, j] = math.floor(sl[l, j] - sl[l, u] + .25)
        eN[1, 0] = eN[6, 7] = round(float(lowslope(o, -np.log(m1)[:, None], k)[0])); c = np.round(lowslope(o, L, k)).astype(float)
        for _ in range(60):
            d = np.minimum(c, (eN + c[None, :]).min(axis=1))
            if (d == c).all(): break
            c = d
        f[k] = np.round(c - c[7]).astype(int)
    for k in range(3):
        if not o.lz[k]: f[k] = np.clip(f[k], -limit(o, k), limit(o, k))
    f = [tuple(int(f[k, j]) for k in range(3)) for j in range(8)]; mon = np.array([monom(o.xs, f[j]) for j in range(8)]).T; H = (N * mon[:, None, :] / mon[:, :, None]).max(axis=0)
    if not np.isfinite(H).all(): H = N[CEN] * mon[CEN][None, :] / mon[CEN][:, None]
    e = float(np.abs(np.linalg.eigvals(H)).max()); wc = pos(H, np.array(e)); wc = wc / wc.max(); lo = float(wc.min()); colweights.number = e; return f, wc * 2.0 ** max(0, int(math.ceil(48 - 64 - math.log2(lo)))) if lo > 0 and np.isfinite(lo) else wc


def pivots(A):

    G = np.log(np.abs(A[:, :, PIV]) + 1e-300).mean(axis=0); q = G[np.arange(6)[None], PERM].sum(axis=1); return [PIV[j] for j in PERM[int(np.argmax(q))]]


def pivinv(Bc, PVm):
    D = np.zeros((6, 6), complex)
    for l, u in enumerate(PVm): D[PIV.index(u), l] = 1 / Bc[l, u]
    return D


def hmod7(o, s, mode=0):
    r = [o.rb(s, 'R', i) for i in range(3)]
    if None in r: return dict(kill=False, why='ratio')
    t0, t2, t3 = [x[0] for x in r]; S = o.dm(o.bt, 1 << 64, [M3], [M2])
    if S is None: return dict(kill=False, why='forcing')
    S = (S >> 64) + 1; q1 = o.dm(o.bt, 1 << 64, [M1], [M3]); q0 = o.dm(o.bt, 1 << 64, [], [M3])
    if q1 is None or q0 is None: return dict(kill=False, why='forcing')
    q1, q0 = q1 / 2.0 ** 128, q0 / 2.0 ** 128; s_ = S / 2.0 ** 64; f0, f2, f3 = [(x / 2.0 ** 32) ** 3 for x in (t0, t2, t3)]
    g = ((q1 + f0 * q0 + f3) * s_ + f2) / (s_ + 1 + (q1 + q0) * s_)
    if g > f0: g = ((q1 + f3) * s_ + f2) / (s_ + 1 + q1 * s_)
    GN = max(t2 ** 3, int(g * (1 + 2.0 ** -30) * 2.0 ** 96) + 1); A_ = None
    for _ in range(4):
        if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
        a = [o.dm(o.bt, (1 << 96) - GN, [M1], [M3]), o.dm(o.bt, max(t0 ** 3 - GN, 0), [], [M3])]
        if None in a: return dict(kill=False, why='forcing')
        A_ = (sum(a) >> 64) + 1
        if (A_ + t3 ** 3) * S + (t2 ** 3 << 64) <= GN * (S + T64): break
        GN = GN + (GN >> 12) + 1
    else: return dict(kill=False, why='G bound')
    if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
    rN = -(-((t0 ** 3 + GN) << 64) // ((1 << 96) - GN)); rr = rN / 2.0 ** 64; res = dict(kill=False, r=rr, G=GN / 2.0 ** 96); A = o.matA(s); Aa = np.abs(A); m1 = o.v[M1].real; N = np.zeros((8, 8))
    PVm = pivots(A) if mode == 2 else PV[s]
    for l, u in enumerate(PVm): N[u] = Aa[CEN, l] / Aa[CEN, l, u]; N[u, u] = 0
    N[1, 0] = N[6, 7] = rr / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = colweights(o, A, rr, mode, PVm); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]
    ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]
    if mode == 2: ac = np.stack([1 / As[:, l, u] for l, u in enumerate(PVm)], axis=1)

    exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]
    for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
    gs = []
    for l in range(6):
        es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else rowpow(o, k, fx[1 + k], es) for k in range(3)), o.xs)
        if p is None: return dict(res, why='row factor')
        gs.append(p)
    for j in range(8): gs.append((max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0))
    q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [complex(p[0], p[1]) / 2.0 ** 64 * o.mono(p[2]) * complex(upoly(p[3])[0], upoly(p[4])[0] if p[4] else 0) for p in gs], PRG[s])
    if q is None: return dict(res, why='side steps')
    env, val, st, mx = q; Bc = np.zeros((6, 8), complex)
    for l, j, k in T: Bc[l, j] = val[k]
    try: Di = pivinv(Bc, PVm) if mode == 2 else np.linalg.inv(Bc[:, PIV])
    except np.linalg.LinAlgError: return dict(res, why='singular')
    SC = scale_of(Di)
    Dm = [[(int(round(z.real * 2 ** SC)), int(round(z.imag * 2 ** SC))) for z in row] for row in Di]; ops = []
    for i in range(6):
        for j in range(8): ops.append(([((1 << SC, 0), [])] if PIV[i] == j else []) + [((-Dm[i][l][0], -Dm[i][l][1]), [k]) for l, jj, k in T if jj == j])
    Fs, mxE = o.shifts([e[2] for e in env], ops); tb = o.tabs(mxE); KE = (1 << 64 + SC, 0); En = [o.op(env, t, KE, F, tb) for t, F in zip(ops, Fs)]
    if None in En: return dict(res, why='E steps')
    bF = [o.bnd(e, False) for e in En] + [o.bnd(env[i]) for i in PICK]
    if any(b[3] == 0 for b in bF[48:]): return dict(res, why='column bounds')
    N = np.zeros((8, 8))
    for i in range(6):
        for j in range(8):
            v = o.dm(bF, 1, [8 * i + j], [], 1 << 64)
            if v is None: return dict(res, why='powers')
            N[PIV[i], j] = v / 2.0 ** (128 + SC)
    m = [o.dm(bF, rN, [49], [48, 50], 1 << 64), o.dm(bF, rN, [56], [48, 55], 1 << 64)]
    if None in m: return dict(res, why='powers')
    N[1, 0], N[6, 7] = m[0] / 2.0 ** 192, m[1] / 2.0 ** 192; rho = float(max(abs(np.linalg.eigvals(N)))); res['num'] = rho
    if rho >= .995: return dict(res, why='number %.2f' % rho)
    w = np.linalg.solve(np.eye(8) - N * min(1.0005, .5 + .5 / rho), np.ones(8))
    if not (w > 0).all(): return dict(res, why='weights')
    ws = [int(x / w.max() * 2.0 ** 60) + 1 for x in w]

    for i in range(6):
        if sum(o.dm(bF, 1, [8 * i + j], [], ws[j]) for j in range(8)) >= ws[PIV[i]] << 64 + SC: return dict(res, why='exact row')
    if o.dm(bF, rN, [49], [48, 50], ws[0]) >= ws[1] << 128 or o.dm(bF, rN, [56], [48, 55], ws[7]) >= ws[6] << 128: return dict(res, why='exact modulus row')
    return dict(res, kill=True, why='', dat=dict(kind='hm', r=r, A=A_, S=S, GN=GN, rN=rN, gs=gs, mx=mx, st=st, dm=Dm, mxE=mxE, stE=[(KE, F) for F in Fs], bF=bF, ws=ws))


def sidegs7(o, s, f, wc, mode):

    A = o.matA(s); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]; ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]
    exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]; gs = []
    for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
    for l in range(6):
        es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else rowpow(o, k, fx[1 + k], es) for k in range(3)), o.xs)
        if p is None: return None
        gs.append(p)
    return gs + [(max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0) for j in range(8)], mu


def fpiv(o, s):

    r0, r2, r3 = [np.sqrt(np.abs(x)) for x in o.frat(s)[:3]]; m1, m2, m3 = [o.v[i].real for i in (M1, M2, M3)]; G = (m1 + r0 ** 3 + m2 * r2 ** 3 + m3 * r3 ** 3) / (1 + m1 + m2 + m3)
    if not np.isfinite(G).all() or G.max() >= .97: return 9.
    r = ((r0 ** 3 + G) / (1 - G)).max(); A = o.matA(s); Aa = np.abs(A); PVm = pivots(A); N0 = np.zeros((8, 8))
    for l, u in enumerate(PVm): N0[u] = Aa[CEN, l] / Aa[CEN, l, u]; N0[u, u] = 0
    N0[1, 0] = N0[6, 7] = r / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = colweights(o, A, r, 2, PVm); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); N = np.zeros((8, 8))
    for l, u in enumerate(PVm): N[u] = (Aa[:, l] * mu.T / (Aa[:, l, u] * mu[u])[:, None]).max(axis=0); N[u, u] = 0
    N[1, 0] = (r * mu[0] / mu[1] / m1).max(); N[6, 7] = (r * mu[7] / mu[6] / m1).max(); return float(np.abs(np.linalg.eigvals(N)).max()) if np.isfinite(N).all() else 9.


def tests7(k, s, kind):

    u, d, n = _t5(k, s, kind)
    if u or kind != 'mod': return u, d, n
    p = fpiv(k, s)
    if p < .97 and V3.exact(k) and None not in [k.rb(s, 'R', i) for i in range(3)]:
        try: q = k.hmod(s, 2)
        except (OverflowError, FloatingPointError, ZeroDivisionError): raise ValueError('number too large')
        if q['kill']: return 'piv', q['dat'], p
    return None, None, min(n, p)


S2.Kill.expo = expo7; S2.Kill.sidegs = sidegs7; S2.Kill.shape6 = lambda o, s: colweights(o, o.matA(s), 1., 0); H1.Kill.hmod = hmod7; V3.tests = tests7; solve = V6.solve; lean_dat = V6.lean_dat; work = V3.work

if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
