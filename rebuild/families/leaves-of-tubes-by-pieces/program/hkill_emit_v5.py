import sys, math
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v4 as V4
from hkill_emit_v4 import *
S2 = V3.S2; COLB = 48; SCB = 32; _flat = H1.Kill.flat; _p0 = V3._p0; _tests = V3.tests; _sdT = H1.sdT; _sdT6 = S2.sdT6


def scale_of(Di):

    a = np.abs(Di).max(axis=0)
    if not np.isfinite(a).all() or (a <= 0).any(): return 24
    return int(max(24, SCB + math.ceil(-math.log2(a.min()))))


def flat5(o, A, N, extra):
    f, wc = _flat(o, A, N, extra); lo = float(wc.min())
    return f, wc * 2.0 ** max(0, int(math.ceil(COLB - 64 - math.log2(lo)))) if lo > 0 and np.isfinite(lo) else wc


def packp(g, EE, xs):
    if not V3.SCALE[0]: return _p0(g, EE, xs)
    cf = PIN @ (g / monom(xs, EE))[:-1]
    if not np.isfinite(cf).all(): return None
    c0 = abs(complex(cf[0])); return None if c0 == 0 or c0 < 1e-250 or c0 > 1e250 else _p0(g * 2.0 ** int(round(-math.log2(c0))), EE, xs)


def hmod5(o, s, mode=0):
    r = [o.rb(s, 'R', i) for i in range(3)]
    if None in r: return dict(kill=False, why='ratio')
    t0, t2, t3 = [x[0] for x in r]; a = [o.dm(o.bt, 1 << 96, [M1], [M3]), o.dm(o.bt, t0 ** 3, [], [M3])]; S = o.dm(o.bt, 1 << 64, [M3], [M2])
    if None in a or S is None: return dict(kill=False, why='forcing')
    A_ = (sum(a) >> 64) + 1; S = (S >> 64) + 1; GN = max(t2 ** 3, -(-((A_ + t3 ** 3) * S + (t2 ** 3 << 64)) // (S + T64)))
    if GN >= .97 * 2 ** 96: return dict(kill=False, why='G %.2f' % (GN / 2.0 ** 96))
    rN = -(-((t0 ** 3 + GN) << 64) // ((1 << 96) - GN)); rr = rN / 2.0 ** 64; res = dict(kill=False, r=rr, G=GN / 2.0 ** 96); A = o.matA(s); Aa = np.abs(A); m1 = o.v[M1].real; N = np.zeros((8, 8))
    for l, u in enumerate(PV[s]): N[u] = Aa[CEN, l] / Aa[CEN, l, u]; N[u, u] = 0
    N[1, 0] = N[6, 7] = rr / m1[CEN]; e1 = o.bt[M1][4]; sl = tuple(-x for x in e1); f, wc = o.flat(Aa, N, [(1, 0, sl), (6, 7, sl)]); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]
    ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]

    exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]
    for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
    gs = []
    for l in range(6):
        es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else int(round(fx[1 + k])) for k in range(3)), o.xs)
        if p is None: return dict(res, why='row factor')
        gs.append(p)
    for j in range(8): gs.append((max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0))
    q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [complex(p[0], p[1]) / 2.0 ** 64 * o.mono(p[2]) * complex(upoly(p[3])[0], upoly(p[4])[0] if p[4] else 0) for p in gs], PRG[s])
    if q is None: return dict(res, why='side steps')
    env, val, st, mx = q; Bc = np.zeros((6, 8), complex)
    for l, j, k in T: Bc[l, j] = val[k]
    try: Di = np.linalg.inv(Bc[:, PIV])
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


def tri5(o, s, mode=1):
    f, wc = o.shape6(s); q = o.sidegs(s, f, wc, mode)
    if q is None: return dict(kill=False, why='row factor')
    gs, mu = q; q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [o.gval(p) for p in gs], PRG[s])
    if q is None: return dict(kill=False, why='side steps')
    env, val, st, mx = q; TT = SIDES[s][2]; A = o.matA(s); xs = o.xs; assert len(env) == 99
    sol = -np.linalg.solve(A[:, :, BL], np.stack([A[:, :, 0] * mu[0][:, None], A[:, :, 1] * mu[1][:, None]], axis=2)) / mu[BL].T[:, :, None]; gr = []
    for j in range(6):
        for k in range(2):
            p = packp(sol[:, j, k], o.expo(sol[:, j, k]), xs)
            if p is None: return dict(kill=False, why='response %d %d' % (j, k))
            gr.append(p)
    eg = [o.ent(*p, 0) for p in gr]; vg = [o.gval(p) for p in gr]; Bc = np.zeros((6, 6), complex)
    for l, jj, i in TT:
        if jj >= 2: Bc[l, jj - 2] = val[i]
    try: Di = np.linalg.inv(Bc)
    except np.linalg.LinAlgError: return dict(kill=False, why='singular')
    SC = scale_of(Di)
    Dm = [[(int(round(z.real * 2 ** SC)), int(round(z.imag * 2 ** SC))) for z in row] for row in Di]; dn = [[isq(a * a + b * b) + 1 for a, b in row] for row in Dm]

    ops = [([((1 << SC, 0), [])] if i == j else []) + [((-Dm[i][l][0], -Dm[i][l][1]), [k]) for l, jj, k in TT if jj == j + 2] for i in range(6) for j in range(6)]; Fs, mxE = o.shifts([e[2] for e in env], ops); tb = o.tabs(mxE); KE = (1 << 64 + SC, 0); En = [o.op(env, t, KE, F, tb) for t, F in zip(ops, Fs)]
    if None in En: return dict(kill=False, why='E steps')
    def rtg(k, l):
        t = []
        for r, j, i in TT:
            if r == l:
                if j == k: t.append(((1, 0), [i]))
                elif j >= 2: t.append(((1, 0), [i, 99 + 2 * (j - 2) + k]))
        return t
    q = o.beside(env + eg, val + vg, [rtg(k % 2, k // 2) for k in range(12)])
    if q is None: return dict(kill=False, why='residual steps')
    Rn, stR, mxR = q; bE = [o.bnd(e, False) for e in En + Rn]; U = np.zeros((6, 6)); TN = np.zeros((6, 2))
    for i in range(6):
        for j in range(6):
            v = o.dm(bE, 1, [6 * i + j], [], c144)
            if v is None: return dict(kill=False, why='powers')
            U[i, j] = v / 2.0 ** (64 + 144 + SC)
        for k in range(2):
            v = [o.dm(bE, dn[i][l], [36 + 2 * l + k], [], c144) for l in range(6)]
            if None in v: return dict(kill=False, why='powers')
            TN[i, k] = sum(v) / 2.0 ** (64 + 144 + SC)
    rho = float(max(abs(np.linalg.eigvals(U)))); res = dict(kill=False, rho=rho)
    if rho >= .97: return dict(res, why='rows %.2f' % rho)
    W = np.linalg.solve(np.eye(6) - U * 1.00001, TN * 1.00001 + 1e-30)
    if not (W > 0).all(): return dict(res, why='weights')
    wi = [[int(W[i, k] * 2.0 ** 144) + 1 for i in range(6)] for k in range(2)]
    for k in range(2):
        for i in range(6):
            if sum(o.dm(bE, 1, [6 * i + j], [], wi[k][j]) for j in range(6)) + sum(o.dm(bE, dn[i][l], [36 + 2 * l + k], [], c144) for l in range(6)) >= wi[k][i] << 64 + SC: return dict(res, why='exact row')
    ga = np.abs(sol[CEN]); res['err'] = float((W[4:] / np.maximum(ga[4:], 1e-30)).max())

    R, Rv = o.ratios(s)
    if None in R: return dict(res, why='ratios %s' % [r is None for r in R])
    eq = [o.ent(*r['g'], r['rd']) for r in R]; vq = [o.gval(r['g']) for r in R]
    if not all(map(flg, eq)): return dict(res, why='ratio entries')
    n32, n3 = o.modulus(eq, vq, 3, Rv[3]), o.modulus(eq, vq, 2, Rv[2])
    if n32 is None or n3 is None: return dict(res, why='modulus')
    e21 = [env[i] for i in PKT] + eg[8:12] + eq[:3] + [n32['e'], n3['e']]; v21 = [val[i] for i in PKT] + vg[8:12] + vq[:3] + [n32['val'], n3['val']]; q = o.run2(e21, v21, PROGT)
    if q is None: return dict(res, why='form')
    e40, v40, stT, mxT = q; b40 = [o.bnd(e, i == 0 or 3 <= i < 12) for i, e in enumerate(e40)]
    if any(b40[i][3] == 0 for i in [0] + list(range(3, 12))): return dict(res, why='column bounds')
    u2, z2 = o.dm(b40, 1 << 288, [16], [0, 0]), o.dm(b40, 1 << 288, [18, 2, 2], [0, 0])
    if u2 is None or z2 is None: return dict(res, why='u, z')
    un, zn = isq(u2 >> 64) + 1, isq(z2 >> 64) + 1; res['u0'] = un / 2.0 ** 144
    fv = o.formfloat(s, sol, mu, Rv); th, res['sep'] = fv['th'], fv['sep']
    if res['sep'] <= 0: return dict(res, why='separation %.3f' % res['sep'])
    best = None; X = Ub(o.P); why = 'factor'
    for dth in (0., .17, -.17, .35, -.35, .6, -.6):
        t = th + dth; la, mb = math.cos(t) * 1024., fv['r2'] * math.sin(t) * 1024.; k = 0
        while abs(mb) < 512 and abs(mb) > 1e-30 and k < 60: mb *= 2; la *= 2; k += 1
        la, mb = int(round(la)) or 1, int(round(mb)) or 1; phi = la * fv['F1'] + mb * fv['F2']
        if phi.min() <= 0: continue
        P_ = PHI(la, mb); te = [tuple(sum(e40[j][2][x] for j in l[1:]) for x in range(3)) for c, l in P_]; ea = tuple(-min(e[x] for e in te) for x in range(3)); p = packp(1 / phi + 0j, ea, xs)
        if p is None: continue
        eA = o.ent(*p, 0)
        if not flg(eA): continue
        en = tuple(min(a, b) for a, b in zip(o.expo(1 / phi), ea)); q = o.run2(e40 + [eA], v40 + [o.gval(p)], [m_((1, [40])), P_], Fx={0: en})
        if q is None: why = 'factor steps'; continue
        e43, _, stP, mxP = q; bb = b40 + [o.bnd(e43[40], False), o.bnd(e43[41], False), o.bnd(e43[42])]
        try: r, z = X.rhs(lambda i: (bb[i][2], bb[i][4]), un, zn, wi[0][4], wi[1][4], wi[0][5], wi[1][5], la, mb)
        except ValueError: why = 'sg'; continue
        g = o.P.sg(sub3(r[1], bb[42][4]))
        if g is None: why = 'sg'; continue
        need, have = r[0] * g / 2.0 ** 208, bb[42][3] / 2.0 ** 144; ok = r[0] * g < bb[42][3] << 64
        if best is None or need / max(have, 1e-9) < best[0] / max(best[1], 1e-9): best = (need, have, ok, dict(kind='tri', q=R, n32=n32, n3=n3, gs=gs, mx=mx, st=st, gr=gr, dm=Dm, dn=dn, mxE=mxE, stE=[(KE, F) for F in Fs], mxR=mxR, stR=stR, bE=bE, w=wi, un=un, zn=zn, mxT=mxT, stT=stT, la=la, mb=mb, ga=p, mxP=mxP, stP=stP, b=bb))
        if best[2] and need < .8 * have: break
    if best is None: return dict(res, why=why)
    res['need'], res['have'] = best[:2]
    return dict(res, kill=True, why='', dat=best[3]) if best[2] else dict(res, why='error %.2g against %.2g' % best[:2])


def tests5(k, s, kind):
    try: return _tests(k, s, kind)
    except (OverflowError, FloatingPointError, ZeroDivisionError): raise ValueError('number too large')


sc_of = lambda d: d['stE'][0][0][0].bit_length() - 65
def sdT5(d):
    if d['kind'] == 'hm': H1.SC = sc_of(d)
    return _sdT(d)
def sdT65(d):
    if d['kind'] == 'tri': S2.SC = sc_of(d)
    return _sdT6(d)


H1.Kill.flat = flat5; H1.packp = packp; S2.packp = packp; H1.Kill.hmod = hmod5; S2.Kill.tri = tri5; V3.tests = tests5; H1.sdT = sdT5; S2.sdT = sdT5; S2.sdT6 = sdT65; V3.sdT6 = sdT65
solve = V4.solve; lean_dat = V4.lean_dat; work = V3.work

if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
