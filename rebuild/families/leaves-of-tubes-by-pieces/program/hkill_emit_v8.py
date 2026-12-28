import sys, math
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v7 as V7
from hkill_emit_v7 import *
from hkill_emit_v5 import packp, scale_of, S2
_p0 = V3._p0; _shape7 = S2.Kill.shape6


def packup(g, EE, xs):
    cf = PIN @ (g / monom(xs, EE))[:-1]
    if not np.isfinite(cf).all(): return None
    c0 = abs(complex(cf[0])); return None if c0 == 0 or c0 < 1e-280 or c0 > 1e280 else _p0(g * 2.0 ** int(math.ceil(-math.log2(c0))), EE, xs) if c0 < 2.0 ** -24 else _p0(g, EE, xs)


def shape_v5(o, s):
    A = np.abs(o.matA(s)); N = np.zeros((8, 8))
    for l, u in enumerate(PV[s]): N[u] = A[CEN, l] / A[CEN, l, u]; N[u, u] = 0
    N[1, 0] = 1. / o.v[M1].real[CEN]; N[6, 7] = 1. / o.v[M1].real[CEN]; e = o.bt[M1][4]; sl = tuple(-x for x in e); return o.flat(A, N, [(1, 0, sl), (6, 7, sl)])


def tri8_(o, s, mode=1):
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
        P_ = PHI(la, mb); te = [tuple(sum(e40[j][2][x] for j in l[1:]) for x in range(3)) for c, l in P_]; ea = tuple(-min(e[x] for e in te) for x in range(3)); p = packup(1 / phi + 0j, ea, xs)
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


def tri8(o, s, mode=1):
    best = None
    for sh in (shape_v5, _shape7):
        S2.Kill.shape6 = sh
        try: q = tri8_(o, s, mode)
        finally: S2.Kill.shape6 = _shape7
        if q['kill']: return q
        r = q['need'] / max(q['have'], 1e-30) if q.get('need') is not None else 99. + (q.get('rho') or 9.)
        if best is None or r < best[0]: best = (r, q)
    return best[1]


S2.Kill.tri = tri8; solve = V7.solve; lean_dat = V7.lean_dat; work = V3.work

if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; L = open(A[2]).read().splitlines(); dp = int(A[5]) if len(A) > 5 else 0; s = [0, 0, 0, 0]
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for tg, nd, n, op, w, sec in p.imap_unordered(work, [(l, dp) for l in L]): print(tg, nd, 'pieces %d' % n, 'open %d' % op, '%.0f s' % sec, ' | '.join(x if isinstance(x, str) else 'X %s W %s' % x for x in w), sep='\t', file=f, flush=True); s[0] += 1; s[1] += n; s[2] += op == 0; s[3] += n == 1 and op == 0
    print(A[2].split('/')[-1], 'tubes %d, pieces %d, closed completely %d, of these whole %d' % tuple(s))
