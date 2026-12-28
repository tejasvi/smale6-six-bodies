"""Certificates where two solutions of a class lie so close together that no box separates them: thirteen (for the class ww2 twelve) records of single solutions and one record
for the pair, written in the mean value of the pair and the square of half its difference."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
import mpmath as mp
import class_certificate as c1
from class_certificate import gk


SC = c1.SC
mp.mp.dps = 60
cst, var, add, sub, mul = c1.cst, c1.var, c1.add, c1.sub, c1.mul
yv, mv = c1.yv, c1.mv
S3C, S3H = c1.S3C, c1.S3H
H49 = 1 << 49
assert S3C == 2093920942154385339393396 and S3H == 1


def linC(A, B, Yv):
    return [add(add(mul(mv(0), Yv(1)), mul(mv(1), Yv(2))), mul(mv(2), Yv(3))),
            add(add(Yv(0), mul(mv(1), Yv(2))), mul(mul(A, mv(2)), Yv(3))),
            add(add(Yv(0), mul(mv(0), Yv(1))), mul(mul(B, mv(2)), Yv(3))),
            add(add(Yv(0), mul(mul(A, mv(0)), Yv(1))), mul(mul(B, mv(1)), Yv(2)))]


def uv_fn(j0):
    def uv(j):
        if j == j0:
            return cst(SC, 0)
        return var(9 + (j if j < j0 else j - 1))
    return uv


def pairF(A, B, j0):
    uv = uv_fn(j0)
    Ls, Lu = linC(A, B, yv), linC(A, B, uv)
    E = [add(sub(mul(yv(i), yv(i)), Ls[i]), mul(var(8), mul(uv(i), uv(i)))) for i in range(4)]
    G = [sub(mul(cst(2 * SC, 0), mul(yv(i), uv(i))), Lu[i]) for i in range(4)]
    return E + G


def fbound(a, h):
    return abs(a[0]) + gk.arad(a, h)


def ubound(D, j):
    n = D['n']
    return fbound((D['cR'][j], list(D['V'][j][:D['k']]), D['rR'][j]), D['h']) + \
        fbound((D['cI'][j], list(D['V'][n + j][:D['k']]), D['rI'][j]), D['h'])


def isqrt_ceil(x):
    r = math.isqrt(x)
    return r if r * r == x else r + 1


def regular_record(F, y, Am, m, pc, h, a, b, cname, slopes):
    mh = [mp.mpf(1)] + m
    J = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
    env0 = [mp.mpc(mp.mpf(pc[t]) / SC, 0) for t in range(4)] + [y[j] for j in range(4)]
    hstep = mp.mpf(10) ** (-25)
    Fp = mp.matrix(4, 4)
    for t in range(4):
        e1 = list(env0); e2 = list(env0)
        e1[t] += hstep; e2[t] -= hstep
        for i in range(4):
            Fp[i, t] = (ce_eval(F[i], e1) - ce_eval(F[i], e2)) / (2 * hstep)
    dy = -(mp.inverse(J) * Fp)
    V = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
        [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
    Mi = mp.inverse(c1.realify(J))
    Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
    D = {'k': 4, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h),
         'cR': [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)], 'cI': [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)],
         'V': V, 'rR': [1] * 4, 'rI': [1] * 4, 'Y': Y}
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:4], r[4:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D)
    okz, wz = gk.zinvOK(D, Z)
    ay = [abs(complex(y[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = c1.nzA(D, jn)
    g = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
    e3 = [x ** 3 for x in ay]
    emin = min(e3) / max(e3)
    imin = min(range(4), key=lambda j: ay[j])
    imax = max(range(4), key=lambda j: ay[j])
    kill = None
    tries = [('g',), ('r', imin, imax)]
    for tk in tries:
        if tk[0] == 'r':
            if posA_safe(D, c1.regCE(tk[1], tk[2]))[0]:
                kill = ('r', tk[1], tk[2])
                break
        elif abs(g) > 0:
            cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            if posA_safe(D, mul(cst(cr, ci), c1.gCE))[0]:
                kill = ('g', cr, ci)
                break
    D.update({'Z': Z, 'jn': jn, 'kill': kill})
    ok = okk and okz and oknz and kill is not None
    return ok, D, {'emin': emin, 'kcheckA': okk, 'zinvOK': okz, 'nzA': oknz, 'kill': kill}


def cluster_record(A_ce, B_ce, yp, ym, Am, m, pc, h):
    s = [(yp[j] + ym[j]) / 2 for j in range(4)]
    d = [(yp[j] - ym[j]) / 2 for j in range(4)]
    j0 = max(range(4), key=lambda j: abs(complex(d[j])))
    rr0 = d[j0]
    uh = [d[j] / rr0 for j in range(4)]
    sigma = rr0 ** 2
    F = pairF(A_ce, B_ce, j0)
    others = [j for j in range(4) if j != j0]
    z = list(s) + [sigma] + [uh[j] for j in others]
    env0 = [mp.mpc(mp.mpf(pc[t]) / SC, 0) for t in range(4)] + [mp.mpc(0)] * 8
    hstep = mp.mpf(10) ** (-25)

    def G(zz, env=None):
        e = list(env0 if env is None else env)
        for j in range(8):
            e[4 + j] = zz[j]
        return [ce_eval(F[i], e) for i in range(8)]

    def jac(zz):
        J = mp.matrix(8, 8)
        for j in range(8):
            zp = list(zz); zm = list(zz)
            zp[j] += hstep; zm[j] -= hstep
            Gp, Gm = G(zp), G(zm)
            for i in range(8):
                J[i, j] = (Gp[i] - Gm[i]) / (2 * hstep)
        return J

    for it in range(60):
        J = jac(z)
        st = mp.lu_solve(J, -mp.matrix(G(z)))
        z = [z[j] + st[j] for j in range(8)]
        if mp.norm(st) < mp.mpf(10) ** (-45):
            break
    J = jac(z)
    Fp = mp.matrix(8, 4)
    for t in range(4):
        e1 = list(env0); e2 = list(env0)
        e1[t] += hstep; e2[t] -= hstep
        G1, G2 = G(z, e1), G(z, e2)
        for i in range(8):
            Fp[i, t] = (G1[i] - G2[i]) / (2 * hstep)
    dz = -(mp.inverse(J) * Fp)
    V = [[int(mp.nint(SC * mp.re(dz[j, t]))) for t in range(4)] for j in range(8)] + \
        [[int(mp.nint(SC * mp.im(dz[j, t]))) for t in range(4)] for j in range(8)]
    Mi = mp.inverse(c1.realify(J))
    Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(16)] for a_ in range(16)]
    D = {'k': 4, 'n': 8, 'F': F, 'pc': list(pc), 'h': list(h),
         'cR': [int(mp.nint(SC * mp.re(z[j]))) for j in range(8)], 'cI': [int(mp.nint(SC * mp.im(z[j]))) for j in range(8)],
         'V': V, 'rR': [1] * 8, 'rI': [1] * 8, 'Y': Y}
    slopes = [[gk.slope3(F[i], 4 + j, 12) for j in range(8)] for i in range(8)]
    okt, worst, r = gk.tune(D, slopes=slopes)
    D['rR'], D['rI'] = r[:8], r[8:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D)
    okz, wz = gk.zinvOK(D, Z)
    Smax = ubound(D, 4)
    Ub = [SC if j == j0 else ubound(D, 5 + (j if j < j0 else j - 1)) for j in range(4)]
    E = isqrt_ceil(-(-(Smax * max(u * u for u in Ub)) // SC)) + 1
    okb = all(Smax * Ub[j] ** 2 <= E * E * SC for j in range(4))
    Dc = {'k': 4, 'n': 4, 'F': c1.sysF(A_ce, B_ce), 'pc': list(pc), 'h': list(h),
          'cR': D['cR'][:4], 'cI': D['cI'][:4],
          'V': [D['V'][a] for a in range(4)] + [D['V'][a + 4] for a in range(4, 8)],
          'rR': [D['rR'][j] + E for j in range(4)], 'rI': [D['rI'][j] + E for j in range(4)]}
    ay = [abs(complex(z[j])) for j in range(4)]
    jn = max(range(4), key=lambda j: ay[j])
    oknz = c1.nzA(Dc, jn)
    imin = min(range(4), key=lambda j: ay[j])
    imax = max(range(4), key=lambda j: ay[j])
    kill = None
    if posA_safe(Dc, c1.regCE(imin, imax))[0]:
        kill = ('r', imin, imax)
    else:
        g = z[0] ** 3 + m[0] * z[1] ** 3 + m[1] * z[2] ** 3 + m[2] * z[3] ** 3
        if abs(g) > 0:
            cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            if posA_safe(Dc, mul(cst(cr, ci), c1.gCE))[0]:
                kill = ('g', cr, ci)
    info = {'j0': j0, 'sigma': [float(mp.re(z[4])), float(mp.im(z[4]))], 'kcheckA': okk, 'kworst': wk, 'zinvOK': okz,
            'E': E, 'E_float': E / SC, 'bound': okb, 'nzA': oknz, 'kill': kill, 'rmax': max(r)}
    D.update({'Z': Z, 'E': E, 'jn': jn, 'kill': kill, 'j0': j0})
    ok = okk and okz and okb and oknz and kill is not None
    return ok, D, Dc, info


def ce_eval(e, env, memo=None):
    if memo is None:
        memo = {}
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = mp.mpc(mp.mpf(e[1]) / SC, mp.mpf(e[2]) / SC)
    elif t == 'var':
        r = env[e[1]]
    elif t == 'add':
        r = ce_eval(e[1], env, memo) + ce_eval(e[2], env, memo)
    elif t == 'sub':
        r = ce_eval(e[1], env, memo) - ce_eval(e[2], env, memo)
    elif t == 'mul':
        r = ce_eval(e[1], env, memo) * ce_eval(e[2], env, memo)
    elif t == 'neg':
        r = -ce_eval(e[1], env, memo)
    elif t == 'conj':
        r = mp.conj(ce_eval(e[1], env, memo))
    memo[key] = (e, r)
    return r


def posA_safe(D, e):
    try:
        return gk.posA(D, e)
    except OverflowError:
        return False, -1.0


def _posA_safe(D, e):
    a = gk.aeval_box(D, e)[0]
    r = gk.arad(a, D['h'])
    d = a[0] - r
    try:
        mg = d / gk.SC
    except OverflowError:
        mg = float('inf') if d > 0 else float('-inf')
    return r < a[0], mg


gk.posA = _posA_safe


def g2_tree(j0):
    one, three = c1.cst(SC, 0), c1.cst(3 * SC, 0)
    others = [j for j in range(4) if j != j0]
    sv = [c1.var(4 + j) for j in range(4)]
    sig = c1.var(8)
    uv = [one if j == j0 else c1.var(9 + others.index(j)) for j in range(4)]
    w = [one, c1.mv(0), c1.mv(1), c1.mv(2)]
    sq = lambda e: c1.mul(e, e)
    cb = lambda e: c1.mul(e, c1.mul(e, e))

    def ssum(ts):
        t = ts[0]
        for x in ts[1:]:
            t = c1.add(t, x)
        return t
    A = ssum([c1.mul(w[j], cb(sv[j])) for j in range(4)])
    Bq = ssum([c1.mul(three, c1.mul(w[j], c1.mul(sq(sv[j]), uv[j]))) for j in range(4)])
    Cq = ssum([c1.mul(three, c1.mul(w[j], c1.mul(sv[j], sq(uv[j])))) for j in range(4)])
    Dq = ssum([c1.mul(w[j], cb(uv[j])) for j in range(4)])
    return c1.sub(sq(c1.add(A, c1.mul(sig, Cq))), c1.mul(sig, sq(c1.add(Bq, c1.mul(sig, Dq)))))


def class_cluster(c, pc, h):
    assert c in ('11', '1w', 'w1', 'ww')
    A_ce, B_ce = c1.CLASSES[c][0], c1.CLASSES[c][1]
    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    s = mp.mpf(pc[3]) / SC
    a, b = c1.coef_values(c, s)
    Am, sols = c1.solve_all(m, a, b, 15)
    info = {'route': 'cluster', 'class': c, 'nsol': len(sols)}
    if len(sols) != 15:
        info['ok'] = False
        info['msg'] = 'nsol %d' % len(sols)
        return info, None, None
    best = None
    for i1 in range(len(sols)):
        for i2 in range(i1 + 1, len(sols)):
            dd = float(mp.norm(sols[i1] - sols[i2]))
            if best is None or dd < best[0]:
                best = (dd, i1, i2)
    F = c1.sysF(A_ce, B_ce)
    slopes = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    Dregs, regok, nbad = [], True, 0
    for i, y in enumerate(sols):
        if i in (best[1], best[2]):
            continue
        ok, D, rinfo = regular_record(F, y, Am, m, pc, h, a, b, c, slopes)
        regok = regok and ok
        nbad += 0 if ok else 1
        Dregs.append(D)
    okc, Dcl, Dc, cinfo = cluster_record(A_ce, B_ce, sols[best[1]], sols[best[2]], Am, m, pc, h)
    yp, ym = sols[best[1]], sols[best[2]]
    gfun = lambda y: y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
    G2c = gfun(yp) * gfun(ym)
    g2ok, g2mg, gR, gI = False, None, 0, 0
    if abs(G2c) > 0:
        cc = mp.conj(G2c) / abs(G2c)
        gR, gI = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
        g2ok, g2mg = _posA_safe(Dcl, c1.mul(c1.cst(gR, gI), g2_tree(Dcl['j0'])))
    core = cinfo['kcheckA'] and cinfo['zinvOK'] and cinfo['bound'] and cinfo['nzA']
    disj = all(c1.disjA(Dregs[i], Dregs[j]) for i in range(len(Dregs)) for j in range(i + 1, len(Dregs)))
    disjc = all(c1.disjA(D, Dc) for D in Dregs)
    oldkill = cinfo['kill'] is not None
    ok = regok and core and (oldkill or g2ok) and disj and disjc
    Dcl['gR'], Dcl['gI'] = gR, gI
    if not oldkill:
        Dcl['kill'] = ('g', 0, 0)
    info.update({'ok': ok, 'old_kill': cinfo['kill'], 'g2_kill': g2ok, 'pair_dist': best[0], 'regular_ok': regok, 'n_reg_bad': nbad,
                 'core': core, 'disj': disj, 'disj_cluster': disjc, 'j0': Dcl['j0']})
    return info, Dregs, Dcl


def ww2_cluster(pc, h):
    A_ce, B_ce = c1.CLASSES['ww2'][0], c1.CLASSES['ww2'][1]
    m = [mp.mpf(pc[t]) / SC for t in range(3)]
    s = mp.mpf(pc[3]) / SC
    a, b = c1.coef_values('ww2', s)
    Am, sols = c1.solve_all(m, a, b, 14)
    info = {'route': 'ww2_cluster', 'class': 'ww2', 'nsol_center': len(sols)}

    if len(sols) == 14:
        best = None
        for i1 in range(len(sols)):
            for i2 in range(i1 + 1, len(sols)):
                dd = float(mp.norm(sols[i1] - sols[i2]))
                if best is None or dd < best[0]:
                    best = (dd, i1, i2)
        yp, ym = sols[best[1]], sols[best[2]]
        reg_sols = [sols[i] for i in range(len(sols)) if i not in (best[1], best[2])]
        pdist = best[0]
    elif len(sols) == 12:
        reg_sols = list(sols)
        m_off = [m[0] + mp.mpf('1e-4'), m[1] + mp.mpf('2e-4'), m[2] + mp.mpf('4e-4')]
        _, sols_off = c1.solve_all(m_off, a, b, 14)
        if len(sols_off) != 14:
            info['ok'] = False
            info['msg'] = 'off-diag nsol=%d' % len(sols_off)
            return info, None, None
        best = None
        for i1 in range(len(sols_off)):
            for i2 in range(i1 + 1, len(sols_off)):
                dd = float(mp.norm(sols_off[i1] - sols_off[i2]))
                if best is None or dd < best[0]:
                    best = (dd, i1, i2)
        yp, ym = sols_off[best[1]], sols_off[best[2]]
        pdist = 0.0
    else:
        info['ok'] = False
        info['msg'] = 'nsol=%d' % len(sols)
        return info, None, None

    F = c1.sysF(A_ce, B_ce)
    slopes = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    Dregs, regok, nbad = [], True, 0
    for y in reg_sols:
        ok, D, rinfo = regular_record(F, y, Am, m, pc, h, a, b, 'ww2', slopes)
        regok = regok and ok
        nbad += 0 if ok else 1
        Dregs.append(D)

    okc, Dcl, Dc, cinfo = cluster_record(A_ce, B_ce, yp, ym, Am, m, pc, h)
    gfun = lambda y: y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
    G2c = gfun(yp) * gfun(ym)
    g2ok, gR, gI = False, 0, 0
    if cinfo['kill'] is None and abs(G2c) > 0:
        cc = mp.conj(G2c) / abs(G2c)
        gR, gI = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
        g2ok, _ = _posA_safe(Dcl, c1.mul(c1.cst(gR, gI), g2_tree(Dcl['j0'])))
    core = cinfo['kcheckA'] and cinfo['zinvOK'] and cinfo['bound'] and cinfo['nzA']
    disj = all(c1.disjA(Dregs[i], Dregs[j]) for i in range(len(Dregs)) for j in range(i + 1, len(Dregs)))
    disjc = all(c1.disjA(D, Dc) for D in Dregs)
    oldkill = cinfo['kill'] is not None
    ok = (len(Dregs) == 12) and regok and core and (oldkill or g2ok) and disj and disjc
    Dcl['gR'], Dcl['gI'] = gR, gI
    if not oldkill:
        Dcl['kill'] = ('g', 0, 0)
    info.update({'ok': ok, 'old_kill': cinfo['kill'], 'g2_kill': g2ok, 'pair_dist': pdist,
                 'regular_ok': regok, 'n_reg_bad': nbad, 'core': core, 'disj': disj,
                 'disj_cluster': disjc, 'j0': Dcl['j0'], 'E_float': cinfo['E_float']})
    return info, Dregs, Dcl
