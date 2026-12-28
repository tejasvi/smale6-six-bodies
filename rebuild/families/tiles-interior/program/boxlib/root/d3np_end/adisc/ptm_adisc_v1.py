#!/usr/bin/env python3

import os
import sys
import json
import time
import math
import numpy as np

S = 'BOXLIB'
PTM = S + '/d3lean/ptm'
HAND = S + '/d3raw/given'
sys.path.insert(0, PTM)
sys.path.insert(1, HAND)
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton, to_model, krawczyk_radii
import mpmath as mp

SEEDS = ['x2', 'y2', 'A1', 'z12', 'z13', 'z23', 'U2', 'U3', 'L0']

# ---------------------------------------------------------------- programs (data)
def rows_a(Bd, poles):

    x, y, z12, z13, z23 = (Bd.fv(j) for j in range(5))
    m1, m2, m3, U2, U3 = (Bd.pv(k) for k in range(5))
    one = Bd.one()
    mul, add, sub = Bd.mul, Bd.add, Bd.sub
    m32 = mul(m3, m3)
    m34 = mul(m32, m32)
    v32 = mul(m32, U3)
    U22 = mul(U2, U2)
    a0 = mul(mul(m1, U2), v32)
    ax = mul(m2, v32)
    ay = mul(mul(m32, m3), U2)
    p13 = sub(v32, m32)
    N3 = mul(m32, v32)
    m32U2 = mul(m32, U2)
    p23 = sub(v32, m32U2)
    N4 = mul(m32U2, v32)
    m34U22 = mul(m34, U22)
    v34 = mul(v32, v32)
    x2 = mul(x, x)
    y2 = mul(y, y)
    R0 = add(add(a0, mul(ax, mul(x2, x))), mul(ay, mul(y2, y)))
    D12 = mul(sub(U2, one), sub(x2, U2))
    D13 = mul(p13, sub(mul(m32, y2), v32))
    D23 = mul(p23, sub(mul(m32U2, y2), mul(v32, x2)))
    E12 = sub(D12, mul(U2, mul(z12, z12))) if '12' in poles else sub(mul(D12, mul(z12, z12)), U2)
    E13 = sub(D13, mul(N3, mul(z13, z13))) if '13' in poles else sub(mul(D13, mul(z13, z13)), N3)
    E23 = sub(D23, mul(N4, mul(z23, z23))) if '23' in poles else sub(mul(D23, mul(z23, z23)), N4)
    A12 = mul(mul(m34, x), sub(U22, x2))
    A13 = mul(y, sub(v34, mul(m34, y2)))
    A23 = mul(mul(x, y), sub(mul(m34U22, y2), mul(v34, x2)))
    zs = {'12': z12, '13': z13, '23': z23}
    cubes = {k: mul(mul(zs[k], zs[k]), zs[k]) for k in zs}
    terms = []
    for k, A in (('12', A12), ('13', A13), ('23', A23)):
        w = None
        if k not in poles:
            w = cubes[k]
        for p in poles:
            if p != k:
                w = cubes[p] if w is None else mul(w, cubes[p])
        terms.append(A if w is None else mul(A, w))
    K = sub(sub(terms[0], terms[1]), terms[2])
    return [R0, E12, E13, E23, K]

def kill_prog_a(Bd, poles):

    x, y, z12, z13, z23 = (Bd.fv(j) for j in range(5))
    m1, m2, m3, U2, U3 = (Bd.pv(k) for k in range(5))
    one = Bd.one()
    mul, add, sub = Bd.mul, Bd.add, Bd.sub
    zs = {'12': z12, '13': z13, '23': z23}
    hh = {k: (Bd.rcp(zs[k], SEEDS.index('z' + k)) if k in poles else zs[k]) for k in ('12', '13', '23')}
    c12 = mul(x, hh['12'])
    c13 = mul(y, hh['13'])
    c23 = mul(mul(x, y), hh['23'])
    c12c = mul(mul(c12, c12), c12)
    c13c = mul(mul(c13, c13), c13)
    c23c = mul(mul(c23, c23), c23)
    x2 = mul(x, x)
    y2 = mul(y, y)
    x3 = mul(x2, x)
    iU2 = Bd.rcp(U2, SEEDS.index('U2'))
    iU3 = Bd.rcp(U3, SEEDS.index('U3'))
    ix2 = Bd.rcp(x2, SEEDS.index('x2'))
    iy2 = Bd.rcp(y2, SEEDS.index('y2'))
    U2m = sub(U2, one)
    U3m = sub(U3, one)
    A1 = mul(U3, sub(one, x3))
    B1n = add(add(add(mul(mul(mul(c12c, m1), mul(U2, U3)), U2m), mul(mul(mul(c12c, m2), mul(U3, x3)), U2m)),
                  mul(mul(mul(c13c, m3), mul(U2, x3)), U3m)), mul(mul(mul(c23c, m3), U2), sub(U2, U3)))
    B1 = mul(B1n, iU2)
    Mc = add(mul(mul(mul(m2, c12c), U2m), iU2), mul(mul(mul(m3, c13c), U3m), iU3))
    M5x = sub(Bd.neg(mul(B1, Bd.rcp(A1, SEEDS.index('A1')))), Mc)
    L0x = sub(sub(Mc, mul(mul(m2, c12c), sub(one, mul(U2, ix2)))), mul(mul(m3, c13c), sub(one, mul(U3, iy2))))
    num = add(add(m1, mul(mul(m2, U2), x)), mul(mul(m3, U3), y))
    q = mul(num, Bd.rcp(L0x, SEEDS.index('L0')))
    sargs = {'U2': U2, 'U3': U3, 'x2': x2, 'y2': y2, 'A1': A1, 'z12': z12, 'z13': z13, 'z23': z23, 'L0': L0x}
    return [A1, M5x, L0x, num, q], sargs

# ---------------------------------------------------------------- 3-torus FFT models
def torus3(N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    T0, T1, T2 = np.meshgrid(w, w, w, indexing='ij')
    return T0.ravel(), T1.ravel(), T2.ravel()

def taylor3(vals, N, d):
    V = np.asarray(vals).reshape(np.shape(vals)[:-1] + (N, N, N))
    C = np.fft.fftn(V, axes=(-3, -2, -1)) / N ** 3
    out = {}
    tail = 0.0
    for a0 in range(N // 2):
        for a1 in range(N // 2):
            for a2 in range(N // 2):
                if a0 + a1 + a2 <= d:
                    out[(a0, a1, a2)] = C[..., a0, a1, a2]
                else:
                    tail = tail + np.abs(C[..., a0, a1, a2])
    return out, tail

def peval3(co, t0, t1, t2):
    return sum(c * t0 ** a[0] * t1 ** a[1] * t2 ** a[2] for a, c in co.items())

# ---------------------------------------------------------------- setup
G = {}

def setup(m1c, m2c, hq, acr, aci, radii, d, dY, SC, s, N):

    ly = R.Lay(3, d, SC, s)
    sh = SC - 30
    ONE = 1 << SC
    pdat = [ly.pack({(0, 0, 0): m1c << sh, (1, 0, 0): hq << sh}), ly.pack({(0, 0, 0): m2c << sh, (0, 1, 0): hq << sh}),
            ly.pack({(0, 0, 0): ONE - ((m1c + m2c) << sh), (1, 0, 0): -(hq << sh), (0, 1, 0): -(hq << sh)})]
    pm = [R.cm_mk(ly, p, 0)[0] for p in pdat]
    T0, T1, T2 = torus3(N)
    hd = hq / 2 ** 30
    G.update(ly=ly, pm=pm, T=(T0, T1, T2), N=N, d=d, dY=dY, SC=SC, s=s, m1c=m1c / 2 ** 30, m2c=m2c / 2 ** 30, hd=hd,
             ac=complex(acr, aci) / 2 ** 30, ra=max(radii), pins_r={}, b_info={}, systems={}, ksys={})
    for r in radii:
        raq = int(round(r * 2 ** 30))
        pa, oka = R.cm_mk(ly, ly.pack({(0, 0, 0): acr << sh, (0, 0, 1): raq << sh}), ly.pack({(0, 0, 0): aci << sh}))
        m1v = m1c / 2 ** 30 + hd * T0
        m2v = m2c / 2 ** 30 + hd * T1
        av = complex(acr, aci) / 2 ** 30 + (raq / 2 ** 30) * T2
        qv = m1v * av + m2v
        qm, ok1 = R.cm_mul(ly, pm[0], pa)
        qm = R.cm_add(qm, pm[1])
        seed, seedD = to_model(ly, taylor3(1 / qv, N, d)[0])
        inv, ok2 = R.cm_rcp(ly, qm, seed)
        m3a, ok3 = R.cm_mul(ly, pm[2], pa)
        pb, ok4 = R.cm_mul(ly, m3a, inv)
        pb = R.cm_neg(pb)
        G['pins_r'][r] = pm + [pa, pb]
        G['b_info'][r] = dict(ok=bool(oka and ok1 and ok2 and ok3 and ok4), b_err=pb[3] / ONE, raq=raq)
    return G

def base(sm, sa, T=None):

    T0, T1, T2 = G['T'] if T is None else T
    m1 = G['m1c'] + G['hd'] * sm * T0
    m2 = G['m2c'] + G['hd'] * sm * T1
    m3 = 1 - m1 - m2
    a = G['ac'] + G['ra'] * sa * T2
    b = -m3 * a / (m1 * a + m2)
    return [m1, m2, m3, a, b]

def system_for(chart):
    if chart not in G['systems']:
        G['systems'][chart] = System(G['ly'].ONE, 5, lambda Bd, p=chart: rows_a(Bd, p))
    return G['systems'][chart]

def ksys_for(chart):
    if chart not in G['ksys']:
        Bk = Builder(G['ly'].ONE, 5)
        kouts, sargs = kill_prog_a(Bk, chart)
        kprog, kpos = Bk.emit(kouts)
        used = sorted(set(t[2] for t in kprog if t[0] == 'rcp'))
        kprog = [(t[0], t[1], used.index(t[2])) if t[0] == 'rcp' else t for t in kprog]
        G['ksys'][chart] = (Bk, kouts, sargs, kprog, [kpos[o] for o in kouts], used)
    return G['ksys'][chart]

# ---------------------------------------------------------------- classes at the centre
def mpc_str(t):
    t = t.replace(' ', '').strip('()')
    if not t.endswith('j'):
        return complex(float(t), 0)
    return complex(t)

def classes_at_centre(fib):

    import d3pp_curve as M
    js = json.load(open(fib))
    groups = {}
    for p in js['points']:
        groups.setdefault(p['iu'], []).append(p)
    iu = min(groups, key=lambda k: abs(complex(*groups[k][0]['u2']) ** 2 - G['ac']))
    P = groups[iu]
    u2, u3 = mpc_str(P[0]['u2_mp']), mpc_str(P[0]['u3_mp'])
    out = []
    bc = [np.asarray(v, dtype=complex).reshape(1) for v in base(0.0, 0.0, T=(np.zeros(1), np.zeros(1), np.zeros(1)))]
    for p in P:
        x, y = mpc_str(p['x_mp']), mpc_str(p['y_mp'])
        c = M.cvals(x, y, (u2, u3), tuple(p['s']))
        h = {'12': c[0] / x, '13': c[1] / y, '23': c[2] / (x * y)}
        chart = tuple(k for k in ('12', '13', '23') if abs(1 / h[k]) < 0.5)
        z0 = [x, y] + [(1 / h[k] if k in chart else h[k]) for k in ('12', '13', '23')]
        sysm = system_for(chart)
        z = [np.array([v]) for v in z0]
        z, err = newton(sysm, z, bc, iters=8)
        out.append(dict(chart=chart, z0=[complex(v[0]) for v in z], move=float(max(abs(complex(v[0]) - w) for v, w in zip(z, z0))),
                        res=float(err)))
    return out, iu, abs(u2 * u2 - G['ac'])

def zfull(c):

    z = c['z0']
    return np.array([z[0], z[1]] + [(1 / z[2 + i] if k in c['chart'] else z[2 + i]) for i, k in enumerate(('12', '13', '23'))])

def distinct(cls):
    zs = [zfull(c) for c in cls]
    dmin = 1e9
    for i in range(len(zs)):
        for j in range(i + 1, len(zs)):
            fl = zs[j] * np.array([1, 1, -1, -1, -1])
            dmin = min(dmin, np.max(np.abs(zs[i] - zs[j])), np.max(np.abs(zs[i] - fl)))
    return dmin

# ---------------------------------------------------------------- tracking and fits
def _astep(sysm, z, s0, s1, depth, iters):

    z1, err = newton(sysm, z, base(1.0, s1), iters=iters)
    move = max(float(np.max(np.abs(u - v))) for u, v in zip(z1, z))
    if np.all(np.isfinite(err)) and err <= 1e-7 and move < G.get('maxmove', 0.2):
        return z1, True
    if depth <= 0:
        return z1, False
    sm = 0.5 * (s0 + s1)
    zm, ok = _astep(sysm, z, s0, sm, depth - 1, iters)
    if not ok:
        return zm, False
    return _astep(sysm, zm, sm, s1, depth - 1, iters)

def track(c, radii, msteps=21, asteps=40, iters=3, sysm=None):

    sysm = sysm or system_for(c['chart'])
    shp = G['T'][0].shape
    z = [np.full(shp, v, dtype=complex) for v in c['z0']]
    bad = False
    for sv in np.linspace(0, 1, msteps):
        z, err = newton(sysm, z, base(sv, 0.0), iters=iters)
        if not np.all(np.isfinite(err)) or err > 1e-7:
            bad = True
    out = {}
    fr = sorted(radii)
    grid = np.linspace(0, 1, asteps + 1)
    for s0, sa in zip(grid[:-1], grid[1:]):
        z, ok = _astep(sysm, z, s0, sa, G.get('adapt', 0), iters)
        if not ok:
            bad = True
        for f in fr:
            if abs(sa - f) < 1e-12:
                z2, err2 = newton(sysm, z, base(1.0, sa), iters=2)
                out[f] = ([v.copy() for v in z2], bad or not (np.all(np.isfinite(err2)) and err2 < 1e-9))
    return out

def tube_for(c, zt, sa, pins, sysm=None):

    ly, N, d, dY, SC = G['ly'], G['N'], G['d'], G['dY'], G['SC']
    sysm = sysm or system_for(c['chart'])
    n = sysm.n
    cos, tails = [], []
    for k in range(n):
        co, tail = taylor3(zt[k], N, d)
        cos.append(co)
        tails.append(float(tail))
    res = dict(tails=tails)
    try:
        cenD = [to_model(ly, co)[1] for co in cos]
        T0, T1, T2 = G['T']
        cv = [peval3(co, T0, T1, T2) for co in cos]
        bv = base(1.0, sa)
        Jv = sysm.Jnum(cv, bv)
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(n)], -1)
                       for i in range(n)], -2)
        Yv = np.linalg.inv(Jm)
        Yall = [[to_model(ly, taylor3(Yv[..., i, j], N, dY)[0]) for j in range(n)] for i in range(n)]
    except (AssertionError, np.linalg.LinAlgError) as ex:
        res.update(ok=False, reason='layout' if isinstance(ex, AssertionError) else 'singular')
        return res, None
    Ymods = [[y[0] for y in row] for row in Yall]
    if G.get('kdiag'):
        ok, rad, rho, Bm, its, hist = krawczyk_hist(ly, sysm, cenD, Ymods, pins, [1 << (SC - 40)] * n)
        res['khist'] = hist
        res['Ytail'] = max(float(taylor3(Yv[..., i, j], N, dY)[1]) for i in range(n) for j in range(n))
        res['Ymax'] = float(np.max(np.sum(np.abs(Yv), axis=-1)))
    else:
        ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Ymods, pins, [1 << (SC - 40)] * n)
    res.update(ok=bool(ok), reason=None if ok else 'krawczyk', its=its, rad=[int(v) for v in rad], cenD=[[int(a), int(b)] for a, b in cenD],
               maxBrow=max(sum(Bm[i]) / ly.ONE for i in range(n)),
               relr=max(rad[k] / ly.ONE / max(abs(c['z0'][k]), 1e-3) for k in range(n)))
    return res, (cos, cenD, cv, bv)

def krawczyk_hist(ly, sysm, cenD, Ymods, pins, rad0, maxit=12):

    from ptm_pp_gen_v1 import tube_check_models
    n = sysm.n
    rad, hist = list(rad0), []
    for it in range(maxit):
        ok, rho, Bm = tube_check_models(ly, sysm, cenD, Ymods, pins, rad)
        hist.append([max(rho) / ly.ONE, max(sum(r) for r in Bm) / ly.ONE, max(rad) / ly.ONE])
        if ok:
            return True, rad, rho, Bm, it + 1, hist
        new = [max(1, (rho[i] + sum(Bm[i][j] * rad[j] for j in range(n)) // ly.ONE) * 27 // 20 + 1) for i in range(n)]
        if max(new) > 64 * ly.ONE:
            return False, new, rho, Bm, it + 1, hist
        rad = new
    return False, rad, rho, Bm, maxit, hist

# ---------------------------------------------------------------- kills (complex-safe variants of tests 1 and 3)
def im_gt_c(ly, x, T):

    r0, i0 = abs(KL.dig0(ly, x[0])), abs(KL.dig0(ly, x[1]))
    rest = max(KL.l1n(ly, x[0]) + KL.l1n(ly, x[1]) - r0 - i0, 0)
    return x[2] < ly.HALF and rest + x[3] + T < i0

def kill_for(c, fitdata, rad, pins):
    ly, N, d = G['ly'], G['N'], G['d']
    cos, cenD, cv, bv = fitdata
    Bk, kouts, sargs, kprog, KO, used = ksys_for(c['chart'])
    T0, T1, T2 = G['T']
    svals = Bk.evaluate([sargs[SEEDS[i]] for i in used], cv, bv, [T0, T1, T2])
    try:
        seedD = [to_model(ly, taylor3(1 / np.broadcast_to(np.asarray(v, dtype=complex), T0.shape), N, d)[0])[1] for v in svals]
    except AssertionError:
        return dict(kill=None, reason='seed layout')
    cen = [R.cm_mk(ly, *p)[0] for p in cenD]
    seeds = [R.cm_mk(ly, *p)[0] for p in seedD]
    resk, okp = R.eval_prog(ly, kprog, [R.cm_adde(cm, r) for cm, r in zip(cen, rad)], pins, seeds)
    if not okp:
        return dict(kill=None, reason='kill program guard')
    A1, M5, L0, Nm, Q = [R.node_at(resk, k) for k in KO]
    return kill_tests(ly, A1, M5, L0, Nm, Q)

def kill_tests(ly, A1, M5, L0, Nm, Q):

    dU = -((-(1 << G['SC'])) // 1000)
    lM5, lL0, lNum = KL.lo_best(ly, M5), KL.lo_best(ly, L0), KL.lo_best(ly, Nm)
    tests = {}
    tests[1] = KL.lo_ok(ly, A1, 1) and im_gt_c(ly, M5, 0)
    tests[2] = KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, M5, lM5) and dU <= 9 * lM5
    tests[3] = lL0 > 0 and im_gt_c(ly, Q, 0)
    tests[4] = Nm[2] < ly.HALF and KL.lo_ok(ly, L0, lL0) and KL.hiv(ly, Nm) < 9 * lL0
    tests[5] = (KL.lo_ok(ly, A1, 1) and 0 < lL0 and KL.lo_ok(ly, L0, lL0) and KL.lo_ok(ly, M5, lM5) and KL.lo_ok(ly, Nm, lNum)
                and dU * KL.hiv(ly, L0) <= lM5 * lNum)

    i0 = abs(KL.dig0(ly, M5[1]))
    r0 = abs(KL.dig0(ly, M5[0]))
    rest = max(KL.l1n(ly, M5[0]) + KL.l1n(ly, M5[1]) - r0 - i0, 0) + M5[3]
    m2 = (i0 - rest) / max(math.hypot(r0, i0), 1)
    m4 = 1 - KL.hiv(ly, Nm) / (9 * lL0) if lL0 > 0 else -9
    qi0 = abs(KL.dig0(ly, Q[1]))
    qr0 = abs(KL.dig0(ly, Q[0]))
    qrest = max(KL.l1n(ly, Q[0]) + KL.l1n(ly, Q[1]) - qr0 - qi0, 0) + Q[3]
    m3 = (qi0 - qrest) / max(math.hypot(qr0, qi0), 1)
    passing = [t for t in (1, 4, 2, 5, 3) if tests[t]]
    return dict(kill=passing[0] if passing else None, passing=passing, m_T2=m2, m_T3a=m3, m_T3b=m4)

# ---------------------------------------------------------------- disjointness
def lo_bound(ly, m):
    mm, ok = R.cm_norm(ly, m)
    r0 = KL.dig0(ly, mm[0])
    i0 = KL.dig0(ly, mm[1])
    return max(abs(r0), abs(i0)) - (mm[2] - abs(r0) - abs(i0)) - mm[3]

def disjoint(res, cls):
    ly = G['ly']
    bad, npairs = [], 0
    ok = [r for r in res if r.get('ok')]
    mods = {r['cls']: [R.cm_mk(ly, a, b)[0] for a, b in r['cenD']] for r in ok}
    for i in range(len(ok)):
        for j in range(i + 1, len(ok)):
            a, b = ok[i], ok[j]
            ca, cb = cls[a['cls']]['chart'], cls[b['cls']]['chart']
            npairs += 1
            for partner in (False, True):
                sep = False
                for k in range(5):
                    if k >= 2 and ((('12', '13', '23')[k - 2] in ca) != (('12', '13', '23')[k - 2] in cb)):
                        continue
                    ma, mb = mods[a['cls']][k], mods[b['cls']][k]
                    diff = R.cm_add(ma, mb) if (partner and k >= 2) else R.cm_sub(ma, mb)
                    if lo_bound(ly, diff) > a['rad'][k] + b['rad'][k]:
                        sep = True
                        break
                if not sep:
                    bad.append((a['cls'], b['cls'], partner))
    return dict(pairs=npairs, bad=bad)
