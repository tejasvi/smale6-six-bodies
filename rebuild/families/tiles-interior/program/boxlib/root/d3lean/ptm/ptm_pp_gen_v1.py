#!/usr/bin/env python3

import json
import sys
import time
import numpy as np
import ptm_ref_v1 as R
from ptm_dsl_v1 import B as Builder

S = 'BOXLIB'
M1C, M2C = 214748365, 322122547

def rows(Bd, poles):
    x, y, z12, z13, z23 = (Bd.fv(j) for j in range(5))
    m1, m2, m3, u2 = (Bd.pv(k) for k in range(4))
    one = Bd.one()
    mul, add, sub = Bd.mul, Bd.add, Bd.sub
    v3 = Bd.neg(add(m1, mul(m2, u2)))
    U2 = mul(u2, u2)
    v32 = mul(v3, v3)
    m32 = mul(m3, m3)
    m34 = mul(m32, m32)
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

def qu_row(Bd):
    u = Bd.fv(0)
    m1, m2, m3 = Bd.pv(0), Bd.pv(1), Bd.pv(2)
    mul, add = Bd.mul, Bd.add
    m1s, m2s = mul(m1, m1), mul(m2, m2)
    a4 = mul(m1, m2s)
    a3 = Bd.smul(2, mul(m1s, m2))
    a2 = add(add(mul(m1s, m1), mul(m2s, m2)), mul(mul(m3, m3), m3))
    a1 = Bd.smul(2, a4)
    a0 = mul(m1s, m2)
    u2 = mul(u, u)
    return [add(add(add(add(mul(a4, mul(u2, u2)), mul(a3, mul(u2, u))), mul(a2, u2)), mul(a1, u)), a0)]

class System:
    def __init__(self, ONE, nf, builder_fn):
        self.Bd = Builder(ONE, nf)
        self.F = builder_fn(self.Bd)
        self.n = nf
        zero = self.Bd.cst(0, 0)
        self.J = [[(self.Bd.d(f, j) if self.Bd.d(f, j) is not None else zero) for j in range(nf)] for f in self.F]
        self.Fprog, posF = self.Bd.emit(self.F)
        self.Fo = [posF[o] for o in self.F]
        flat = [o for row in self.J for o in row]
        self.Jprog, posJ = self.Bd.emit(flat)
        self.Jo = [[posJ[o] for o in row] for row in self.J]

    def Fnum(self, fv, pv):
        return self.Bd.evaluate(self.F, fv, pv, [])

    def Jnum(self, fv, pv):
        flat = [o for row in self.J for o in row]
        vals = self.Bd.evaluate(flat, fv, pv, [])
        n = self.n
        return [[vals[i * n + j] for j in range(n)] for i in range(n)]

def newton(sysm, z, pv, iters=6):

    n = sysm.n
    for _ in range(iters):
        F = sysm.Fnum(z, pv)
        J = sysm.Jnum(z, pv)
        shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
        Fm = np.stack([np.broadcast_to(np.asarray(f, dtype=complex), shp) for f in F], -1)
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), shp) for j in range(n)], -1)
                       for i in range(n)], -2)
        dz = np.linalg.solve(Jm, Fm[..., None])[..., 0]
        z = [z[k] - dz[..., k] for k in range(n)]
    return z, np.max(np.abs(dz))

def torus(N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    T0, T1 = np.meshgrid(w, w, indexing='ij')
    return T0.ravel(), T1.ravel()

def taylor(vals, N, d):

    V = vals.reshape(vals.shape[:-1] + (N, N))
    C = np.fft.fft2(V, axes=(-2, -1)) / (N * N)
    out = {}
    for a0 in range(d + 1):
        for a1 in range(d + 1 - a0):
            out[(a0, a1)] = C[..., a0, a1]
    tail = np.zeros(vals.shape[:-1])
    for a0 in range(N // 2):
        for a1 in range(N // 2):
            if a0 + a1 > d:
                tail = tail + np.abs(C[..., a0, a1])
    return out, tail

def poly_eval(co, t0, t1):
    return sum(c * t0 ** a[0] * t1 ** a[1] for a, c in co.items())

def to_model(ly, co):

    re = {a: int(round(float(np.real(c)) * ly.ONE)) for a, c in co.items()}
    im = {a: int(round(float(np.imag(c)) * ly.ONE)) for a, c in co.items()}
    m, ok = R.cm_mk(ly, ly.pack(re), ly.pack(im))
    assert ok, 'data model layout'
    return m, (ly.pack(re), ly.pack(im))

def krawczyk_radii(ly, sysm, cenD, Ypairs_models, pins, rad0, maxit=12):

    n = sysm.n
    rad = list(rad0)
    hist = []
    for it in range(maxit):
        ok, rho, Bm = tube_check_models(ly, sysm, cenD, Ypairs_models, pins, rad)
        hist.append((ok, rad))
        if ok:
            return True, rad, rho, Bm, it + 1
        new = []
        for i in range(n):
            v = rho[i] + sum(Bm[i][j] * rad[j] for j in range(n)) // ly.ONE
            new.append(max(1, v * 27 // 20 + 1))
        if max(new) > 64 * ly.ONE:
            return False, new, rho, Bm, it + 1
        rad = new
    return False, rad, rho, Bm, maxit

def tube_check_models(ly, sysm, cenD, Ymods, pins, rad):

    n = sysm.n
    cen = [R.cm_mk(ly, *p)[0] for p in cenD]
    resF, okF = R.eval_prog(ly, sysm.Fprog, cen, pins, [])
    Fc = [R.node_at(resF, k) for k in sysm.Fo]
    ok = okF
    rho = []
    for i in range(n):
        acc = R.cm_cst(ly, 0, 0)
        for j in range(n):
            t, o = R.cm_mul(ly, Ymods[i][j], Fc[j])
            ok = ok and o
            acc = R.cm_add(acc, t)
        acc, o = R.cm_norm(ly, acc)
        ok = ok and o
        rho.append(R.cm_hi(acc))
    tube = [R.cm_adde(c, r) for c, r in zip(cen, rad)]
    resJ, okJ = R.eval_prog(ly, sysm.Jprog, tube, pins, [])
    ok = ok and okJ
    Jt = [[R.node_at(resJ, k) for k in row] for row in sysm.Jo]
    Bm = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = R.cm_cst(ly, ly.ONE, 0) if i == j else R.cm_cst(ly, 0, 0)
            for k in range(n):
                t, o = R.cm_mul(ly, Ymods[i][k], Jt[k][j])
                ok = ok and o
                acc = R.cm_sub(acc, t)
            acc, o = R.cm_norm(ly, acc)
            ok = ok and o
            row.append(R.cm_hi(acc))
        Bm.append(row)
    for i in range(n):
        lhs = rho[i] * ly.ONE + sum(Bm[i][j] * rad[j] for j in range(n))
        ok = ok and lhs < rad[i] * ly.ONE
    return ok, rho, Bm

def main():
    h = float(sys.argv[1])
    d, dY, SC, s = (int(v) for v in sys.argv[2:6])
    N = int(sys.argv[6]) if len(sys.argv) > 6 else 16
    csel = sys.argv[7] if len(sys.argv) > 7 else 'all'
    outp = sys.argv[8] if len(sys.argv) > 8 else None
    ly = R.Lay(2, d, SC, s)
    hq = int(round(h * 2 ** 30))
    hd = hq / 2 ** 30
    m1c, m2c = M1C / 2 ** 30, M2C / 2 ** 30
    T0, T1 = torus(N)
    ref = json.load(open(S + '/d3cover/pilot/PILOT_REF_v1.json'))['roots']
    idx = list(range(len(ref))) if csel == 'all' else [int(v) for v in csel.split(',')]
    t_start = time.time()

    sh = SC - 30
    pm1 = R.cm_mk(ly, ly.pack({(0, 0): M1C << sh, (1, 0): hq << sh}), 0)[0]
    pm2 = R.cm_mk(ly, ly.pack({(0, 0): M2C << sh, (0, 1): hq << sh}), 0)[0]
    pm3 = R.cm_mk(ly, ly.pack({(0, 0): (1 << SC) - ((M1C + M2C) << sh), (1, 0): -(hq << sh), (0, 1): -(hq << sh)}), 0)[0]
    usys = System(ly.ONE, 1, qu_row)

    steps = np.linspace(0, 1, 41)

    def masses(sv):
        m1 = m1c + hd * sv * T0
        m2 = m2c + hd * sv * T1
        return m1, m2, 1 - m1 - m2

    ureps = {}
    for rep in (0, 1):
        u0 = [complex(r['u2'].replace(' ', '')) for r in ref if r['rep'] == rep][0]
        u = [np.full(T0.shape, u0, dtype=complex)]
        upath = []
        for sv in steps:
            m1, m2, m3 = masses(sv)
            u, err = newton(usys, u, [m1, m2, m3], iters=5)
            upath.append(u[0].copy())
        ureps[rep] = upath

    upins = {}
    urep_info = {}
    for rep in (0, 1):
        co, tail = taylor(ureps[rep][-1], N, d)
        um, uD = to_model(ly, co)

        m1, m2, m3 = masses(1.0)
        uval = poly_eval(co, T0, T1)
        Jv = usys.Jnum([uval], [m1, m2, m3])[0][0]
        yco, _ = taylor(1 / Jv, N, dY)
        Ym = [[to_model(ly, yco)[0]]]
        ok, rad, rho, Bm, its = krawczyk_radii(ly, usys, [uD], Ym, [pm1, pm2, pm3], [1 << (SC - 40)])
        urep_info[rep] = dict(ok=ok, r_u=rad[0] / ly.ONE, rho=rho[0] / ly.ONE, B=Bm[0][0] / ly.ONE, its=its,
                              tail=float(tail))
        upins[rep] = R.cm_adde(um, rad[0])
        print('u-root rep %d: ok %s r_u %.3e rho %.3e B %.3e tail %.2e its %d' % (
            rep, ok, rad[0] / ly.ONE, rho[0] / ly.ONE, Bm[0][0] / ly.ONE, float(tail), its), flush=True)

    systems = {}
    results = []
    for ci in idx:
        r = ref[ci]
        poles = tuple(r['chart'])
        if poles not in systems:
            systems[poles] = System(ly.ONE, 5, lambda Bd, p=poles: rows(Bd, p))
        sysm = systems[poles]
        h12, h13, h23 = (complex(r[k].replace(' ', '')) for k in ('h12', 'h13', 'h23'))
        zc = {'12': h12, '13': h13, '23': h23}
        z0 = [complex(r['x'].replace(' ', '')), complex(r['y'].replace(' ', ''))] + \
             [(1 / zc[k] if k in poles else zc[k]) for k in ('12', '13', '23')]
        z = [np.full(T0.shape, v, dtype=complex) for v in z0]
        rep = r['rep']
        bad = False
        for si, sv in enumerate(steps):
            m1, m2, m3 = masses(sv)
            z, err = newton(sysm, z, [m1, m2, m3, ureps[rep][si]], iters=4)
            if not np.all(np.isfinite(err)) or err > 1e-6:
                bad = True
        m1, m2, m3 = masses(1.0)
        cos, tails = [], []
        for k in range(5):
            co, tail = taylor(z[k], N, d)
            cos.append(co)
            tails.append(float(tail))
        cenD = [to_model(ly, co)[1] for co in cos]

        cv = [poly_eval(co, T0, T1) for co in cos]
        uval = poly_eval(taylor(ureps[rep][-1], N, d)[0], T0, T1)
        Jv = sysm.Jnum(cv, [m1, m2, m3, uval])
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(5)], -1)
                       for i in range(5)], -2)
        Yv = np.linalg.inv(Jm)
        Ymods = [[to_model(ly, taylor(Yv[..., i, j], N, dY)[0])[0] for j in range(5)] for i in range(5)]
        pins = [pm1, pm2, pm3, upins[rep]]
        ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Ymods, pins, [1 << (SC - 40)] * 5)
        relr = max(rad[k] / ly.ONE / max(abs(z0[k]), 1e-3) for k in range(5))
        rowsum = max(sum(Bm[i]) / ly.ONE for i in range(5))
        results.append(dict(cls=ci, rep=rep, chart=list(poles), ok=ok, its=its, track_bad=bad, tails=tails,
                            rad=[v / ly.ONE for v in rad], rho=[v / ly.ONE for v in rho], maxBrow=rowsum, relr=relr))
        print('class %3d rep %d chart %-6s ok %-5s its %2d tailmax %.2e rmax/|z| %.2e maxBrow %.3f track_bad %s (%.0fs)' % (
            ci, rep, ','.join(poles) or 'H', ok, its, max(tails), relr, rowsum, bad, time.time() - t_start), flush=True)
    npass = sum(1 for x in results if x['ok'])
    print('SUMMARY h %g d %d dY %d SC %d s %d N %d: %d / %d classes pass; u-roots %s; F nodes %s J nodes %s' % (
        h, d, dY, SC, s, N, npass, len(results), [urep_info[r]['ok'] for r in (0, 1)],
        {k: len(v.Fprog) for k, v in systems.items()}, {k: len(v.Jprog) for k, v in systems.items()}), flush=True)
    if outp:
        json.dump(dict(h=h, d=d, dY=dY, SC=SC, s=s, N=N, uroots=urep_info, classes=results), open(outp, 'w'))

if __name__ == '__main__':
    main()
