#!/usr/bin/env python3
"""
DIAGNOSTIC lines read the packed value through El.pm(K) when the value is an El (the test itself uses inner ops only, unchanged).
v1 docstring follows:
EXACT Python twin of PK2.XGAnnV1, op for op, on top of


  gannT(I, G, kd, R0n, R0e)   = sum_{k<kd} magN c_k R0n^k (2^R0e)^(kd-k) + sum_{k>kd} magN c_k R0n^kd + er (2^R0e)^kd
  excl_ann_testG(I, G, kd, R0n, R0e) = kd < #cs and rePos (kmul c_kd (R0n^kd) 0 - cstD T' 0 S)

Lean: PK2.excl_annG: a model passing the test encloses no zero at any q with R0n / 2^R0e <= |gxiRaw q| <= 1.
PK2.gannT_two_one_zero: gannT I G 2 1 0 = gexclT I G.

selftest():
  (1) gannT(., 2, 1, 0) == gexclT and the test against excl_testG on engine models (gmul of gdataX models);
  (2) an exact-rational spot check of the annulus bound (random magnitudes; test passing => |sum g_k xi^k| > er / 2^S at
      sampled xi on the annulus), independent of the engine."""
import sys
import random
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, 'none')
import pk2_xg_twin_v1 as X  # noqa: E402

M = X.M


def gannT(I, G, kd, R0n, R0e):
    acc = 0
    for k in range(len(G.cs)):
        if k < kd:
            t = I.magN(G.cs[k]) * R0n ** k * (2 ** R0e) ** (kd - k)
        elif k == kd:
            t = 0
        else:
            t = I.magN(G.cs[k]) * R0n ** kd
        acc = acc + t
    return acc + G.er * (2 ** R0e) ** kd


def excl_ann_testG(I, G, kd, R0n, R0e, diag=None):
    if not kd < len(G.cs):
        return False
    T = gannT(I, G, kd, R0n, R0e)
    d = I.sub(I.kmul(G.cs[kd], R0n ** kd, 0), I.cstD(T, 0, I.S))
    res = I.rePos(d)
    if diag is not None:
        diag['T'] = T
        dd = d.pm(I.K) if hasattr(d, 'pm') else d
        diag['c0'] = M.c0(I.K, dd[0])
        diag['n1e'] = M.n1(I.K, dd[0]) + dd[0].e
    return res


def _engine_models():
    K6 = M.mk_kit(6, 64, 192)
    I = X.MixI(K6)
    ts = M.monos(6)
    out = []
    for c0, c1 in ((3 << 64, 1 << 63), (1 << 62, 3 << 64), (5 << 63, 1 << 60)):
        a = X.gdataX(K6, 80, ts, [(X.enc_stream(80, ts, {(0, 0, 0): c0}), 0),
                                  (0, X.enc_stream(80, ts, {(1, 0, 0): c1}))])
        out.append(X.gmul(I, 10, a, a))
    # a real-dominant xi coefficient: (c0 + c1 xi)^2 with c1 >> c0 real, so c_2 = c1^2 dominates (tests pass)
    a = X.gdataX(K6, 80, ts, [(X.enc_stream(80, ts, {(0, 0, 0): 1 << 60}), 0),
                              (X.enc_stream(80, ts, {(0, 0, 0): 3 << 64}), 0)])
    out.append(X.gmul(I, 10, a, a))
    return I, out


def _rational_spot(seed=1, trials=300, pts=64):
    """exact rationals: |g_k| <= m_k / 2^S (k != kd), Re g_kd >= (T' / 2^S + 1/2^S) / R0n^kd, |xi| in [R0n / 2^R0e, 1]:
    then |sum g_k xi^k| > er / 2^S. Polar points xi = rho * (cos, sin) with rational (cos, sin) on the unit circle."""
    rnd = random.Random(seed)
    bad = 0
    for _ in range(trials):
        n = rnd.randint(1, 6)
        kd = rnd.randrange(n)
        S = rnd.randint(4, 12)
        R0e = rnd.randint(0, 6)
        R0n = rnd.randint(0, 2 ** R0e)
        m = [rnd.randint(0, 2 ** S) for _ in range(n)]
        er = rnd.randint(0, 2 ** S)
        T = 0
        for k in range(n):
            if k < kd:
                T += m[k] * R0n ** k * (2 ** R0e) ** (kd - k)
            elif k > kd:
                T += m[k] * R0n ** kd
        T += er * (2 ** R0e) ** kd
        if R0n ** kd == 0:
            continue
        ckd = Fraction(T + 1, 2 ** S) / R0n ** kd
        for _p in range(pts):
            a = rnd.randint(-50, 50)
            b = rnd.randint(-50, 50)
            if a == 0 and b == 0:
                a = 1
            cs = Fraction(a * a - b * b, a * a + b * b)
            sn = Fraction(2 * a * b, a * a + b * b)
            lo = Fraction(R0n, 2 ** R0e)
            rho = lo + (1 - lo) * Fraction(rnd.randint(0, 64), 64)
            xi = (rho * cs, rho * sn)

            def cmul(u, v):
                return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
            tot = (Fraction(0), Fraction(0))
            p = (Fraction(1), Fraction(0))
            for k in range(n):
                if k == kd:
                    g = (ckd, Fraction(0))
                else:
                    # worst-case direction: |g_k| = m_k / 2^S, phase chosen against c_kd xi^kd
                    g = (Fraction(-m[k], 2 ** S), Fraction(0))
                gp = cmul(g, p)
                tot = (tot[0] + gp[0], tot[1] + gp[1])
                p = cmul(p, xi)
            nrm2 = tot[0] ** 2 + tot[1] ** 2
            if not nrm2 > Fraction(er, 2 ** S) ** 2:
                bad += 1
    return bad


def selftest():
    I, models = _engine_models()
    for i, G in enumerate(models):
        t2 = gannT(I, G, 2, 1, 0)
        te = X.gexclT(I, G)
        a = excl_ann_testG(I, G, 2, 1, 0)
        b = X.excl_testG(I, G)
        print('engine model %d: len %d er %d gannT(2,1,0) == gexclT %s test == excl_testG %s (%s)'
              % (i, len(G.cs), G.er, t2 == te, a == b, a))
        for kd, R0n, R0e in ((2, 1, 1), (2, 3, 2), (0, 0, 0), (1, 1, 1)):
            print('   kd %d R0 %d/2^%d: T %d test %s' % (kd, R0n, R0e, gannT(I, G, kd, R0n, R0e),
                                                   excl_ann_testG(I, G, kd, R0n, R0e)))
    print('rational spot check: bad', _rational_spot())


if __name__ == '__main__':
    selftest()
