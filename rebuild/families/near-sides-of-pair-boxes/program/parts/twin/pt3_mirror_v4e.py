


import math, sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pt3_mirror_v1 as M

KEYS = ('bF', 'V3F', 'V4F', 'T0F', 'T1F', 'T2F', 'T3F', 'RF')


def ltMo(E, p, m):
    0
    if not M.nnQ(E, m[0], m[1], m[2], p):
        return False, 0.0
    t = M.topQ(E, m[0], m[1], m[2], p)
    return t < m[3], (float(m[3] / t) if t > 0 else float('inf'))


def parts(I, X):
    b, V3, V4, T0, T1, T2, T3, R, x2 = (I[k] for k in KEYS + ('x4',))
    up, lo, mul, pw, mo = (lambda f: M.upA(f['g'])), (lambda f: M.lowA(f['g'])), M.mul, M.mpow, M.mo
    pB = [pw(mo(b, up(b)), 3), mul(mul(mo(V4, up(V4)), X), pw(x2, 3))]
    mB = mul(mo(V3, lo(V3)), pw(x2, 3))
    pD = [mul(mo(T1, up(T1)), x2), mul(mo(T2, up(T2)), pw(x2, 2)), mul(mo(T3, up(T3)), pw(x2, 3))]
    mD = mo(T0, lo(T0))
    qW = (T3['i'] + 3 * b['i'] - V4['i'], T3['j'] + 3 * b['j'] - V4['j'], T3['k'] + 3 * b['k'] - V4['k'], up(T3) * up(b) ** 3 / lo(V4))
    pW = [mul(mo(T0, up(T0)), X), mul(mo(T1, up(T1)), pw(X, 2)), qW]
    mW = mul(mo(R, lo(R)), pw(X, 3))
    return (pB, mB), (pD, mD), (pW, mW)


def chkE(I, X):
    if not (I['x4'][3] > 0 and X[3] > 0 and M.lowA(I['V4F']['g']) > 0):
        return False, (0.0, 0.0, 0.0)
    r = [ltMo(I['E'], p, m) for p, m in parts(I, X)]
    return all(z[0] for z in r), tuple(z[1] for z in r)


def choose(J, grid=(1 / 2, 1 / 4, 3 / 4, 1 / 8, 7 / 8, 1 / 16, 1 / 32)):
    0
    E, F = J['E'], J['forms']
    I = dict(E=E, **{k: F[k] for k in KEYS})
    if min(M.lowA(F[k]['g']) for k in ('V3F', 'V4F', 'T0F', 'RF')) <= 0:
        bad = [k for k in ('V3F', 'V4F', 'T0F', 'RF') if M.lowA(F[k]['g']) <= 0]
        return dict(ok=False, why='no lower bound: ' + ' '.join(bad), marg=(0, 0, 0))
    sc = [math.sqrt(E['l%d' % q] * E['h%d' % q]) / 2 ** 30 for q in (1, 2, 3)]
    mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]
    b, V3, V4 = F['bF'], F['V3F'], F['V4F']
    ex = lambda f: (f['i'], f['j'], f['k'])
    eX = tuple(a - c for a, c in zip(ex(V3), ex(V4)))
    e2 = tuple(round((3 * a - c) / 3) for a, c in zip(ex(b), ex(V3)))
    v3, v4, bu = M.lowA(V3['g']), M.upA(V4['g']), M.upA(b['g'])
    best = None
    for c in grid:
        X = eX + (Fr(int(float(v3 / v4) * c * 2 ** 40), 2 ** 40) if float(v3 / v4) * c > 1e-6 else v3 / v4 * Fr(c).limit_denominator(64),)
        for sl in (1.02, 1.1, 1.3, 2.0, 4.0):
            gap = float(v3) * mon(ex(V3)) - float(v4) * mon(ex(V4)) * float(X[3]) * mon(eX)
            if gap <= 0:
                continue
            x2v = (float(bu) ** 3 * mon(ex(b)) ** 3 / gap) ** (1 / 3) * sl
            q = x2v / mon(e2)
            k = math.floor(math.log2(q)) - 30
            I['x4'] = e2 + (Fr(math.ceil(q / 2.0 ** k)) * Fr(2) ** k,)
            ok, mg = chkE(I, X)
            z = min(mg)
            if ok and (best is None or z > best[0]):
                best = (z, c, sl, I['x4'], X, mg)
            if ok:
                break
    if best is None:
        return dict(ok=False, why='no cut', marg=mg)
    return dict(ok=True, marg=best[5], c=best[1], sl=best[2], x2=best[3], X=best[4], why='')
