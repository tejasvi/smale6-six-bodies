




import math, sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pt3_mirror_v1 as MI
import pt3_mirror_v4e as ME

KEYS = ME.KEYS


def qmono(I):
    T3, b, V4 = I['T3F'], I['bF'], I['V4F']
    return (T3['i'] + 3 * b['i'] - V4['i'], T3['j'] + 3 * b['j'] - V4['j'], T3['k'] + 3 * b['k'] - V4['k'], MI.upA(T3['g']) * MI.upA(b['g']) ** 3 / MI.lowA(V4['g']))


def segD(I, s):
    E = I['E']; tot = Fr(0)
    for n, k in ((1, 'T0F'), (2, 'T1F'), (3, 'RF')):
        T = I[k]; l = MI.reL(s['d'], T['g'])
        if not MI.tmOK(E, l, T['i'], T['j'], T['k'], n, s): return False
        tot += MI.tm(E, l, T['i'], T['j'], T['k'], n, s)
    q = qmono(I); l = -(abs(s['d'][0]) + abs(s['d'][1])) * q[3]
    if not MI.tbOK(E, l, q[0], q[1], q[2], 0, s['lo'], s['R']): return False
    return tot + MI.tb(E, l, q[0], q[1], q[2], 0, s['lo'], s['R']) > 0


def general(J):
    E, F = J['E'], J['forms']; I = dict(E=E, **{k: F[k] for k in KEYS})
    lo = {k: MI.lowA(F[k]['g']) for k in ('bF', 'V3F', 'V4F', 'T0F', 'RF')}
    if lo['V3F'] <= 0 or lo['V4F'] <= 0:
        return dict(ok=False, why='no lower bound: ' + ' '.join(k for k in ('V3F', 'V4F') if lo[k] <= 0), marg=(0, 0, 0))
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]
    sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]
    mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]
    ex = lambda f: (f['i'], f['j'], f['k']); val = lambda f: mon(ex(f)) * complex(f['g']['a'][0], f['g']['b'][0]) / MI.D
    b, V3, V4 = F['bF'], F['V3F'], F['V4F']; up = lambda k: MI.upA(F[k]['g'])
    eX = tuple(a - c for a, c in zip(ex(V3), ex(V4))); n3 = [3 * a - c for a, c in zip(ex(b), ex(V3))]

    def mo_of(x, e, ceil):
        q = x / mon(e); k = math.floor(math.log2(q)) - 30
        return e + (Fr((math.ceil if ceil else math.floor)(q / 2.0 ** k)) * Fr(2) ** k,)

    def chain(test, zs_of, exps, xl, xu, e, depth):
        def seg(a, c):
            xm = math.sqrt(float(a[3]) * float(c[3])) * mon(e); zs = zs_of(xm); z = sum(zs)
            if z == 0: return None
            u = z.conjugate() / abs(z); nb = max(range(len(zs)), key=lambda n: abs(zs[n])); f, p = exps[nb]
            return dict(lo=a, hi=c, isB=True, d=(round(2 ** 20 * u.real), round(2 ** 20 * u.imag)), R=(f['i'] + p * a[0], f['j'] + p * a[1], f['k'] + p * a[2]))
        def cov(a, c, k):
            s = seg(a, c)
            if s is not None and test(s): return [s]
            if k == 0: return None
            r = math.sqrt(float(a[3]) * float(c[3])); q = math.floor(math.log2(r)) - 40; m = e + (Fr(math.floor(r / 2.0 ** q)) * Fr(2) ** q,)
            x = cov(a, m, k - 1); y = cov(m, c, k - 1) if x else None
            return x + y if x and y else None
        return cov(xl, xu, depth)

    zB = lambda x: [val(F['T%dF' % n]) * x ** n for n in range(4)]; eB = [(F['T%dF' % n], n) for n in range(4)]
    zD = lambda x: [val(F['T0F']) * x, val(F['T1F']) * x ** 2, val(F['RF']) * x ** 3]; eD = [(F['T0F'], 1), (F['T1F'], 2), (F['RF'], 3)]
    nV3, nV4 = abs(val(V3)) , abs(val(V4)); relu = lambda k: float(up(k)) / (abs(complex(F[k]['g']['a'][0], F[k]['g']['b'][0])) / MI.D); rell = lambda k: float(lo[k]) / (abs(complex(F[k]['g']['a'][0], F[k]['g']['b'][0])) / MI.D)
    bu3 = (abs(val(b)) * relu('bF')) ** 3; bl3 = (abs(val(b)) * max(rell('bF'), 0)) ** 3 if lo['bF'] > 0 else 0.0
    why = []
    for c in (1 / 2, 1 / 4, 3 / 4, 1 / 8, 1 / 16, 1 / 64):
        X = eX + (Fr(int(float(lo['V3F'] / MI.upA(V4['g'])) * c * 2 ** 40), 2 ** 40) if float(lo['V3F'] / MI.upA(V4['g'])) * c > 1e-6 else Fr(float(lo['V3F'] / MI.upA(V4['g'])) * c),)
        e2 = tuple(n // 3 if z else round(n / 3) for n, z in zip(n3, z0)); gap = nV3 * rell('V3F') * (1 - c); xu = (bu3 / gap) ** (1 / 3); w1 = None; marg = (0, 0, 0)

        if lo['T0F'] > 0:
            for sl in (1.02, 2.0, 16.0):
                I['x4'] = mo_of(xu * sl, e2, True); (pB, mB), (pD, mD), (pW, mW) = ME.parts(I, X)
                a, d = ME.ltMo(E, pB, mB), ME.ltMo(E, pD, mD); marg = (a[1], d[1], 0)
                if a[0] and d[0]: w1 = ('T0', I['x4'], None, None); break
        if w1 is None and bl3 > 0:
            I['x4'] = mo_of(xu * 1.02, e2, True); (pB, mB), _, _ = ME.parts(I, X)
            if ME.ltMo(E, pB, mB)[0]:
                xl = (bl3 / (nV3 * relu('V3F') * (1 + c))) ** (1 / 3) * .98; I['x1'] = mo_of(xl, e2, False)
                pA = [MI.mul(MI.mo(V3, up('V3F')), MI.mpow(I['x1'], 3)), MI.mul(MI.mo(V4, up('V4F')), MI.mpow(I['x1'], 4))]; k = tuple(3 * z for z in ex(b))
                if MI.nnQ(E, k[0], k[1], k[2], pA) and MI.topQ(E, k[0], k[1], k[2], pA) < lo['bF'] ** 3:
                    sg = chain(lambda s: MI.segOK(I, s, True) is True, zB, eB, I['x1'], I['x4'], e2, 4)
                    if sg: w1 = ('H%d' % len(sg), I['x4'], I['x1'], sg)
        if w1 is None: why.append('w1'); continue

        if lo['RF'] > 0 and lo['T0F'] > -1:
            _, _, (pW, mW) = ME.parts(I, X); r = ME.ltMo(E, pW, mW)
            if r[0]: return dict(ok=True, way=w1[0] + '/R', c=c, x2=w1[1], x1=w1[2], segs1=w1[3], X=X, marg=(marg[0], marg[1], r[1]), why='')
        x4v = nV3 * relu('V3F') / (nV4 * rell('V4F')) * 1.03
        x4 = mo_of(x4v, eX, True); I['x4e'] = x4
        pC = [MI.mpow(MI.mo(b, up('bF')), 3), MI.mul(MI.mo(V3, up('V3F')), MI.mpow(x4, 3))]; mC = MI.mul(MI.mo(V4, lo['V4F']), MI.mpow(x4, 4))
        if ME.ltMo(E, pC, mC)[0]:
            sg = chain(lambda s: segD(I, s), zD, eD, X, x4, eX, 5)
            if sg: return dict(ok=True, way=w1[0] + '/D%d' % len(sg), c=c, x2=w1[1], x1=w1[2], segs1=w1[3], X=X, x4=x4, segsD=sg, marg=(marg[0], marg[1], 1.0), why='')
            why.append('w2 D')
        else: why.append('w2 end')
    return dict(ok=False, why='general: ' + ','.join(sorted(set(why))), marg=(0, 0, 0))
