#!/usr/bin/env python3
""
import json
import math
import sys
from fractions import Fraction as F

SC = 1208925819614629174706176


def fl(a, b):
    return a // b


def ce(a, b):
    return -((-a) // b)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[1], -a[0])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def mul(a, b):
    p = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (fl(min(p), SC), ce(max(p), SC))


def cadd(z, w):
    return (add(z[0], w[0]), add(z[1], w[1]))


def csub(z, w):
    return (sub(z[0], w[0]), sub(z[1], w[1]))


def cmul(z, w):
    return (sub(mul(z[0], w[0]), mul(z[1], w[1])), add(mul(z[0], w[1]), mul(z[1], w[0])))


def cconj(z):
    return (z[0], neg(z[1]))


def rect(r):
    cr, ci, e, rr, ri, f = (int(x) for x in r)
    c1, c2, r1, r2 = F(cr, 2 ** e), F(ci, 2 ** e), F(rr, 2 ** f), F(ri, 2 ** f)
    return ((math.floor((c1 - r1) * SC), math.ceil((c1 + r1) * SC)), (math.floor((c2 - r2) * SC), math.ceil((c2 + r2) * SC)))


def cube(e):
    return cmul(cmul(e, e), e)


def jW(BN, BD, M5, Ah, T, X):
    D = cmul(cube(BD), cmul(cmul(M5, M5), cmul(M5, M5)))
    return cadd(cmul(cmul(cube(T), cube(T)), cmul(cube(BN), cconj(D))), cmul(cube(X), cmul(cmul(D, cconj(D)), cube(Ah))))


def jQ(M5, T, X, Z, Y, N):
    return cadd(csub(cmul(cmul(cmul(cmul(Z, M5), M5), X), X), cmul(cmul(cmul(cmul(T, T), Y), M5), X)),
                cmul(cmul(cmul(cmul(T, T), T), T), N))


def chkJ(lits, tlo, thi, mlo, mhi):
    BN, BD, M5, Ah, Z, Y, N = (rect(lits[k]) for k in ('BN', 'BD', 'M5', 'Ah', 'Z', 'Y11', 'N10'))
    T = ((tlo, thi), (0, 0))
    W1 = jW(BN, BD, M5, Ah, T, ((mlo, mlo), (0, 0)))
    W2 = jW(BN, BD, M5, Ah, T, ((mhi, mhi), (0, 0)))
    Q = jQ(M5, T, ((mlo, mhi), (0, 0)), Z, Y, N)
    sg = (W1[1][1] < 0 and 0 < W2[1][0]) or (0 < W1[1][0] and W2[1][1] < 0)
    qx = mhi <= 0 or Q[0][0] > 0 or Q[0][1] < 0 or Q[1][0] > 0 or Q[1][1] < 0
    return (mlo < mhi and sg and qx), dict(sign=sg, qexcl=qx)


def cval(r):
    cr, ci, e = int(r[0]), int(r[1]), int(r[2])
    return complex(cr / 2 ** e, ci / 2 ** e)


def centre_mA(lits, tlo, thi):
    """float m_A = cbrt(-Im Z_A / Im a3) at the literal centres (signed cube root)"""
    bn, bd, m5, ah = (cval(lits[k]) for k in ('BN', 'BD', 'M5', 'Ah'))
    t = (tlo + thi) / 2 / SC
    ZA = (t * bn / bd) ** 3 / m5 ** 4
    a3 = (ah / t) ** 3
    if a3.imag == 0:
        return None
    c = -ZA.imag / a3.imag
    return math.copysign(abs(c) ** (1 / 3), c)


def bracket(lits, tlo, thi):
    mA = centre_mA(lits, tlo, thi)
    if mA is None or mA == 0:
        return False, None, None, {}
    for d in (0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 3e-4, 1e-4, 3e-5, 1e-5):
        lo, hi = sorted((mA * (1 - d), mA * (1 + d)))
        if mA < 0:
            hi = min(hi, 0.0)
        mlo, mhi = math.floor(lo * SC), math.ceil(hi * SC)
        ok, info = chkJ(lits, tlo, thi, mlo, mhi)
        if ok:
            return True, mlo, mhi, dict(info, delta=d, mA=mA)
    return False, None, None, dict(mA=mA)


def tint(x, up):
    q = F(x)
    return math.ceil(q * SC) if up else math.floor(q * SC)


def mode_chk(path):
    for ln in open(path):
        if not ln.strip():
            continue
        r = json.loads(ln)
        tlo = r['tlo80'] if 'tlo80' in r else tint(r['tlo'], False)
        thi = r['thi80'] if 'thi80' in r else tint(r['thi'], True)
        if 'mlo80' in r:
            ok, info = chkJ(r, tlo, thi, int(r['mlo80']), int(r['mhi80']))
            out = dict(key=r.get('key'), chkJ=ok, mlo80=int(r['mlo80']), mhi80=int(r['mhi80']), **info)
        else:
            ok, mlo, mhi, info = bracket(r, tlo, thi)
            out = dict(key=r.get('key'), chkJ=ok, mlo80=mlo, mhi80=mhi, **info)
        print(json.dumps(out))


def lit_of(z, relrad, e=80):
    """RLx around complex z (mpmath / complex) with radius relrad |z| per component (at least 1 ulp of 2^-e)"""
    import mpmath as mp
    cr = int(mp.nint(mp.re(z) * 2 ** e))
    ci = int(mp.nint(mp.im(z) * 2 ** e))
    rad = int(mp.ceil(abs(z) * relrad * 2 ** e)) + 1
    return [cr, ci, e, rad, rad, e]


def mode_synth(secf, jt, prog, n, relrad):
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, here)
    import mpmath as mp
    import eblab_rhoscreen_v1 as R
    mp.mp.dps = 50
    Fm = mp.mpf
    SLABS = {-1: (Fm(11) / 50, Fm(1147) / 5000), 0: (Fm(1147) / 5000, Fm(13) / 50), 1: (Fm(13) / 50, Fm(3) / 10),
             2: (Fm(3) / 10, Fm(2) / 5), 3: (Fm(2) / 5, Fm(1) / 2), 4: (Fm(1) / 2, Fm(7) / 10), 5: (Fm(7) / 10, Fm(999) / 1000),
             6: (Fm(999) / 1000, Fm(99999) / 100000)}
    R.init(prog, 1e4)
    O = R.G['prog']['outputs']; by = R.G['by']; L = R.G['prog']['labels']
    want = []
    for ln in open(jt):
        f = ln.rstrip('\n').split('\t')
        if f[0] == 'row' or f[2][:2] == 'z0':
            continue
        want.append((int(f[0]), int(f[1]), f[2]))
    want = want[:n]
    need = set(w[0] for w in want)
    rows = {}
    for i, ln in enumerate(open(secf)):
        if i in need:
            rows[i] = json.loads(ln)
    recs = {}
    for r in rows.values():
        key = (r['record'], int(r['line']))
        if key in recs:
            continue
        with open(r['record']) as fh:
            for q, x in enumerate(fh):
                if q == int(r['line']):
                    recs[key] = json.loads(x)
                    break
    for idx, k, b in want:
        row = rows[idx]
        rec = recs[(row['record'], int(row['line']))]
        pc = [mp.mpf(int(rec['pc'][0])), mp.mpf(int(rec['pc'][1]))]
        h = [mp.mpf(int(rec['h'][0])), mp.mpf(int(rec['h'][1]))]
        uc = [(mp.mpf(int(row['ubox'][0][q])) - pc[q]) / h[q] for q in (0, 1)]
        sg = int(row['sigma'])
        slo, shi = SLABS[k]
        s = (slo + shi) / 2
        t = 1 / s
        t80 = int(mp.nint(t * SC))
        tq = mp.mpf(t80) / SC
        v = dict(R.run(R.G['base'], R.base_inputs(rec, sg, uc[0], uc[1])))
        v[L['t']] = mp.mpc(tq); v[L['I']] = mp.mpc(0, 1); v[L['W']] = R.W3
        v[L['AhW']] = mp.sqrt((1 + tq * tq) * (tq * tq + R.W3)); v[L['AhWb']] = mp.sqrt((1 + tq * tq) * (tq * tq + mp.conj(R.W3)))
        R.run(R.G['tail'], v)
        sa = 1 if b[2] == 'p' else -1
        Ah = sa * {'z1': v[L['AhW']], 'z2': v[L['AhWb']]}[b[:2]]
        lits = dict(BN=lit_of(v[by[b[:3] + '_BN']], relrad), BD=lit_of(v[O['BD_' + b]], relrad), M5=lit_of(v[54], relrad),
                    Ah=lit_of(Ah, relrad), Z=lit_of(v[O['Z_' + b]], relrad), Y11=lit_of(v[O['Y11_' + b]], relrad),
                    N10=lit_of(v[O['N10_' + b]], relrad))
        ok, mlo, mhi, info = bracket(lits, t80, t80)
        print(json.dumps(dict(key='%d/%d/%s' % (idx, k, b), tlo80=t80, thi80=t80, mlo80=mlo, mhi80=mhi, chkJ=ok, info=info,
                              **lits)))


if __name__ == '__main__':
    if sys.argv[1] == 'chk':
        mode_chk(sys.argv[2])
    else:
        mode_synth(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), float(sys.argv[6]))
