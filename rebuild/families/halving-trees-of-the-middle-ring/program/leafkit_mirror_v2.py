"""Exact twin of the bounds HE1.LeafKitSV2, with a float twin."""
import os
import sys
import types
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leafkit_mirror_v1 as M  # noqa: E402
import leafkit_float_v1 as FL  # noqa: E402


def make(K, zero, one):
    Z = zero

    def qdiv(a, b):
        return a / b if b != 0 else Z

    def fmax(a, b):
        return a if a >= b else b

    def fmin2(a, b):
        return a if a <= b else b

    def mk3(B, X2, X3, T, U2, V2, U3, V3):
        R = dict(B)
        R['d3tXS'] = B['d3X'] * B['tS']
        R['x2l'], R['x2h'] = X2
        R['x3l'], R['x3h'] = X3
        R['tl'], R['th'] = T
        R['r2h'] = K.modI(K.addI(K.sqI(U2), K.sqI(V2)))[1]
        R['r3h'] = K.modI(K.addI(K.sqI(U3), K.sqI(V3)))[1]
        D2 = K.modI(K.addI(K.sqI(K.subI(U3, X3)), K.sqI(V3)))
        R['d2l'], R['d2h'] = D2
        D3 = K.modI(K.addI(K.sqI(K.subI(X2, U2)), K.sqI(V2)))
        R['d3l'], R['d3h'] = D3
        R['k2h'] = K.modI(K.addI((one, one), K.sqI(X2)))[1]
        R['k3h'] = K.modI(K.addI((one, one), K.sqI(X3)))[1]
        return R

    def lowsub(P, Q, pf, qf):
        return fmax(fmax(P[0] - Q[1] if qf else Z, Q[0] - P[1] if pf else Z), Z)

    def divLo(num, den):
        return fmax(num / den, Z) if 0 < den else Z

    def divHi(num, den):
        return qdiv(num, den)

    def fmin(p, q):
        if p[0]:
            if q[0]:
                return (True, fmin2(p[1], q[1]))
            return p
        return q

    def mbox(B):
        a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']
        af, bf, cf, df, ef = B['af'], B['bf'], B['cf'], B['df'], B['ef']
        d0S, d1S = B['d0S'], B['d1S']
        oml = K.oml
        m2lo = fmax(divLo(oml(c, cf) * B['d2l'], (e[1] + b[1]) * d0S[1]) if (ef and bf) else Z,
                    divLo(oml(d, df) * B['d2l'], (e[1] + a[1]) * d1S[1]) if (ef and af) else Z)
        m3lo = fmax(divLo(oml(b, bf) * B['d3l'], (e[1] + c[1]) * d1S[1]) if (ef and cf) else Z,
                    divLo(oml(a, af) * B['d3l'], (e[1] + d[1]) * d0S[1]) if (ef and df) else Z)
        dA = lowsub(e, b, ef, bf) * d0S[0]
        dB = lowsub(e, a, ef, af) * d1S[0]
        m2hi = fmin((bool(cf and 0 < dA), divHi((1 + c[1]) * B['d2h'], dA)),
                    (bool(df and 0 < dB), divHi((1 + d[1]) * B['d2h'], dB)))
        dC = lowsub(e, c, ef, cf) * d1S[0]
        dD = lowsub(e, d, ef, df) * d0S[0]
        m3hi = fmin(fmin((bool(bf and 0 < dC), divHi((1 + b[1]) * B['d3h'], dC)),
                         (bool(af and 0 < dD), divHi((1 + a[1]) * B['d3h'], dD))),
                    (bool(0 < B['tl']), divHi(2 * B['x2h'], B['tl'])))
        return dict(m2lo=m2lo, m3lo=m3lo, m2hi=m2hi, m3hi=m3hi)

    def kMass(m):
        return bool((m['m2hi'][0] and m['m2hi'][1] < m['m2lo']) or (m['m3hi'][0] and m['m3hi'][1] < m['m3lo']))

    def yq1(B, m=None):
        f = bool(B['cf'] and B['df'] and B['ef'] and 0 < B['x3l'])
        return (f, fmax(qdiv(B['k3h'] * (B['c'][1] + B['d'][1]), 2 * B['x3l']), B['e'][1]) ** 2)

    def yq1m(B, m):
        f = bool(B['cf'] and B['df'] and B['ef'] and m['m2hi'][0] and 0 < B['x3l'] and 0 < B['tl'])
        P = B['k3h'] * (B['c'][1] + B['d'][1])
        Q = B['th'] * B['e'][1]
        lo, hi = m['m2lo'], m['m2hi'][1]
        return (f, fmax(qdiv(P + lo * Q, 2 * B['x3l'] + lo * B['tl']), qdiv(P + hi * Q, 2 * B['x3l'] + hi * B['tl'])) ** 2)

    def yq11(B, m=None):
        f = bool(B['af'] and B['bf'] and 0 < B['BS'][0])
        return (f, qdiv(B['b'][1] * B['d0S'][1] + B['a'][1] * B['d1S'][1], B['BS'][0]) ** 2)

    def yq12(B, m=None):
        f = bool(B['cf'] and B['df'] and 0 < B['BS'][0])
        return (f, qdiv(B['d'][1] * B['d0S'][1] + B['c'][1] * B['d1S'][1], B['BS'][0]) ** 2)

    def yq5(B, m):
        h3 = m['m3hi'][1]
        den = 2 * B['x2l'] - h3 * B['th']
        f = bool(B['af'] and B['bf'] and B['ef'] and m['m3hi'][0] and 0 < den)
        return (f, qdiv(B['k2h'] * (B['a'][1] + B['b'][1]) + h3 * B['th'] * B['e'][1], den) ** 2)

    def L7(B, m):
        return (2 + m['m2lo'] + m['m3lo']) ** 2 + (m['m2lo'] * fmax(Z, B['x2l']) + m['m3lo'] * fmax(Z, B['x3l'])) ** 2

    def yq7(B, m):
        f = bool(B['af'] and B['cf'] and m['m2hi'][0] and m['m3hi'][0])
        return (f, qdiv((2 + m['m2hi'][1] * B['k2h'] * B['a'][1] + m['m3hi'][1] * B['k3h'] * B['c'][1]) ** 2, L7(B, m)))

    def yq8(B, m):
        f = bool(B['bf'] and B['df'] and m['m2hi'][0] and m['m3hi'][0])
        return (f, qdiv((2 + m['m2hi'][1] * B['k2h'] * B['b'][1] + m['m3hi'][1] * B['k3h'] * B['d'][1]) ** 2, L7(B, m)))

    def Nlo(l2, l3):
        return 1 + 2 * l2 + 2 * l3 + l2 * l3

    def QBh(B, l3, h2, h3):
        return (4 + 2 * h2 + 2 * h3 + h2 * fmax(Z, 2 * B['x2h'] - l3 * B['tl']) * B['r2h']
                + h3 * (2 * B['x3h'] + h2 * B['th']) * B['r3h'])

    def sand_ratio(B, m, yq):
        """yq QBh^3 / (64 Nlo^3); the kill holds iff the flags hold and this is < 1 (Nlo >= 1 > 0)."""
        if not (yq[0] and m['m2hi'][0] and m['m3hi'][0]):
            return None
        return yq[1] * QBh(B, m['m3lo'], m['m2hi'][1], m['m3hi'][1]) ** 3 / (64 * Nlo(m['m2lo'], m['m3lo']) ** 3)

    def sandQ(B, m, yq):
        if not (yq[0] and m['m2hi'][0] and m['m3hi'][0]):
            return False
        return yq[1] * QBh(B, m['m3lo'], m['m2hi'][1], m['m3hi'][1]) ** 3 < 64 * Nlo(m['m2lo'], m['m3lo']) ** 3

    def kScope2(B):
        oml = K.oml
        if B['ef'] and B['cf'] and 2 * (B['e'][1] + B['c'][1]) * B['d1S'][1] < oml(B['b'], B['bf']) * B['d3tXS']:
            return True
        if B['ef'] and B['df'] and 2 * (B['e'][1] + B['d'][1]) * B['d0S'][1] < oml(B['a'], B['af']) * B['d3tXS']:
            return True
        return False

    YQ = {5: yq1, 6: yq1m, 7: yq11, 8: yq12, 9: yq5, 10: yq7, 11: yq8}

    def killTag(B, m, k):
        if k == 0:
            return kScope2(B)
        if k == 1:
            return bool(K.kI(B))
        if k == 2:
            return bool(K.kPole(B))
        if k == 3:
            return bool(K.kColl(B))
        if k == 4:
            return kMass(m)
        if k in YQ:
            return sandQ(B, m, YQ[k](B, m))
        return any(killTag(B, m, j) for j in range(12))

    def b3_of(bx, chart):
        X2, X3, U2, V2, P5, P6 = bx
        T = K.subI(X3, X2)
        if chart == 'S':
            return mk3(K.bnds(bx), X2, X3, T, U2, V2, P5, P6)
        return mk3(K.bndsD(bx), X2, X3, T, U2, V2, K.addI(U2, P5), K.addI(V2, P6))

    ns = {k: v for k, v in locals().items() if callable(v)}
    ns['YQ'] = YQ
    return types.SimpleNamespace(**ns)


EX = make(M, F(0), F(1))
FLT = make(FL, 0.0, 1.0)

# cheap-first order for the tag search (moduli kills before mass box and sandwiches)
TAG_ORDER = (0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11)


def which_tag(bx, chart='S'):
    B = EX.b3_of(bx, chart)
    m = EX.mbox(B)
    for k in TAG_ORDER:
        if EX.killTag(B, m, k):
            return k
    return None


def leaf3(bx, k, chart='S'):
    B = EX.b3_of(bx, chart)
    return EX.killTag(B, EX.mbox(B), k)


def _fbox(bx):
    return tuple((float(lo), float(hi)) for lo, hi in bx)


def float_bad(bx, chart='S'):
    """min over all SV1 kill inequalities of lhs / rhs in floats (a kill needs < 1), and the float tag guess."""
    fb = _fbox(bx)
    B = FLT.b3_of(fb, chart)
    m = FLT.mbox(B)
    best, tag = FL.badness(B), None
    if best < 1:
        tag = -1
    # mass box emptiness
    for hi, lo in ((m['m2hi'], m['m2lo']), (m['m3hi'], m['m3lo'])):
        if hi[0] and lo > 0:
            r = hi[1] / lo
            if r < best:
                best, tag = r, 4
    for k in (5, 6, 7, 8, 9, 10, 11):
        r = FLT.sand_ratio(B, m, FLT.YQ[k](B, m))
        if r is not None and r < best:
            best, tag = r, k
    return best, tag
