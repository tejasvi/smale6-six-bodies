"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import random
import cmath
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _pw, _fac, _add, CLSK, _iv

def _cmw_spec(K, X, P, ue, it_v, uexp, U0):

    pl, mi = 1 + it_v, 1 - it_v
    q = pl if K == 2 else mi
    tE = (_add(ue[3], ue[1]), X[3] * X[1])
    tF = (_add(ue[3], ue[2]), X[3] * X[2])
    eu, ev = _fac([(1, {}), (tE[1], tE[0])], P)
    fu, fv = _fac([(1, {}), (tF[1], tF[0])], P)
    if K == 2:
        pe, pv = _fac([(X[0], ue[0]), (1, uexp)], P)
        pv = mi * pv
    elif K == 1:
        pe, pv = _fac([(X[0] * mi, ue[0]), (pl, uexp)], P)
    else:
        pe, pv = _fac([(X[0] * pl, ue[0]), (mi, uexp)], P)
    za = _add({k: -v for k, v in ue[0].items()}, {'a0': -1})
    z = _add(za, {'e1': -1}, {k: -v for k, v in eu.items()})
    own = [(za, 1), (z, -1), (_add(z, {'C': -1, 'qk': -1}, pe, fu), (pv * fv) * -1),
           (z, -1), (_add(z, ue[5]), X[5] * -1), (_add(z, ue[4]), X[4] * -1)]
    U = U0 + [('C', P['C'], '+'), ('a0', X[0], 'c'), ('e1', ev, 'c'), ('qk', q, 'c')]
    e2u, e2v = _fac([(2, {}), (tE[1], tE[0])], P)
    f2u, f2v = _fac([(2, {}), (tF[1], tF[0])], P)
    col = ((_add(tE[0], e2u), tE[1] * e2v), (_add(tF[0], f2u), tF[1] * f2v), (fu, fv))
    ex = dict(e1l=(_add({'e1': 1}, eu), 1), i1l=(_add({'e1': -1}, {k: -v for k, v in eu.items()}), 1))
    return own, U, col, ex

def chart_cmws(K, EX, E2):
    def f(X, p):
        s, c, x = p
        P = {'s': s, 'C': c}
        ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
        it_v = (x * 1j) * _pw(s, 18)
        own, U, col, ex = _cmw_spec(K, X, P, ue, it_v, {'s': 12}, [('s', s, '+'), ('two', 2, '+')])
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({'s': 18}, x), own=own, q=({'qk': 1}, 1), col=col, **ex)
    f.K, f.cls, f.coll, f.even, f.wi = K, ('mix1', 'mix2', 'mix3')[K], True, True, 3
    f.GG = ['0 < p0', '0 < p1']
    return f

def chart_cmwm(K, EP, EQ, E2):
    def f(X, p):
        m, c, T = p
        P = {'m': m, 'T': T, 'C': c}
        ue = [{'T': EP[j], 'm': EQ[j], 'two': E2[j]} for j in range(6)]
        it_v = 1j * _pw(T, 18)
        own, U, col, ex = _cmw_spec(K, X, P, ue, it_v, {'m': 12, 'T': 12}, [('m', m, '+'), ('T', T, '+'), ('two', 2, '+')])
        return dict(U=U, u=({'m': 12, 'T': 12}, 1), C=({'C': 1}, 1), t=({'T': 18}, 1), own=own, q=({'qk': 1}, 1), col=col, **ex)
    f.K, f.cls, f.coll, f.even, f.wi = K, ('mix1', 'mix2', 'mix3')[K], True, True, 3
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    return f

def spec(chart):

    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMWME((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_cmwm(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)), _iv(m.group(4)))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMWSE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_cmws(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)))
    return None

def _direct(kind, K, A, B, E2, X, p):

    if kind == 'S':
        s, c, x = p
        u, t = s ** 12, x * s ** 18
        Y = [X[j] * s ** A[j] * 2.0 ** E2[j] for j in range(6)]
    else:
        m, c, T = p
        u, t = (m * T) ** 12, T ** 18
        Y = [X[j] * T ** A[j] * m ** B[j] * 2.0 ** E2[j] for j in range(6)]
    a, g, h, W, xi, eta = Y
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    Ps = mi * (a + u) if K == 2 else a * mi + u * pl if K == 1 else a * pl + u * mi
    G, H = W * g, W * h
    e = -a * (1 + G)
    d35 = (Ps / (c * q)) * (1 + H)
    own = [1 / a, 1 / e, d35 / e, 1 / e, eta / e, xi / e]
    return u, c, t, own, (q, (G * (2 + G), H * (2 + H), 1 + H))

def _val(Uv, ent):
    e, v = ent
    z = v
    for k, n in e.items():
        z = z * (Uv[k] ** n)
    return z

def selfcheck(charts, n=40):
    random.seed(29)
    worst_all = 0.0
    for ch in charts:
        sp = spec(ch)
        if 'CMWM' in ch:
            m_ = re.search(r'CMWME((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', ch)
            kind, A, B, E2 = 'M', _iv(m_.group(1)), _iv(m_.group(2)), _iv(m_.group(3))
        else:
            m_ = re.search(r'CMWSE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', ch)
            kind, A, B, E2 = 'S', _iv(m_.group(1)), None, _iv(m_.group(2))
        worst = 0.0
        for _ in range(n):
            p = (random.uniform(.05, .78), random.uniform(.04, .9), random.uniform(.01, 257)) if kind == 'S' else (random.uniform(.05, .7347), random.uniform(.04, .9), random.uniform(.05, .78))
            X = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
            d = sp(X, p)
            Uv = {k: v for k, v, _ in d['U']}
            u, C, t, own, extra = _direct(kind, sp.K, A, B, E2, X, p)
            got = [_val(Uv, d['u']), _val(Uv, d['C']), _val(Uv, d['t'])] + [_val(Uv, z) for z in d['own']] + [_val(Uv, d['q'])] + [_val(Uv, z) for z in d['col']] + [_val(Uv, d['e1l']) * _val(Uv, d['i1l'])]
            want = [u, C, t] + own + [extra[0]] + list(extra[1]) + [1]
            for g_, w in zip(got, want):
                worst = max(worst, abs(g_ - w) / max(abs(w), 1e-300))
        worst_all = max(worst_all, worst)
        print('%-62s K %d even %s worst relative difference %.2e over %d points' % (ch, sp.K, sp.even, worst, n))
    print('ALL worst %.2e' % worst_all)
    return worst_all

CMW_CHARTS = ['ChartMC24Mix3CMWMEm6p0m12p30p6p0Qm6p0m12p12p6p0Tp0m1p2m3m2m2', 'ChartMC24Mix3CMWMEm6p0p12p18m6m6Qm6p0p12p0m6m6Tp0m1m1p0p0p0',
              'ChartMC24Mix3CMWSEm6p0m12p30p6p0Tp0m1p2m1m2m2', 'ChartMC24Mix3CMWSEm6p0p12p18m6m6Tp0m1m1p2p0p0', 'ChartMC24Mix3CMWSEm6p0p12p18m6m6Tp0m1m1p3p0p0',
              'ChartMC24Mix1CMWSEm6p0p12p18m6m6Tp0m1m1p2p0p0']

if __name__ == '__main__':
    selfcheck(CMW_CHARTS, int(sys.argv[1]) if len(sys.argv) > 1 else 40)
