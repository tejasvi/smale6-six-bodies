"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import random
import cmath

CLSK = {'Mix1': 0, 'Mx2': 1, 'Mix2': 1, 'Mix3': 2}
COLLK = {'Mix1': 1, 'Mx2': 0, 'Mix2': 0, 'Mix3': 2}

def _iv(t):
    return [int(z.replace('p', '').replace('m', '-')) for z in re.findall(r'[pm]\d+', t)] if t else [0] * 6

def chart_fe(K, EP, EQ, E2):

    def f(X, p):
        m, c, T = p
        U = [('m', m, '+'), ('T', T, '+'), ('two', 2, '+')]
        own = [({'T': EP[j], 'm': EQ[j], 'two': E2[j]}, X[j]) for j in range(6)]
        return dict(U=U, u=({'m': 12, 'T': 12}, 1), C=({}, c), t=({'T': 18}, 1), own=own)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < p2']
    return f

def _pw(x, n):

    assert n >= 0
    if n == 0:
        return 1
    r = x
    for _ in range(n - 1):
        r = r * x
    return r

def _fac(terms, P):

    keys = sorted({k for _, e in terms for k in e})
    mins = {k: min(e.get(k, 0) for _, e in terms) for k in keys}
    tot = None
    for v, e in terms:
        z = v
        for k in keys:
            d = e.get(k, 0) - mins[k]
            if d:
                z = z * (2.0 ** d if k == 'two' else _pw(P[k], d))
        tot = z if tot is None else tot + z
    return {k: m for k, m in mins.items() if m}, tot

def _add(*ds):
    r = {}
    for d in ds:
        for k, v in d.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}

def _coll_spec(K, X, P, ue, it_v, tE, tF, uexp, rt, U0, neg=False):

    pl, mi = 1 + it_v, 1 - it_v
    q = pl if K == 2 else mi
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
    nrt = {k: -v for k, v in rt.items()}
    sg = -1 if neg else 1
    own = [(za, 1), (z, sg), (_add(z, {'C': -1, 'qk': -1}, pe, fu), (pv * fv) * -1),
           (_add(z, ue[3], nrt), X[3] * sg), (_add(z, ue[5], nrt), X[5] * sg), (_add(z, ue[4], nrt), X[4] * sg)]
    U = U0 + [('C', P['C'], '+'), ('a0', X[0], 'c'), ('e1', ev, 'c'), ('qk', q, 'c')]
    e2u, e2v = _fac([(2, {}), (tE[1], tE[0])], P)
    f2u, f2v = _fac([(2, {}), (tF[1], tF[0])], P)
    col = ((_add(tE[0], e2u), tE[1] * e2v), (_add(tF[0], f2u), tF[1] * f2v), (fu, fv))
    ex = dict(e1l=(_add({'e1': 1}, eu), 1), i1l=(_add({'e1': -1}, {k: -v for k, v in eu.items()}), 1))
    return own, U, col, ex

def chart_coe(K, EX, E2):

    def f(X, p):
        s, c, x = p
        P = {'s': s, 'C': c, 'x': x}
        ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
        it_v = (x * 1j) * _pw(s, 18)
        tE = ({'x': 1, 's': 18 + EX[1], 'two': E2[1]}, X[1])
        tF = ({'x': 1, 's': 18 + EX[2], 'two': E2[2]}, X[2])
        own, U, col, ex = _coll_spec(K, X, P, ue, it_v, tE, tF, {'s': 12}, {'rt': 1, 's': 9}, [('s', s, '+'), ('x', x, '+'), ('two', 2, '+'), ('rt', None, '+')])
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({'s': 18}, x), own=own, q=({'qk': 1}, 1), col=col, **ex)
    assert min(18 + EX[1], 18 + EX[2]) >= 0
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    return f

def chart_cfe(K, EP, EQ, E2):

    def f(X, p):
        m, c, T = p
        P = {'m': m, 'T': T, 'C': c}
        ue = [{'T': EP[j], 'm': EQ[j], 'two': E2[j]} for j in range(6)]
        it_v = 1j * _pw(T, 18)
        tE = ({'T': 18 + EP[1], 'm': EQ[1], 'two': E2[1]}, X[1])
        tF = ({'T': 18 + EP[2], 'm': EQ[2], 'two': E2[2]}, X[2])
        own, U, col, ex = _coll_spec(K, X, P, ue, it_v, tE, tF, {'m': 12, 'T': 12}, {'T': 9}, [('m', m, '+'), ('T', T, '+'), ('two', 2, '+')])
        return dict(U=U, u=({'m': 12, 'T': 12}, 1), C=({'C': 1}, 1), t=({'T': 18}, 1), own=own, q=({'qk': 1}, 1), col=col, **ex)
    assert min(18 + EP[1], 18 + EP[2], EQ[1], EQ[2]) >= 0
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    return f

def chart_famr(K, E2):

    def f(X, p):
        z, C, t = p
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        c, w0, w1 = {2: (pl, mi, mi), 1: (mi, pl, mi), 0: (mi, mi, pl)}[K]
        qe, qv = _fac([(w0, {'C': 3, 'z': 3}), (w1 * X[0], {'two': E2[0]})], {'z': z, 'C': C})
        U = [('z', z, '+'), ('C', C, '+'), ('two', 2, '+'), ('al', X[0], 'c'), ('ph', X[1], 'c'), ('eps', X[2], 'c'), ('qk', c, 'c')]
        own = [({'C': 1, 'z': 1, 'al': -1, 'two': -E2[0]}, 1),
               (_add({'al': -1, 'C': -1, 'ph': -1, 'eps': -1}, {'two': -(E2[0] + E2[1] + E2[2])}), 1),
               (_add(qe, {'C': -2, 'qk': -1, 'al': -1, 'eps': -1}, {'two': -(E2[0] + E2[2])}), qv * -1),
               (_add({'C': 1, 'z': 1, 'al': -1}, {'two': E2[3] - E2[0]}), X[3]),
               (_add({'two': E2[5]}), X[5]),
               (_add({'z': 1, 'al': -1, 'eps': -1}, {'two': E2[4] - E2[0] - E2[2]}), X[4])]
        return dict(U=U, u=({'C': 2, 'z': 2}, 1), C=({'C': 1}, 1), t=({}, t), own=own, q=({'qk': 1}, 1))
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < p1']
    return f

def chart_cmt(K, EX, E2):

    def f(X, p):
        s, c, t = p
        P = {'s': s, 'C': c}
        ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
        it_v = t * 1j
        tE = ({'s': EX[1], 'two': E2[1]}, X[1])
        tF = ({'s': EX[2], 'two': E2[2]}, X[2])
        own, U, col, ex = _coll_spec(K, X, P, ue, it_v, tE, tF, {'s': 12}, {}, [('s', s, '+'), ('two', 2, '+')], neg=True)
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({}, t), own=own, q=({'qk': 1}, 1), col=col, **ex)
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < p1']
    return f

def spec_fbm(chart):

    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)FE((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_fe(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)), _iv(m.group(4)))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CFE((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_cfe(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)), _iv(m.group(4)))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMTE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_cmt(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)FAMR(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_famr(CLSK[m.group(1)], _iv(m.group(2)))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)COE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_coe(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)))
    return None

def _val(Uv, ent):
    e, v = ent
    z = v
    for k, n in e.items():
        z = z * (Uv[k] ** n)
    return z

def _direct(kind, K, A, B, E2, X, p):

    if kind == 'CMT':
        s_, c, t = p
        a, G, Hh, d12, d13, d23 = [X[j] * s_ ** A[j] * 2.0 ** E2[j] for j in range(6)]
        u = s_ ** 12
        it = 1j * t
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        Ps = mi * (a + u) if K == 2 else a * mi + u * pl if K == 1 else a * pl + u * mi
        e = -a * (1 + G)
        d35 = (Ps / (c * q)) * (1 + Hh)
        own = [1 / a, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e]
        return u, c, t, own, (q, (G * (2 + G), Hh * (2 + Hh), 1 + Hh))
    if kind == 'FAMR':
        z, C, t = p
        al, ph, eps, y12, y13, y23 = [X[j] * 2.0 ** E2[j] for j in range(6)]
        it = 1j * t
        pl, mi = 1 + it, 1 - it
        c, w0, w1 = {2: (pl, mi, mi), 1: (mi, pl, mi), 0: (mi, mi, pl)}[K]
        v = C * z
        a2 = al / v
        e1 = C * v * ph * eps
        e = a2 * e1
        f_ = v * ph
        Q = v ** 3 * w0 + w1 * al
        a3s = -(Q / v) / (C * c)
        d35 = f_ * a3s
        d12, d13, d23 = e1 * y12, f_ * y13, e * y23
        return v * v, C, t, [1 / a2, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e], (c, None)
    if kind == 'FE':
        m, c, T = p
        own = [X[j] * T ** A[j] * m ** B[j] * 2.0 ** E2[j] for j in range(6)]
        return (m * T) ** 12, c, T ** 18, own, None
    if kind == 'COE':
        s, c, x = p
        u, t = s ** 12, x * s ** 18
        Y = [X[j] * s ** A[j] * 2.0 ** E2[j] for j in range(6)]
    else:
        m, c, T = p
        u, t = (m * T) ** 12, T ** 18
        Y = [X[j] * T ** A[j] * m ** B[j] * 2.0 ** E2[j] for j in range(6)]
    a, E, F, D12, D13, D23 = Y
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    q = pl if K == 2 else mi
    Ps = mi * (a + u) if K == 2 else a * mi + u * pl if K == 1 else a * pl + u * mi
    e = a * (1 + t * E)
    d35 = -Ps / (c * q) * (1 + t * F)
    rt = cmath.sqrt(t)
    d12, d13, d23 = D12 / rt, D13 / rt, D23 / rt
    own = [1 / a, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e]
    col = (t * E * (2 + t * E), t * F * (2 + t * F), 1 + t * F)
    return u, c, t, own, (q, col)

def selfcheck(charts, n=40):
    random.seed(23)
    worst_all = 0.0
    for ch in charts:
        sp = spec_fbm(ch)
        kind = 'CMT' if 'CMT' in ch else 'FAMR' if 'FAMR' in ch else 'CFE' if 'CFE' in ch else 'COE' if 'COE' in ch else 'FE'
        if kind == 'CMT':
            m_ = re.search(r'CMTE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', ch)
            A, B, E2 = _iv(m_.group(1)), None, _iv(m_.group(2))
        elif kind == 'FAMR':
            m_ = re.search(r'FAMR(?:T((?:[pm]\d+){6}))?$', ch)
            A, B, E2 = None, None, _iv(m_.group(1))
        elif kind == 'COE':
            m_ = re.search(r'COE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', ch)
            A, B, E2 = _iv(m_.group(1)), None, _iv(m_.group(2))
        else:
            m_ = re.search(r'FE((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', ch)
            A, B, E2 = _iv(m_.group(1)), _iv(m_.group(2)), _iv(m_.group(3))
        worst = 0.0
        for _ in range(n):
            if kind == 'CMT':
                p = (random.uniform(.05, .78), random.uniform(.04, .9), random.uniform(0, .012))
            elif kind == 'FAMR':
                p = (random.uniform(.05, 2.), random.uniform(.04, .9), random.uniform(0, .012))
            elif kind == 'COE':
                p = (random.uniform(.05, .78), random.uniform(.04, .9), random.uniform(.01, 257))
            else:
                p = (random.uniform(.05, .7347), random.uniform(.04, .9), random.uniform(.05, .78))
            X = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
            d = sp(X, p)
            Uv = {k: v for k, v, _ in d['U']}
            if 'rt' in Uv:
                Uv['rt'] = p[2] ** .5
            u, C, t, own, extra = _direct(kind, sp.K, A, B, E2, X, p)
            got = [_val(Uv, d['u']), _val(Uv, d['C']), _val(Uv, d['t'])] + [_val(Uv, z) for z in d['own']]
            want = [u, C, t] + own
            if extra is not None:
                got += [_val(Uv, d['q'])] + ([_val(Uv, z) for z in d['col']] if extra[1] is not None else [])
                want += [extra[0]] + (list(extra[1]) if extra[1] is not None else [])
            for g, w in zip(got, want):
                worst = max(worst, abs(g - w) / max(abs(w), 1e-300))
        worst_all = max(worst_all, worst)
        print('%-64s K %d worst relative difference %.2e over %d points' % (ch, sp.K, worst, n))
    print('ALL worst %.2e' % worst_all)
    return worst_all

FBM19 = ['ChartMC24Mix3CFEm6p0p12p0m6m6Qm6p0p12p0m6m6Tp0m1m1p0p0p0', 'ChartMC24Mix3CFEm6p12p0m6p0m6Qm6p12p0m6p0m6Tp0m6m1p2p0p0',
         'ChartMC24Mix3CFEp12p0p0p12p12p12Qp12p0p0p12p12p12Tp0m7m11p3p3p1', 'ChartMC24Mix3CFEp12p0p0p12p12p4Qp12p0p0p12p12p4Tp0m7m7p3p1p3',
         'ChartMC24Mix3COEm6p0p12p0m6m6Tp0m1m1p0p0p0', 'ChartMC24Mix3COEm6p12p0m6p0m6Tp0m6m1p2p0p0', 'ChartMC24Mix3COEp12p0p0p12p12p12Tp0m7m11p3p3p1',
         'ChartMC24Mix3COEp12p0p0p12p12p4Tp0m7m7p3p1p3', 'ChartMC24Mix3FEm12m12p0p0m8p0Qm12m12p0p0m8p0Tp0p0m2p0p0m2',
         'ChartMC24Mix3FEm12m12p0p0m8p0Qm12m12p0p0m8p0Tp0p0m2p3p3p1', 'ChartMC24Mix3FEm12m12p0p0p0p0Qm12m12p0p0p0p0Tp0p0m2p0m2p0',
         'ChartMC24Mix3FEm12m12p0p0p0p0Qm12m12p0p0p0p0Tp0p0m2p0m3p0', 'ChartMC24Mix3FEm12m12p0p0p0p0Qm12m12p0p0p0p0Tp0p0m2p3p1p3',
         'ChartMC24Mix3FEm12m12p0p0p0p0Qm12m12p0p0p0p0Tp0p2p2p0m2p0', 'ChartMC24Mix3FEm12p12p0p24p0p24Qm12p12p0p24p0p24Tp0m6p0m6m2m8',
         'ChartMC24Mix3FEp6p0p0p6p0p6Qp6p0p0p6p0p6Tp0p4p8p0p0p4', 'ChartMC24Mix3FEp6p0p18p6p18p24Qp6p0p18p6p18p24Tp0p0m4p0m8m8',
         'ChartMC24Mix3FEp6p6p0p0p0p6Qp6p6p0p0p0p6Tp0p0p4p2p0p0', 'ChartMC24Mix3FEp6p6p0p6p0p0Qp6p6p0p6p0p0Tp0p0p4p0p0p0']

FAMR_CHARTS = ['ChartMC24Mix3FAMRTp0p0p0p0p0p0', 'ChartMC24Mix1FAMRTp0m1p2p0p0p0', 'ChartMC24Mx2FAMRTp0p0m3p1p0p2']
CMT_CHARTS = ['ChartMC24Mx2CMTEm6p18p30m9m15m15Tp0m1m1p0p0p0', 'ChartMC24Mx2CMTEm6p30p18m15m9m15Tp0m4m1p2p0p0', 'ChartMC24Mix3CMTEm6p18p30m9m15m15Tp0m1m1p0p0p0']

if __name__ == '__main__':
    import sys
    selfcheck(FBM19 + FAMR_CHARTS + CMT_CHARTS, int(sys.argv[1]) if len(sys.argv) > 1 else 40)

def spec(chart):

    return spec_fbm(chart)
