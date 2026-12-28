"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import cmath
import random
import re

_CN = {'Mix1': 0, 'Mx2': 1, 'Mix3': 2}
_CAN = {0: 'mix2', 1: 'mix1', 2: 'mix3'}
_RX = re.compile(r'ChartMC24(Mix1|Mx2|Mix3)COTE((?:[pm]\d+){6})T((?:[pm]\d+){6})(?:V\d+)?$')

def _iv(code):
    return [int(z[1:]) * (-1 if z[0] == 'm' else 1) for z in re.findall(r'[pm]\d+', code)]

def chart_cot(K, EX, E2):

    cm = _CAN[K]
    EX, E2 = list(EX), list(E2)
    m1, n1 = min(0, EX[1]), min(0, E2[1])
    mF, nF = min(0, EX[2]), min(0, E2[2])
    mP, nP = min(12, EX[0]), min(0, E2[0])

    def f(X, p):
        s, c, t = p
        pw = {}

        def sp(n):
            if n == 1:
                return s
            if n not in pw:
                h = n // 2
                pw[n] = sp(h) * sp(n - h)
            return pw[n]

        def mono(n, b, v):
            assert n >= 0 and b >= 0
            one = isinstance(v, int) and v == 1
            z = (sp(n) if one else sp(n) * v) if n else v
            return z * (1 << b) if b else z

        it = t * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        e1v = mono(-m1, -n1, 1) + t * mono(EX[1] - m1, E2[1] - n1, X[1])
        e2v = mono(-m1, 1 - n1, 1) + t * mono(EX[1] - m1, E2[1] - n1, X[1])
        f1v = mono(-mF, -nF, 1) + t * mono(EX[2] - mF, E2[2] - nF, X[2])
        f2v = mono(-mF, 1 - nF, 1) + t * mono(EX[2] - mF, E2[2] - nF, X[2])
        uv, av = mono(12 - mP, -nP, 1), mono(EX[0] - mP, E2[0] - nP, X[0])
        Psv = uv * pl + av * mi if cm == 'mix1' else uv * mi + av * pl if cm == 'mix2' else (uv + av) * mi
        U = [('s', s, '+'), ('two', 2, '+'), ('t', t, '+'), ('rt', None, '+'), ('C', c, '+'), ('a', X[0], 'c'), ('e1', e1v, 'c'), ('qk', q, 'c')]
        z = {'a': -1, 'e1': -1}

        def dd(j):
            return ({**z, 'rt': -1, 's': EX[j] - EX[0] - m1, 'two': E2[j] - E2[0] - n1}, X[j])
        own = [({'a': -1, 's': -EX[0], 'two': -E2[0]}, 1),
               ({**z, 's': -EX[0] - m1, 'two': -E2[0] - n1}, 1),
               ({**z, 'C': -1, 'qk': -1, 's': mP + mF - EX[0] - m1, 'two': nP + nF - E2[0] - n1}, (Psv * f1v) * -1),
               dd(3), dd(5), dd(4)]
        col = (({'t': 1, 's': EX[1] + m1, 'two': E2[1] + n1}, X[1] * e2v),
               ({'t': 1, 's': EX[2] + mF, 'two': E2[2] + nF}, X[2] * f2v),
               ({'s': mF, 'two': nF}, f1v))
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({'t': 1}, 1), own=own, q=({'qk': 1}, 1), col=col,
                    e1l=({'e1': 1, 's': m1, 'two': n1}, 1), i1l=({'e1': -1, 's': -m1, 'two': -n1}, 1))
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    f.EX, f.E2 = EX, E2
    return f

def spec(chart):
    m = _RX.search(chart)
    if not m:
        return None
    EX, E2 = _iv(m.group(2)), _iv(m.group(3))
    if len(EX) != 6 or len(E2) != 6:
        return None
    return chart_cot(_CN[m.group(1)], EX, E2)

def cot_direct(K, EX, E2, X, p):

    s, c, t = p
    x = [X[j] * s ** EX[j] * 2.0 ** E2[j] for j in range(6)]
    a2, E, F, D12, D13, D23 = x
    u = s ** 12
    it = 1j * t
    cm = _CAN[K]
    Ps = u * (1 + it) + a2 * (1 - it) if cm == 'mix1' else u * (1 - it) + a2 * (1 + it) if cm == 'mix2' else (u + a2) * (1 - it)
    q = (1 + it) if cm == 'mix3' else (1 - it)
    a3s = -Ps / (c * q)
    e = a2 * (1 + t * E)
    d35 = a3s * (1 + t * F)
    rt = t ** .5
    d12, d13, d23 = D12 / rt, D13 / rt, D23 / rt
    return [1 / a2, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e], (u, c, t)

def dmt_point(K, KIND, E2, X, p, branch=1):

    s, c, t = p
    x = [X[j] * 2.0 ** E2[j] for j in range(6)]
    Ph, g, hk, W, xi, ee = x
    u = s ** 12
    it = 1j * t
    pl, mi = 1 + it, 1 - it
    cm = _CAN[K]
    cc, w0, w1 = dict(mix1=(mi, pl, mi), mix2=(mi, mi, pl), mix3=(pl, mi, mi))[cm]
    h = hk if KIND == 'I' else g + s ** 16 * hk
    eta = ee if KIND == 'I' else ee * s ** -8
    P = c * Ph
    a2 = u * (P - w0) / w1
    e = a2 * (1 + W * g)
    d35 = (P * u / (cc * c)) * (1 + W * h)
    d12 = branch * u / cmath.sqrt(W)
    d13, d23 = xi * d12, eta * d12
    return [1 / a2, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e], (u, c, t)

def _val(U, ent):
    e, v = ent
    z = v
    for k, n in e.items():
        z = z * U[k] ** n
    return z

def selfcheck(names=None, n=40, seed=11):
    random.seed(seed)
    names = names or ['ChartMC24Mx2COTEm6p18p30m9m15m15Tp0m1m1p0p0p0', 'ChartMC24Mx2COTEm6p30p18m15m9m15Tp0m4m1p2p0p0',
                      'ChartMC24Mx2COTEp12p0p0p12p12p12Tp0m1m3p0p0m2', 'ChartMC24Mx2COTEp12p0p0p12p12p4Tp0m1m1p0m1p0',
                      'ChartMC24Mix1COTEm6p18p30m9m15m15Tp0m1m1p0p0p0', 'ChartMC24Mix3COTEp12p0p0p12p12p12Tp0m1m3p0p0m2']
    worst = 0.0
    for nm in names:
        f = spec(nm)
        w = 0.0
        for _ in range(n):
            X = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
            p = (random.uniform(.3, .9), random.uniform(.03, .9), random.uniform(.001, .5))
            d = f(X, p)
            U = {k: (v if v is not None else p[2] ** .5) for k, v, _ in d['U']}
            got = [_val(U, z) for z in d['own']]
            want, (u, C, t) = cot_direct(f.K, f.EX, f.E2, X, p)
            for g_, w_ in list(zip(got, want)) + [(_val(U, d['u']), u), (_val(U, d['C']), C), (_val(U, d['t']), t)]:
                w = max(w, abs(g_ - w_) / max(1e-300, abs(w_)))
            tE = p[2] * X[1] * p[0] ** f.EX[1] * 2.0 ** f.E2[1]
            tF = p[2] * X[2] * p[0] ** f.EX[2] * 2.0 ** f.E2[2]
            e1, f1 = 1 + tE, 1 + tF
            for g_, w_ in ((_val(U, d['col'][0]), tE * (2 + tE)), (_val(U, d['col'][1]), tF * (2 + tF)), (_val(U, d['col'][2]), f1),
                           (_val(U, d['e1l']), e1), (_val(U, d['i1l']), 1 / e1), (_val(U, d['q']), (1 + 1j * p[2]) if f.K == 2 else (1 - 1j * p[2]))):
                w = max(w, abs(g_ - w_) / max(1e-300, abs(w_)))
        print('%-52s class %s K %d  largest relative error %.1e (%d points)' % (nm, f.cls, f.K, w, n))
        worst = max(worst, w)
    print('worst', '%.1e' % worst)
    return worst

if __name__ == '__main__':
    selfcheck()
