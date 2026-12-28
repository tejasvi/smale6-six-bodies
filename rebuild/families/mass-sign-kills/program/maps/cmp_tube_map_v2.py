"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

_TAGS = ('M1KA1', 'M1KB1', 'M3KA1m2', 'M3KB1m2', 'M1KA', 'M1KB', 'M3KA3', 'M3KB3', 'M2KA1m2', 'M2KB1m2', 'M2KA', 'M2KB')
_RX = re.compile(r'ChartSNCK(M1KA1|M1KB1|M3KA1m2|M3KB1m2|M3KA3|M3KB3|M1KA|M1KB|M2KA1m2|M2KB1m2|M2KA|M2KB)(?:V1)?$')
_N7 = ('M1KA', 'M1KB', 'M3KA3', 'M3KB3', 'M2KA', 'M2KB')

def _add(*ds):
    r = {}
    for d in ds:
        for k, v in d.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}

def _neg(d):
    return {k: -v for k, v in d.items()}

def _parts(tag, X, s, tc, pl, mi, P):

    st6 = {'s': -6, 'tc': -6}
    s18tc18 = P(s, 18) * P(tc, 18)
    cl = tag[1]
    if tag not in _N7:
        if cl == '1':
            Ps = (st6, X[0] * mi + s18tc18 * pl)
        elif cl == '2':
            Ps = (st6, X[0] * pl + s18tc18 * mi)
        else:
            Ps = (st6, mi * (X[0] + s18tc18))
        if tag == 'M1KA1':
            E, F, Z3, Z4, Z5 = s18tc18 * X[1], P(s, 30) * P(tc, 30) * X[2], ({'s': -9, 'tc': -9}, X[3]), ({'s': -15, 'tc': -15}, X[4]), ({'s': -15, 'tc': -15}, X[5])
        elif tag == 'M1KB1':
            E, F, Z3, Z4, Z5 = P(s, 30) * P(tc, 46) * X[1], s18tc18 * X[2], ({'s': -15, 'tc': -23}, X[3]), ({'s': -9, 'tc': -9}, X[4]), ({'s': -15, 'tc': -15}, X[5])
        elif tag in ('M3KA1m2', 'M2KA1m2'):
            E, F, Z3, Z4, Z5 = P(s, 12) * P(tc, 28) * X[1], X[2], ({'s': -6, 'tc': -14}, X[3]), ({}, X[4]), ({'s': -6, 'tc': -6}, X[5])
        else:
            E, F, Z3, Z4, Z5 = X[1], P(s, 12) * P(tc, 12) * X[2], ({}, X[3]), ({'s': -6, 'tc': -6}, X[4]), ({'s': -6, 'tc': -6}, X[5])
        return st6, X[0], E, F, Z3, Z4, Z5, Ps
    Ea = {'s': 12, 'tc': 12, ('pl' if cl == '2' else 'mi'): -1}
    A = P(tc, 18) * X[0] - (pl if cl == '1' else mi)
    Ps = ({'s': 12, 'tc': 30}, X[0])
    if tag in ('M1KA', 'M2KA'):
        E, F, Z3, Z4, Z5 = X[1] + P(tc, 18) * X[2], P(tc, 12) * X[3], ({'s': 12, 'tc': 12}, X[4]), ({'s': 12, 'tc': 12}, X[5]), ({'s': 12, 'tc': 18}, X[6])
    elif tag in ('M1KB', 'M2KB'):
        E, F = X[1] + P(s, 16) * P(tc, 46) * X[2], X[1] + P(s, 16) * P(tc, 28) * X[3]
        Z3, Z4, Z5 = ({'s': 12, 'tc': 12}, X[4]), ({'s': 12, 'tc': 18}, X[5]), ({'s': 4, 'tc': 4}, X[6])
    elif tag == 'M3KA3':
        E, F, Z3, Z4, Z5 = P(tc, 18) * X[1] + P(tc, 36) * X[2], P(tc, 30) * X[3], ({'s': 12, 'tc': 3}, X[4]), ({'s': 12, 'tc': 3}, X[5]), ({'s': 12, 'tc': 9}, X[6])
    else:
        E, F = P(tc, 18) * X[1] + P(s, 16) * P(tc, 64) * X[2], P(tc, 18) * X[1] + P(s, 16) * P(tc, 46) * X[3]
        Z3, Z4, Z5 = ({'s': 12, 'tc': 3}, X[4]), ({'s': 12, 'tc': 9}, X[5]), ({'s': 4, 'tc': -5}, X[6])
    return Ea, A, E, F, Z3, Z4, Z5, Ps

def chart_cmp(tag):

    assert tag in _TAGS, tag
    cl = tag[1]
    K = {'1': 1, '2': 0, '3': 2}[cl]
    n7 = tag in _N7

    def f(X, p):
        s, tc, t = p
        cache = {}

        def P(x, n):
            k = (id(x), n)
            if k not in cache:
                cache[k] = x if n == 1 else P(x, n // 2) * P(x, n - n // 2)
            return cache[k]
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        Ea, A, E, F, Z3, Z4, Z5, Ps = _parts(tag, X, s, tc, pl, mi, P)
        e1, f1 = 1 + t * E, 1 + t * F
        U = [('s', s, '+'), ('tc', tc, '+'), ('t', t, '+'), ('rt', None, '+'), ('a', A, 'c'), ('e1', e1, 'c'), ('qk', q, 'c')]
        if n7:
            U += [('pl', pl, 'c')] if cl == '2' else [('mi', mi, 'c')]
        base = _add(_neg(Ea), {'a': -1})
        dd = _add(base, {'rt': -1, 'e1': -1})
        own = [(base, 1), (_add(base, {'e1': -1}), 1), (_add(Ps[0], _neg(Ea), {'tc': -12, 'qk': -1, 'a': -1, 'e1': -1}), (Ps[1] * f1) * -1),
               (_add(Z3[0], dd), Z3[1]), (_add(Z5[0], dd), Z5[1]), (_add(Z4[0], dd), Z4[1])]
        return dict(U=U, u=({'s': 12, 'tc': 12}, 1), C=({'tc': 12}, 1), t=({'t': 1}, 1), own=own, q=({'qk': 1}, 1),
                    col=(({'t': 1}, E * (2 + t * E)), ({'t': 1}, F * (2 + t * F)), ({}, f1)))
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    if n7:
        f.n = 7
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    return f

def spec(chart):
    m = _RX.search(chart)
    return chart_cmp(m.group(1)) if m else None

def _zof(tag, y, s, tc, t):
    cl = tag[1]
    w = {'1': 1 + 1j * t, '2': 1 - 1j * t, '3': 1 - 1j * t}[cl]
    d = {'1': 1 - 1j * t, '2': 1 + 1j * t, '3': 1 - 1j * t}[cl]
    base = tag[0] + '1' + tag[2:] if cl == '2' and tag in ('M2KA', 'M2KB') else ('M3' + tag[2:] if cl == '2' else tag)
    return {'M1KA1': lambda: [y[0] / (s * tc) ** 6, (s * tc) ** 18 * y[1], (s * tc) ** 30 * y[2], y[3] / (s * tc) ** 9, y[4] / (s * tc) ** 15, y[5] / (s * tc) ** 15],
            'M1KB1': lambda: [y[0] / (s * tc) ** 6, s ** 30 * tc ** 46 * y[1], (s * tc) ** 18 * y[2], y[3] / (s ** 15 * tc ** 23), y[4] / (s * tc) ** 9, y[5] / (s * tc) ** 15],
            'M3KA1m2': lambda: [y[0] / (s * tc) ** 6, s ** 12 * tc ** 28 * y[1], y[2], y[3] / (s ** 6 * tc ** 14), y[4], y[5] / (s * tc) ** 6],
            'M3KB1m2': lambda: [y[0] / (s * tc) ** 6, y[1], (s * tc) ** 12 * y[2], y[3], y[4] / (s * tc) ** 6, y[5] / (s * tc) ** 6],
            'M1KA': lambda: [(s * tc) ** 12 * (tc ** 18 * y[0] - w) / d, y[1] + tc ** 18 * y[2], tc ** 12 * y[3], (s * tc) ** 12 * y[4], (s * tc) ** 12 * y[5], s ** 12 * tc ** 18 * y[6]],
            'M1KB': lambda: [(s * tc) ** 12 * (tc ** 18 * y[0] - w) / d, y[1] + s ** 16 * tc ** 46 * y[2], y[1] + s ** 16 * tc ** 28 * y[3], (s * tc) ** 12 * y[4], s ** 12 * tc ** 18 * y[5], s ** 4 * tc ** 4 * y[6]],
            'M3KA3': lambda: [(s * tc) ** 12 * (tc ** 18 * y[0] - w) / d, tc ** 18 * y[1] + tc ** 36 * y[2], tc ** 30 * y[3], s ** 12 * tc ** 3 * y[4], s ** 12 * tc ** 3 * y[5], s ** 12 * tc ** 9 * y[6]],
            'M3KB3': lambda: [(s * tc) ** 12 * (tc ** 18 * y[0] - w) / d, tc ** 18 * y[1] + s ** 16 * tc ** 64 * y[2], tc ** 18 * y[1] + s ** 16 * tc ** 46 * y[3], s ** 12 * tc ** 3 * y[4], s ** 12 * tc ** 9 * y[5], s ** 4 * y[6] / tc ** 5]}[base]()

def _direct(tag, y, s, tc, t):
    import mpmath as mp
    mp.mp.dps = 60
    y, s, tc, t = [mp.mpc(v) for v in y], mp.mpf(s), mp.mpf(tc), mp.mpf(t)
    z = _zof(tag, y, s, tc, t)
    r2, r3 = (s * tc) ** -12, s ** -12
    a2 = z[0]
    I = mp.mpc(0, 1)
    if tag[1] == '1':
        c, Pp = 1 - I * t, (1 + I * t) + r2 * a2 * (1 - I * t)
    elif tag[1] == '2':
        c, Pp = 1 - I * t, (1 - I * t) + r2 * a2 * (1 + I * t)
    else:
        c, Pp = 1 + I * t, (1 + r2 * a2) * (1 - I * t)
    e = a2 * (1 + t * z[1])
    d35 = -Pp / (c * r3) * (1 + t * z[2])
    rt = mp.sqrt(t)
    d12, d13, d23 = z[3] / rt, z[4] / rt, z[5] / rt
    own = [1 / a2, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e]
    col = [(1 + t * z[1]) ** 2 - 1, (1 + t * z[2]) ** 2 - 1, 1 + t * z[2]]
    return own, (1 / r2, r3 / r2, t), c, col

def selfcheck(n=40, seed=11):
    import math
    import random
    random.seed(seed)
    worst = {}
    for tag in _TAGS:
        sp = spec('ChartSNCK' + tag)
        w = 0.0
        for _ in range(n):
            s, tc, t = random.uniform(.2, 1.0), random.uniform(.2, .77), random.uniform(1e-4, .0122)
            y = [complex(random.uniform(-1, 1), random.uniform(-1, 1)) for _ in range(getattr(sp, 'n', 6))]
            c = sp(y, (s, tc, t))
            uv = {k: (v if v is not None else math.sqrt(t)) for k, v, _ in c['U']}

            def val(e, v):
                for k, a in e.items():
                    v = v * uv[k] ** a
                return v
            got = [val(*z) for z in c['own']]
            own, (u, C, tt), cq, col = _direct(tag, y, s, tc, t)
            gotx = [val(*c['u']), val(*c['C']), val(*c['t']), val(*c['q'])] + [val(*z) for z in c['col']]
            want = [u, C, tt, cq] + col
            for g, x in zip(got + gotx, own + want):
                w = max(w, abs(g - x) / max(1e-300, abs(x)))
        worst[tag] = w
        print('%-8s K %d (%s) unknowns %d  largest relative error %.2e' % (tag, sp.K, sp.cls, getattr(sp, 'n', 6), w))
    print('ALL', 'OK' if max(worst.values()) < 1e-9 else 'FAIL', 'max %.2e' % max(worst.values()))
    return worst

if __name__ == '__main__':
    selfcheck()
