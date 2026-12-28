"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

NARROW = ('M1DBc4v1', 'M1DBc5v1', 'M1DBHc6v1pz', 'M1DBc7v2', 'M1DBc8v1', 'M1DBc9v3z', 'M3DBc4v1z', 'M3DBc5v1', 'M3DBHc6v1pz', 'M3DBc7v2', 'M3DBc8v1', 'M3DBc9v3z')
NAMES = {'M1Smc0Sd': (0, 'c0'), 'M1Smc1aSd': (0, 'c1a'), 'M1Smc1bSd': (0, 'c1b'), 'M1Smc3Sd': (0, 'c3'), 'M1SmcE25Sdz': (0, 'e25'),
         'M2Smc0v2Sd': (1, 'c0'), 'M2Smc1av3Sd': (1, 'c1a'), 'M2Smc1bv3Sd': (1, 'c1b'), 'M2Smc3v2Sd': (1, 'c3'), 'M2Smc4v5Sdz': (1, 'e25'),
         'M2Smc5v2Sd': (1, 'c5'), 'M2Smc6v2Sd': (1, 'c6'), 'M2Smc9v2Sd': (1, 'c9'),
         'M3Smc0Sd': (2, 'c0'), 'M3Smc1aSd': (2, 'c1a'), 'M3Smc1bSd': (2, 'c1b'), 'M3SmcE25Sdz': (2, 'e25'),
         'M1DBc4v1': (0, 'Dc4'), 'M1DBc5v1': (0, 'Dc5'), 'M1DBHc6v1pz': (0, 'Dc6H'), 'M1DBc7v2': (0, 'Dc7'), 'M1DBc8v1': (0, 'Dc8'), 'M1DBc9v3z': (0, 'Dc9'), 'M3DBHc6v1pz': (2, 'Dc6H'),
         'L16mix1': (0, 'L16'), 'L16mx2': (1, 'L16'), 'L16mix3': (2, 'L16')}

def chart_side(K, kind, nar=False):
    big = kind in ('c1a', 'c1b')
    db = kind[0] == 'D'
    n = 12 if big else 4

    def f(X, p):
        a, b, s = p
        b2 = b * b
        b6 = b2 * b2 * b2
        it = b6 * 1j if nar else b6 * (s * 1j) if db else s * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        C0 = 1 - (b6 * b6 * b6 if big else s * b6 if nar else b6)
        U = [('a', a, '+'), ('b', b, '+'), ('C0', C0, '+'), ('qk', q, 'c')]
        ab = lambda i, j=None: {'a': i, 'b': i if j is None else j}
        ex = {'q': ({'qk': 1}, 1)}
        if kind == 'c0':
            own = [(ab(-4), X[0]), (ab(-4), X[1]), ({}, X[2]), ({}, X[3]), ({}, X[4]), ({}, X[5])]
        elif big:
            P = pl + mi * X[0] if K == 0 else mi + pl * X[0] if K == 1 else mi * (1 + X[0])
            a2, b2_ = a * a, b2
            c2 = a2 * b2_
            c4 = c2 * c2
            c8 = c4 * c4
            z = q * (c8 * c8 * X[2])
            own = [(ab(-12), X[0]), (ab(-12), X[1]), ({'C0': -1, 'qk': -1}, z - P if kind == 'c1a' else z + P), ({}, X[3]), (ab(-8), X[4]), ({}, X[5])]
            ex['P'] = ({}, P)
            b18 = b6 * b6 * b6
            ex['PmC'] = ({}, mi * (X[0] + b18) + s * 2j if K == 0 else pl * X[0] + mi * b18 if K == 1 else mi * X[0] + pl * b18 - s * 2j)
            ex['PpCh' if kind == 'c1a' else 'ChmP'] = ({'a': 16, 'b': 16, 'qk': 1}, X[2])
        elif kind == 'L16':
            U.insert(2, ('two', 2, '+'))
            own = [({'a': e, 'b': e, 'two': d}, X[j]) for j, (e, d) in enumerate(zip((-4, 4, 0, 8, 0, 8), (0, -2, 0, -2, 0, -2)))]
        elif db:
            a2 = a * a
            a6 = a2 * a2 * a2
            u2, m3 = ab(2), {'b': -3}
            ua = a6 * X[0]
            z = mi * (1 + ua) + s * 2j if K == 0 else mi + pl * ua if K == 1 else mi * ua + pl - s * 2j
            if nar:
                z = mi * (s + ua) + 2j if K == 0 else mi * s + pl * ua if K == 1 else mi * ua + pl * s - 2j
            ex['PmC'] = ({'b': 6}, z)
            if kind in ('Dc7', 'Dc9'):
                P = pl + mi * (b6 * ua) if K == 0 else mi + pl * (b6 * ua) if K == 1 else mi * (1 + b6 * ua)
                w = q * (b6 * X[2])
                own = [(u2, X[0]), ({} if kind == 'Dc7' else {'b': 2}, X[1]), ({'C0': -1, 'qk': -1}, w + P if kind == 'Dc7' else w - P), (u2, X[3]), ({'b': -6}, X[4]), (u2, X[5])]
                ex['ChmP' if kind == 'Dc7' else 'PpCh'] = ({'b': 6, 'qk': 1}, X[2])
                if kind == 'Dc7':
                    ex['omh'] = ({'b': 6, 'C0': -1, 'qk': -1}, (z + q * X[2]) * -1)
            elif kind == 'Dc6H':
                U.append(('Y1', X[1], 'c'))
                y = {'Y1': -1, 'a': -6, 'b': -15}
                own = [(u2, X[0]), (y, 1), (y, X[2]), (u2, X[3]), (m3, X[4]), ({'Y1': -1, 'a': -4, 'b': -13}, X[5])]
            else:
                own = {'Dc4': [(u2, X[0]), (u2, X[1]), ({}, X[2]), (m3, X[3]), (m3, X[4]), (u2, X[5])],
                       'Dc5': [(u2, X[0]), (u2, X[1]), ({}, X[2]), (u2, X[3]), (m3, X[4]), (m3, X[5])],
                       'Dc8': [(u2, X[0]), ({}, X[1]), (ab(6, 15), X[2]), (u2, X[3]), (ab(6, 12), X[4]), (ab(8, 17), X[5])]}[kind]
        elif kind == 'c3':
            own = [(ab(-4), X[0]), (ab(4), X[1]), ({}, X[2]), (ab(8), X[3]), ({}, X[4]), (ab(8), X[5])]
        elif kind == 'e25':
            a2 = a * a
            c2 = a2 * b2
            c4 = c2 * c2
            own = [(ab(-4), X[0]), (ab(4, 10), X[1] * X[3]), ({}, 1 + c4 * c4 * c4 * X[2]), (ab(8, 14), X[3]), ({}, X[4]), (ab(8, 14), X[3] * X[5])]
            ex['omh'] = (ab(12), X[2] * -1)
        else:
            u2 = ab(2)
            m3 = {'b': -3}
            own = {'c5': [(u2, X[0]), (u2, X[1]), ({}, X[2]), (m3, X[3]), (m3, X[4]), (u2, X[5])],
                   'c6': [(u2, X[0]), (u2, X[1]), ({}, X[2]), (u2, X[3]), (m3, X[4]), (m3, X[5])],
                   'c9': [(u2, X[0]), ({}, X[1]), (ab(6, 15), X[2]), (u2, X[3]), (ab(6, 12), X[4]), (ab(8, 17), X[5])]}[kind]
            if K == 1:
                a2 = a * a
                ex['PmC'] = ({'b': 6}, mi + a2 * a2 * a2 * (pl * X[0]))
        return dict(U=U, u=(ab(n), 1), C=({'C0': 1}, 1), t=({'b': 6}, 1) if nar else ({'b': 6} if db else {}, s), own=own, **ex)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - p2 * p1 ^ 6' if nar else '0 < 1 - p1 ^ %d' % (18 if big else 6)]
    return f

def chart_c10(kd, pa):

    def f(X, p):
        T, b, r = p
        b2, T2 = b * b, T * T
        b6, T4 = b2 * b2 * b2, T2 * T2
        T6 = T4 * T2
        C0 = 1 - b6
        z6 = T6
        g = T4 * (b6 * b6)
        if pa == 'B':
            r2 = r * r
            r4 = r2 * r2
            z6, g = T6 * (r4 * r2), g * r4
        t = ({'b': 6}, r) if pa == '' else ({'a': 6, 'b': 6}, r) if pa == 'A' else ({'a': 6, 'b': 6}, 1)
        it = (b6 * r if pa == '' else b6 * (T6 * r) if pa == 'A' else b6 * T6) * 1j
        pl, mi = 1 + it, 1 - it
        x, gy = b6 * X[2], g * X[1]
        if pa:
            x, gy = T6 * x, T6 * gy
        U = [('a', T, '+'), ('b', b, '+')] + ([('s', r, '+')] if pa == 'B' else []) + [('C0', C0, '+'), ('qk', pl, 'c')]
        e = lambda i, j, k=0: {'a': i, 'b': j, **({'s': k} if pa == 'B' and k else {})}
        P = mi * (1 + b6 * (z6 * X[0]))
        far, near = (e(2, -1), e(0, -4)) if pa == '' else (e(-1, -1, 2), e(-3, -4))
        own = [(e(2, 2, 2), X[0]), (e(2, 2, 2), (X[0] * (1 - x) + gy) * -1 if kd == 'a' else gy - X[0]), ({'C0': -1, 'qk': -1}, P * (x - 1)),
               (far if kd == 'a' else near, X[3]), (e(0, -6) if pa == '' else e(-3, -6), X[4]), (near if kd == 'a' else far, X[5])]
        z = {'': lambda: mi * (z6 * X[0]) + pl - r * 2j, 'A': lambda: pl + T6 * (mi * X[0] - r * 2j), 'B': lambda: pl + T6 * (mi * (r4 * r2 * X[0]) - 2j)}[pa]()
        return dict(U=U, u=(e(4, 4, 4), 1), C=({'C0': 1}, 1), t=t, own=own, q=({'qk': 1}, 1), P=({}, P), PmC=({'b': 6}, z), PpCh=(e(0, 6) if pa == '' else e(6, 6), X[2] * P))
    f.K, f.cls = 2, 'mix3'
    f.GG = ['0 < p0', '0 < p1'] + (['0 < p2'] if pa == 'B' else []) + ['0 < 1 - p1 ^ 6']
    return f

C10 = ['c10a', 'c10b', 'c10aA', 'c10aB', 'c10bA', 'c10bB']

def _c10_direct(nm, X, p):

    kd, pa = nm[3], nm[4:]
    y = list(X)
    if pa == '':
        p0, p1, p2 = p
    else:
        T, p1 = p[0], p[1]
        p0, p2 = (T, T ** 6 * p[2]) if pa == 'A' else (T * p[2], T ** 6)
        y = [X[0], T ** 6 * X[1], T ** 6 * X[2]] + [z / T ** 3 for z in X[3:]]
    r2i, t, b, u = (p0 * p1) ** 4, p1 ** 6 * p2, 1 - p1 ** 6, p0 ** 2 * p1 ** 2
    w0 = u * y[0]
    P = (1 + w0 * r2i) * (1 - 1j * t) / (1 + 1j * t)
    x = p1 ** 6 * y[2]
    if kd == 'a':
        w = [w0, -w0 * (1 - x) - p0 ** 6 * p1 ** 14 * y[1], -P * (1 - x) / b, p0 ** 2 * y[3] / p1, y[4] / p1 ** 6, y[5] / p1 ** 4]
    else:
        w = [w0, -w0 + p0 ** 6 * p1 ** 14 * y[1], -P * (1 - x) / b, y[3] / p1 ** 4, y[4] / p1 ** 6, p0 ** 2 * y[5] / p1]
    return w, [r2i, b, t]

def spec(chart):
    m = re.search(r'Chart(?:DB|DL|DF)(c10[ab][AB]?)(?:V\d+)?$', chart)
    if m:
        return chart_c10(m.group(1)[3], m.group(1)[4:])
    m = re.search(r'(M([13])DB(H?)(c\d)v\dp?z?)N(?:V\d+)?$', chart)
    if m and m.group(1) in NARROW:
        return chart_side(int(m.group(2)) - 1, 'Dc6H' if m.group(3) else 'D' + m.group(4), True)
    m = re.search(r'(M[123]Smc(?:0|1a|1b|3|E25|4|5|6|9)(?:v\d)?Sdz?|M[13]DBH?c\dv\dp?z?)(?:V\d+)?$', chart)
    m = m or re.search(r'Chart(?:DB|DL)(L16(?:mix1|mx2|mix3))(?:V\d+)?$', chart)
    return chart_side(*NAMES[m.group(1)]) if m and m.group(1) in NAMES else None
