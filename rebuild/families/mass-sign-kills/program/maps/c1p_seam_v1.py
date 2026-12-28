"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

GG = ['0 < p0', '0 < 1 + p1 * p0 ^ 6']

def base(p):
    l, a, x = p
    l2 = l * l
    l4 = l2 * l2
    l6 = l4 * l2
    C0 = a * l6 + 1
    it = l6 * (x * 1j)
    return l, a, x, l6, C0, it, 1 + it, 1 - it

def chart_y(kind, K):
    def f(X, p):
        l, a, x, l6, C0, it, pl, mi = base(p)
        A = X[0]
        W = X[4]
        U = [('l', l, '+'), ('C0', C0, '+'), ('A', A, 'c'), ('W', W, 'c')]
        if kind == '6':
            U.append(('y', X[2], 'c'))
            z = {'l': -15, 'A': -3, 'W': -3, 'y': -1}
            own = [({'l': 2, 'A': 1}, 1), (z, X[1]), (z, 1), ({'l': 2, 'A': 1}, X[3]), ({'l': -3, 'W': -1}, 1), ({**z, 'l': -13, 'A': -2}, X[5])]
        else:
            own = [({'l': 2, 'A': 1}, 1), ({}, X[1]), ({'l': 15, 'W': 3, 'A': 3}, X[2]), ({'l': 2, 'A': 1}, X[3]), ({'l': 12, 'W': 2, 'A': 3}, 1), ({'l': 17, 'W': 3, 'A': 4}, X[5])]
        M = x * 2j + mi * (A - a) if K == 0 else mi * A - pl * a - x * 2j
        return dict(U=U, u=({'l': 4}, 1), C=({'C0': 1}, 1), t=({'l': 6}, x), own=own, PmC=({'l': 6}, M))
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = GG
    return f

def chart_cs(pat, K):
    def f(X, p):
        l, a, x, l6, C0, it, pl, mi = base(p)
        A = X[0]
        q = pl if K == 2 else mi
        t = x * l6
        E, F = (l6 * X[1], X[2]) if pat == 'A' else (X[1], l6 * X[2])
        e1, f1 = 1 + t * E, 1 + t * F
        Pi = mi * (A + l6) if K == 2 else A * pl + l6 * mi
        U = [('l', l, '+'), ('x', x, '+'), ('rt', None, '+'), ('C0', C0, '+'), ('A', A, 'c'), ('e1', e1, 'c'), ('qk', q, 'c')]
        z = {'l': 2, 'A': -1, 'e1': -1}
        d = lambda n: {'l': n, 'rt': -1, 'A': -1, 'e1': -1}
        n12, n13 = (-4, -1) if pat == 'A' else (-1, -4)
        cE = ({'l': 12, 'x': 1}, X[1] * (2 + t * E)) if pat == 'A' else ({'l': 6, 'x': 1}, X[1] * (2 + t * E))
        cF = ({'l': 6, 'x': 1}, X[2] * (2 + t * F)) if pat == 'A' else ({'l': 12, 'x': 1}, X[2] * (2 + t * F))
        return dict(U=U, u=({'l': 4}, 1), C=({'C0': 1}, 1), t=({'l': 6, 'x': 1}, 1),
                    own=[({'l': 2, 'A': -1}, 1), (z, 1), ({'A': -1, 'e1': -1, 'C0': -1, 'qk': -1}, (Pi * f1) * -1), (d(n12), X[3]), (d(-6), X[5]), (d(n13), X[4])],
                    q=({'qk': 1}, 1), col=(cE, cF, ({}, f1)))
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = GG[:1] + ['0 < p2'] + GG[1:]
    return f

def spec(chart):
    m = re.search(r'ChartSYc([68])Mix([13])V1', chart)
    if m:
        return chart_y(m.group(1), {'1': 0, '3': 2}[m.group(2)])
    m = re.search(r'ChartCS([AB])Mix([23])V1', chart)
    if m:
        return chart_cs(m.group(1), {'2': 0, '3': 2}[m.group(2)])
    return None
