"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

KINDS = {'M2hc7v2': 'c7', 'M2hc8v3': 'c8', 'M2hc10v3': 'c10', 'M2hc11v3': 'c11', 'M2hc12v3': 'c12'}

def chart_m2h(kind):
    def f(X, p):
        a, b, s = p
        a2 = a * a
        a4 = a2 * a2
        a6 = a4 * a2
        a10 = a6 * a4
        b2 = b * b
        b6 = b2 * b2 * b2
        b12 = b6 * b6
        it = s * 1j
        pl, mi = 1 + it, 1 - it
        q = mi
        C0 = 1 - b6
        N = mi + pl * (a6 * (b6 * X[0]))
        U = [('a', a, '+'), ('b', b, '+'), ('C0', C0, '+'), ('qk', q, 'c')]
        ab = lambda i, j=None: {'a': i, 'b': i if j is None else j}
        ex = {'PmC': ({'b': 6}, mi + a6 * (pl * X[0]))}
        if kind == 'c7':
            E = {'a': -6, 'b': -15}
            own = [(ab(2), X[0]), (E, X[1]), (dict(E), X[2]), (ab(2), X[3]), ({'b': -3}, X[4]), ({'a': -4, 'b': -13}, X[5])]
        elif kind == 'c8':
            own = [(ab(2), X[0]), ({}, X[1]), ({'C0': -1, 'qk': -1}, N + q * (b6 * X[2])), (ab(2), X[3]), ({'b': -6}, X[4]), (ab(2), X[5])]
            ex['ChmP'] = ({'b': 6, 'qk': 1}, X[2])
        elif kind == 'c10':
            own = [(ab(2), X[0]), (ab(2), a10 * (b12 * X[1]) - X[0]), ({'C0': -1, 'qk': -1}, q * (a6 * (b6 * X[2])) - N),
                   ({'a': -3, 'b': -4}, X[3]), ({'a': -3, 'b': -6}, X[4]), (ab(-1), X[5])]
            ex['PpCh'] = ({'a': 6, 'b': 6, 'qk': 1}, X[2])
        elif kind == 'c11':
            U.append(('NP', N, 'c'))
            H = q * (a6 * (b6 * X[2])) - N
            own = [(ab(2), X[0]), ({'a': 2, 'b': 2, 'NP': -1}, X[0] * H - q * (a10 * (b12 * X[1]))), ({'C0': -1, 'qk': -1}, H),
                   (ab(-1), X[3]), ({'a': -3, 'b': -6}, X[4]), ({'a': -3, 'b': -4}, X[5])]
            ex['PpCh'] = ({'a': 6, 'b': 6, 'qk': 1}, X[2])
        elif kind == 'c12':
            own = [(ab(2), X[0]), ({'b': 2}, X[1]), ({'C0': -1, 'qk': -1}, q * (b6 * X[2]) - N), (ab(2), X[3]), ({'b': -6}, X[4]), (ab(2), X[5])]
            ex['PpCh'] = ({'b': 6, 'qk': 1}, X[2])
        else:
            raise ValueError(kind)
        return dict(U=U, u=(ab(4), 1), C=({'C0': 1}, 1), t=({}, s), own=own, **ex)
    f.K, f.cls = 1, 'mix2'
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - p1 ^ 6']
    return f

def spec(chart):
    m = re.search(r'(M2hc(?:7v2|8v3|10v3|11v3|12v3))(?:V\d+)?$', chart)
    return chart_m2h(KINDS[m.group(1)]) if m else None
