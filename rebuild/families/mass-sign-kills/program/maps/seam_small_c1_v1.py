"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

def chart_w(kind, part, cls):
    K = {'1': 0, '2': 2}[cls]

    def f(X, p):
        p0, p1, p2 = p
        if part == 'V':
            s = p0
            s2 = s * s
            s6 = s2 * s2 * s2
            s18 = s6 * s6 * s6
            C0 = 1 - s18 * p1
            tt = s18 * p2
            U = [('s', s, '+'), ('C0', C0, '+')]
            ep, v2, v4, d13w, Ew, m12, tm = {'s': 18}, {'s': 6}, {'s': 12}, {'s': -9}, {'s': 45}, {'s': -39}, ({'s': 18}, p2)
            G1X, L1, T1 = X[0], p1, p2
            v6z2 = {'s': 36}
            v2E = {'s': 51}
        else:
            m, T = p0, p2
            m2, T2 = m * m, T * T
            m6, T6 = m2 * m2 * m2, T2 * T2 * T2
            m18, T18 = m6 * m6 * m6, T6 * T6 * T6
            C0 = 1 - T18 * (m18 * p1)
            tt = T18
            U = [('m', m, '+'), ('T', T, '+'), ('C0', C0, '+')]
            ep, v2, v4, d13w, Ew, m12, tm = {'T': 18}, {'m': 6, 'T': 6}, {'m': 12, 'T': 12}, {'T': -9}, {'m': 18, 'T': 45}, {'m': -12, 'T': -39}, ({'T': 18}, 1)
            G1X, L1, T1 = m18 * X[0], m18 * p1, 1
            v6z2 = {'m': 18, 'T': 36}
            v2E = {'m': 24, 'T': 51}
        it = tt * 1j
        pl, mi = 1 + it, 1 - it
        W = X[4]
        if kind == 'c6':
            U.append(('W', W, 'c'))
            iE = {**{k: -a for k, a in Ew.items()}, 'W': -3}
            own = [(v2, X[0]), (iE, X[1]), (iE, X[2]), (v2, X[3]), ({**d13w, 'W': -1}, 1), ({**m12, 'W': -3}, X[5])]
        else:
            W3 = W * W * W
            own = [(v2, X[0]), ({}, X[1]), (Ew, X[2] * W3), (v2, X[3]), (v6z2, W * W), (v2E, X[5] * W3)]
        if K == 0:
            M = mi * (L1 + G1X) + T1 * 2j
        else:
            M = mi * G1X + pl * L1 - T1 * 2j
        return dict(U=U, u=(v4, 1), C=({'C0': 1}, 1), t=tm, own=own, PmC=(ep, M))
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < 1 - p0 ^ 18 * p1', '0 < p0'] if part == 'V' else ['0 < p0', '0 < p2', '0 < 1 - p2 ^ 18 * (p0 ^ 18 * p1)']
    return f

def chart_g(kind, sec, cls):
    K = {'1': 0, '2': 2}[cls]
    sg = 1 if cls == '1' else -1

    def f(X, p):
        g, r, k = p
        g2 = g * g
        g4 = g2 * g2
        g6 = g4 * g2
        g12 = g6 * g6
        r2 = r * r
        w = 1 + g12 if sg > 0 else 1 - g12
        l1 = {'A': 1, 'Bp': k, 'Bm': k, 'Z': -1}[sec]
        n2 = {'A': k * 3, 'Bp': 3, 'Bm': -3, 'Z': k * 3}[sec]
        R3 = (1 - g12 if sg > 0 else 1 + g12) - w * (g6 * (r2 * l1))
        D8 = 8 + n2 * (w * r2)
        pl, mi = 1 + g6 * 1j, 1 - g6 * 1j
        q = mi if K == 0 else pl
        U = [('g', g, '+'), ('r', r, '+'), ('two', 2, '+'), ('w1', w, '+'), ('R3', R3, '+'), ('D8', D8, '+')]
        W = X[4]
        a2 = (r2 * X[0] - 1j) if sg > 0 else (r2 * X[0] + 1j)
        if kind == 'c6':
            U.append(('W', W, 'c'))
            iE = {'W': -3, 'g': -15, 'r': -3}
            own = [({'g': 2}, a2), (iE, X[1]), (iE, X[2]), ({'g': 2}, X[3]), ({'W': -1, 'g': -3, 'r': -1}, 1), ({'W': -3, 'g': -13, 'r': -3}, X[5])]
        else:
            W3 = W * W * W
            own = [({'g': 2}, a2), ({}, X[1]), ({'g': 15, 'r': 3}, X[2] * W3), ({'g': 2}, X[3]), ({'g': 12, 'r': 2}, W * W), ({'g': 17, 'r': 3}, X[5] * W3)]
        M4 = q * ((w * l1) * 4) + mi * (D8 * X[0] - (w * n2) * 1j if sg > 0 else D8 * X[0] + (w * n2) * 1j)
        return dict(U=U, u=({'g': 4, 'two': -2, 'w1': -1, 'D8': 1}, 1), C=({'R3': 1, 'w1': -1}, 1), t=({'g': 6}, 1), own=own,
                    PmC=({'g': 6, 'r': 2, 'w1': -1, 'two': -2}, M4))
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    wt = '1 + p0 ^ 12' if sg > 0 else '1 - p0 ^ 12'
    nt = '1 - p0 ^ 12' if sg > 0 else '1 + p0 ^ 12'
    l1t = {'A': '', 'Bp': ' * p2', 'Bm': ' * p2', 'Z': ' * (-1)'}[sec]
    n2t = {'A': '3 * p2', 'Bp': '3', 'Bm': '(-3)', 'Z': '3 * p2'}[sec]
    f.GG = ['0 < p0', '0 < p1', '0 < %s - (%s) * p0 ^ 6 * p1 ^ 2%s' % (nt, wt, l1t), '0 < 8 + %s * (%s) * p1 ^ 2' % (n2t, wt)] + ([] if sg > 0 else ['0 < 1 - p0 ^ 12'])
    return f

def spec(chart):
    m = re.search(r'W(c6|c8)_?([VM])_?([12])(?:V\d+)?$', chart)
    if m:
        return chart_w(m.group(1), m.group(2), m.group(3))
    m = re.search(r'G(c6|c8)_?(A|Bp|Bm|Z)_?([12])(?:V\d+)?$', chart)
    if m:
        return chart_g(m.group(1), m.group(2), m.group(3))
    return None
