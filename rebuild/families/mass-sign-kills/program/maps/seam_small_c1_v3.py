"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from seam_small_c1_v1 import chart_w as _chart_w_v1, chart_g as _chart_g_v1

def _part(p, part):

    p0, p1, p2 = p
    if part == 'Q':
        l = p0
        l2 = l * l
        l6 = l2 * l2 * l2
        U = [('l', p0, '+')]
        return dict(U=U, eps=({'l': 6}, l6), v2={'l': 2}, v4={'l': 4}, iz={'l': -3}, E={'l': 15}, iE={'l': -15}, v6l6={'l': 12}, v2E={'l': 17},
                    l2={'l': 2}, L1=p1 * p1, T1=p2, G1=1, C0=1 - l6 * (p1 * p1), tt=(l6 * p2), t=({'l': 6}, p2))
    n, l = p0, p2
    l2 = l * l
    l6 = l2 * l2 * l2
    U = [('n', p0, '+'), ('l', p2, '+')]
    return dict(U=U, eps=({'l': 6}, l6), v2={'n': 1, 'l': 2}, v4={'n': 2, 'l': 4}, iz={'l': -3}, E={'n': 3, 'l': 15}, iE={'n': -3, 'l': -15}, v6l6={'n': 3, 'l': 12},
                v2E={'n': 4, 'l': 17}, l2={'l': 2}, L1=p1 * p1, T1=1, G1=n * n * n, C0=1 - l6 * (p1 * p1), tt=l6, t=({'l': 6}, 1))

def _add(a, b):

    return {k: a.get(k, 0) + b.get(k, 0) for k in sorted(set(a) | set(b)) if a.get(k, 0) + b.get(k, 0)}

def chart_y(kind, part, cls):

    K = {'1': 0, '2': 2}[cls]

    def f(X, p):
        d = _part(p, part)
        it = d['tt'] * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        U = list(d['U']) + [('C0', d['C0'], '+')]
        v2, E, iE, iz = d['v2'], d['E'], d['iE'], d['iz']
        A = X[0]
        GA = d['G1'] * A if not isinstance(d['G1'], int) else A
        M = mi * (d['L1'] + GA) + d['T1'] * 2j if K == 0 else mi * GA + pl * d['L1'] - d['T1'] * 2j
        ex = {}
        if kind in ('c4', 'c5'):
            U.append(('W', X[4], 'c'))
            izW = _add(iz, {'W': -1})
            if kind == 'c4':
                own = [(v2, A), (v2, A * X[1]), ({}, X[2]), (izW, X[3]), (izW, 1), (v2, A * X[5])]
            else:
                own = [(v2, A), (v2, A * X[1]), ({}, X[2]), (v2, A * X[3]), (izW, 1), (izW, X[5])]
        elif kind == 'c6':
            U += [('A', A, 'c'), ('y', X[2], 'c'), ('W', X[4], 'c')]
            h = _add(iE, {'y': -1, 'A': -3, 'W': -3})
            own = [(_add(v2, {'A': 1}), 1), (h, X[1]), (h, 1), (_add(v2, {'A': 1}), X[3]), (_add(iz, {'W': -1}), 1), (_add(_add(v2, h), {'A': 1}), X[5])]
        elif kind == 'c8':
            W = X[4]
            A2 = A * A
            A3 = A2 * A
            W2 = W * W
            W3 = W2 * W
            own = [(v2, A), ({}, X[1]), (E, W3 * A3 * X[2]), (v2, A * X[3]), (d['v6l6'], W2 * A3), (d['v2E'], W3 * (A3 * A) * X[5])]
        else:
            ua = d['eps'][1] * GA
            P = pl + mi * ua if K == 0 else mi * (1 + ua)
            U += [('qk', q, 'c'), ('K', X[4], 'c')]
            ex['q'] = ({'qk': 1}, 1)
            KY = X[4] * X[2]
            e6 = d['eps'][0]
            d13 = (_add({k: -a for k, a in e6.items()}, {'K': -1}), 1)
            if kind == 'c7':
                own = [(v2, A), ({}, X[1]), ({'C0': -1, 'qk': -1}, P + q * (d['eps'][1] * KY)), (v2, X[3]), d13, (v2, X[5])]
                ex['ChmP'] = (_add(e6, {'qk': 1}), KY)
                ex['omh'] = (_add(e6, {'C0': -1, 'qk': -1}), (M + q * KY) * -1)
            else:
                own = [(v2, A), (d['l2'], X[1]), ({'C0': -1, 'qk': -1}, q * (d['eps'][1] * KY) - P), (v2, X[1] * X[3]), d13, (v2, X[1] * X[5])]
                ex['PpCh'] = (_add(e6, {'qk': 1}), KY)
        return dict(U=U, u=(d['v4'], 1), C=({'C0': 1}, 1), t=d['t'], own=own, PmC=(d['eps'][0], M), **ex)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < 1 - p0 ^ 6 * p1 ^ 2', '0 < p0'] if part == 'Q' else ['0 < p0', '0 < p2', '0 < 1 - p2 ^ 6 * p1 ^ 2']
    return f

def chart_i(kind, sec, cls):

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
        A = (r2 * X[0] - 1j) if sg > 0 else (r2 * X[0] + 1j)
        g2u = {'g': 2}
        izW = {'g': -3, 'r': -1, 'W': -1}
        if kind in ('c4', 'c5'):
            U.append(('W', X[4], 'c'))
            if kind == 'c4':
                own = [(g2u, A), (g2u, A * X[1]), ({}, X[2]), (izW, X[3]), (izW, 1), (g2u, A * X[5])]
            else:
                own = [(g2u, A), (g2u, A * X[1]), ({}, X[2]), (g2u, A * X[3]), (izW, 1), (izW, X[5])]
        elif kind == 'c6':
            U += [('A', A, 'c'), ('y', X[2], 'c'), ('W', X[4], 'c')]
            h = {'g': -15, 'r': -3, 'y': -1, 'A': -3, 'W': -3}
            own = [({'g': 2, 'A': 1}, 1), (h, X[1]), (h, 1), ({'g': 2, 'A': 1}, X[3]), (izW, 1), ({'g': -13, 'r': -3, 'y': -1, 'A': -2, 'W': -3}, X[5])]
        else:
            W = X[4]
            A2 = A * A
            A3 = A2 * A
            W2 = W * W
            W3 = W2 * W
            own = [(g2u, A), ({}, X[1]), ({'g': 15, 'r': 3}, W3 * A3 * X[2]), (g2u, A * X[3]), ({'g': 12, 'r': 2}, W2 * A3), ({'g': 17, 'r': 3}, W3 * (A3 * A) * X[5])]
        M4 = q * ((w * l1) * 4) + mi * (D8 * X[0] - (w * n2) * 1j if sg > 0 else D8 * X[0] + (w * n2) * 1j)
        return dict(U=U, u=({'g': 4, 'two': -2, 'w1': -1, 'D8': 1}, 1), C=({'R3': 1, 'w1': -1}, 1), t=({'g': 6}, 1), own=own,
                    PmC=({'g': 6, 'r': 2, 'w1': -1, 'two': -2}, M4))
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    wt = '1 + p0 ^ 12' if sg > 0 else '1 - p0 ^ 12'
    nt = '1 - p0 ^ 12' if sg > 0 else '1 + p0 ^ 12'
    l1t = {'A': '', 'Bp': ' * p2', 'Bm': ' * p2', 'Z': ' * (-1)'}[sec]
    n2t = {'A': '3 * p2', 'Bp': '3', 'Bm': '(-3)', 'Z': '3 * p2'}[sec]

    f.GG = ['0 < p0', '0 < p1', '0 < %s - U_w1 p0 p1 p2 * p0 ^ 6 * p1 ^ 2%s' % (nt, l1t), '0 < 8 + %s * U_w1 p0 p1 p2 * p1 ^ 2' % n2t] + ([] if sg > 0 else ['0 < 1 - p0 ^ 12'])
    return f

def spec(chart):
    m = re.search(r'Y(c4|c5|c6|c8)_?([QP])_?([12])(?:V\d+)?$', chart)
    if m:
        return chart_y(m.group(1), m.group(2), m.group(3))
    m = re.search(r'I(c4|c5|c6|c8)(A|Bp|Bm|Z)_?([12])(?:V\d+)?$', chart)
    if m:
        return chart_i(m.group(1), m.group(2), m.group(3))
    m = re.search(r'(Uc7|K9)_?([QP])_?([12])(?:V\d+)?$', chart)
    if m:
        return chart_y('c7' if m.group(1) == 'Uc7' else 'c9', m.group(2), m.group(3))
    m = re.search(r'W(c6|c8)_?([VM])_?([12])(?:V\d+)?$', chart)
    if m:
        return _chart_w_v1(m.group(1), m.group(2), m.group(3))
    m = re.search(r'G(c6|c8)_?(A|Bp|Bm|Z)_?([12])(?:V\d+)?$', chart)
    if m:
        return _chart_g_v1(m.group(1), m.group(2), m.group(3))
    return None
