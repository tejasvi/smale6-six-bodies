"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _pw, _fac, _add, _iv

CLSK = {'Mix1': 0, 'Mx2': 1, 'Mix2': 1, 'Mix3': 2}
KINDS = ('K1', 'K2', 'K3', 'Z', 'M', 'P', 'M2', 'P2')

def _neg(d):
    return {k: -v for k, v in d.items()}

def chart_sp(K, kind, frame, S, E2):
    assert K in (0, 2) and kind in KINDS and frame in 'VMWN' and S in (1, -1)
    V = frame == 'V'
    SIDE = frame in 'WN'

    def f(X, p):
        p0, a, p2 = p
        if K == 2:
            kk = -2j
        else:
            kk = 2j
        if SIDE:
            pp, vv = p0, a
            tl, dl = (p2, 1) if frame == 'W' else (1, p2)

            def U(ns, nl=0, nm=0):
                assert ns % 3 == 0
                d = {'pp': ns // 3 + 3 * nl + 2 * nm, 'vv': ns // 3}
                return {k: v for k, v in d.items() if v}
            Lv = _pw(vv, 6)
            t = tl * Lv
            tt = ({'vv': 6}, tl)
            P = {'pp': pp, 'vv': vv}
            U0 = [('pp', pp, '+'), ('vv', vv, '+'), ('two', 2, '+')]
            Cv = 1 - dl * Lv
        elif V:
            sg, x = p0, p2

            def U(ns, nl=0, nm=0):
                assert ns % 3 == 0
                return {'sg': ns // 3} if ns else {}
            s18 = _pw(sg, 6)
            t = x * s18
            tt = ({'sg': 6}, x)
            kh = kk * x
            P = {'sg': sg}
            U0 = [('sg', sg, '+'), ('two', 2, '+')]
            Cv = 1 + a * s18
        else:
            et, ta = p0, p2

            def U(ns, nl=0, nm=0):
                assert ns % 3 == 0
                d = {'et': ns // 3 + 3 * nl + 2 * nm, 'ta': ns // 3}
                return {k: v for k, v in d.items() if v}
            t = _pw(ta, 6)
            tt = ({'ta': 6}, 1)
            kh = kk
            P = {'et': et, 'ta': ta}
            U0 = [('et', et, '+'), ('ta', ta, '+'), ('two', 2, '+')]
            Cv = 1 + a * _pw(et, 6) * t
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        if K == 2:
            c, w0, w1 = pl, mi, mi
        else:
            c, w0, w1 = mi, mi, pl
        e0 = E2[0]
        P.update({'C': Cv, 'qk': c, 'al': X[0]})
        alu = {'al': 1, 'two': e0}
        nal = _neg(alu)
        CAu = {'C': 1, 'qk': 1, 'al': 1, 'two': e0}
        nCA = _neg(CAu)
        nA = {'qk': -1, 'al': -1, 'two': -e0}
        sl, e30, e45, e54, e72 = U(18, -2), U(30, -2), U(45, -3), U(54, -4), U(72, -6)
        Qe, Qv = _fac([(w0, U(18)), (w1 * X[0], {'two': e0})], P)
        Qp = _add({'Qu': 1}, Qe)
        if SIDE:
            A1e, A1v = _fac([(w0, {'pp': 6}), (dl * c * X[0], {'two': e0}), (kk * tl * X[0], {'two': e0})], P)
        else:
            A1e, A1v = _fac([(w0, U(0, 2)), (a * c * X[0] * -1, _add(U(0, 2), {'two': e0})), (kh * X[0], {'two': e0})], P)
        U1 = U0 + [('C', Cv, '+'), ('qk', c, 'c'), ('al', X[0], 'c'), ('Qu', Qv, 'c')]
        ex = dict(PmC=(_add(sl, nal, A1e), A1v))
        tw = lambda j: {'two': E2[j]}
        if kind in ('K1', 'K2'):
            Ge, Gv = _fac([(S, {}), (S * X[2], _add(e30, tw(2)))], P)
            if kind == 'K1':
                U1 += [('eo', Gv, 'c'), ('ff', X[1], 'c')]
                ne1 = _add({'eo': -1}, _neg(Ge))
                z = _add(U(6), nal, ne1)
                own = [(_add(U(6), nal), 1),
                       (z, 1),
                       (_add({'ff': 1}, tw(1), Qp, {'qk': -1, 'C': -1}, nal, ne1), -1),
                       (_add(U(-9, 1), nal, ne1, tw(3)), X[3]),
                       (_add(U(-9, 1), nal, ne1, tw(5)), X[5]),
                       (_add(z, tw(4)), X[4])]
            else:
                U1 += [('eo', X[1], 'c'), ('ff', Gv, 'c')]
                ne1 = {'eo': -1, 'two': -E2[1]}
                z = _add(U(6), nal, ne1)
                own = [(_add(U(6), nal), 1),
                       (z, 1),
                       (_add({'ff': 1}, Ge, Qp, {'qk': -1, 'C': -1}, nal, ne1), -1),
                       (_add(z, tw(3)), X[3]),
                       (_add(U(-9, 1), nal, ne1, tw(5)), X[5]),
                       (_add(U(-9, 1), nal, ne1, tw(4)), X[4])]
        elif kind == 'K3':
            U1 += [('ph', X[1], 'c')]
            z = _add(nal, {'ph': -1, 'two': -E2[1]})
            own = [(_add(U(6), nal), 1),
                   (z, 1),
                   (_add(U(45, -3), tw(2), Qp, {'qk': -1, 'C': -1}, z), X[2] * -1),
                   (_add(U(6), nal, tw(3)), X[3]),
                   (_add(U(36, -2), tw(2), tw(5), z), X[2] * X[5]),
                   (_add(U(51, -3), tw(2), tw(4), z), X[2] * X[4])]
        elif kind == 'Z':
            U1 += [('ph', X[1], 'c'), ('EE', X[2], 'c')]
            nE = _add({'EE': -1, 'two': -E2[2]}, _neg(e45))
            own = [(_add(U(6), nal), 1),
                   (_add(nal, {'C': -1, 'ph': -1, 'two': -E2[1]}, nE), 1),
                   (_add(Qp, {'qk': -1, 'C': -2}, nal, nE), -1),
                   (_add(U(6), nal, tw(3)), X[3]),
                   (_add(U(-9, 1), tw(5)), X[5]),
                   (_add(U(6), nal, {'C': -1}, nE, tw(4)), X[4])]
        else:
            if kind in ('M2', 'P2'):
                U1 += [('A1', A1v, 'c'), ('Vv', X[5], 'c')]
                Hv = X[2] * (A1v * X[5]) * (A1v * X[5]) * (A1v * X[5])
                He = _add(tw(2), {'two': 3 * E2[5]}, A1e, A1e, A1e)
            else:
                Hv, He = X[2], tw(2)
            HHe, HHv = _fac([(1, {}), (Hv, _add(He, e72))], P)
            U1 += [('hh', HHv, 'c')]
            nhh = _add({'hh': -1}, _neg(HHe))
            if kind in ('M2', 'P2'):
                d23 = (_add(U(-18, 2), {'A1': -1, 'Vv': -1, 'two': -E2[5]}, _neg(A1e)), 1)
            else:
                d23 = (_add(U(-18, 2), tw(5)), X[5])
            if kind in ('M', 'M2'):
                U1 += [('ph', X[1], 'c')]
                own = [(_add(U(6), nal), 1),
                       (_add(Qp, nal, {'C': -1, 'ph': -1, 'two': -E2[1]}, nA, nhh), -1),
                       (_add(Qp, Qp, {'qk': -1, 'C': -2}, nal, nA, nhh), 1),
                       (_add(U(6), nal, tw(3)), X[3]),
                       d23,
                       (_add(U(6), Qp, nal, {'C': -1}, nA, nhh, tw(4)), X[4] * -1)]
                QCe, QCv = _fac([(Qv, Qe), (1, CAu)], P)
                OMe, OMv = _fac([(Hv, _add(CAu, CAu, e54, He)), (A1v * QCv * -1, _add(A1e, QCe))], P)
                ex['omh'] = (_add(sl, OMe, nCA, nCA, nhh), OMv)
                CHe, CHv = _fac([(A1v, A1e), (Hv * -1, _add(CAu, e54, He))], P)
                ex['ChmP'] = (_add(Qp, nal, sl, nCA, nhh, CHe), CHv)
            else:
                U1 += [('FF', X[1], 'c')]
                z = _add(U(6, 0, -1), Qp, nal, {'C': -1, 'FF': -1, 'two': -E2[1]}, nA, nhh)
                own = [(_add(U(6), nal), 1),
                       (z, 1),
                       (_add(Qp, Qp, {'qk': -1, 'C': -2}, nal, nA, nhh), -1),
                       (_add(z, U(0, 0, 1), tw(3)), X[3]),
                       (_add(z, U(-24, 2, 1), d23[0], _neg(U(-18, 2))), d23[1]),
                       (_add(z, U(0, 0, 1), tw(4)), X[4])]
                PCe, PCv = _fac([(Hv, _add(CAu, e54, He)), (A1v * -1, A1e)], P)
                ex['PpCh'] = (_add(Qp, nal, sl, nCA, nhh, PCe), PCv)
        return dict(U=U1, u=(U(12), 1), C=({'C': 1}, 1), t=tt, own=own, q=({'qk': 1}, 1), **ex)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.kind, f.frame, f.S, f.E2 = kind, frame, S, list(E2)
    if frame == 'W':
        f.GG = ['0 < p0', '0 < p1', '0 < 1 - p1 ^ 6']
    elif frame == 'N':
        f.GG = ['0 < p0', '0 < p1', '0 < 1 - p2 * p1 ^ 6']
    else:
        f.GG = ['0 < p0', '0 < 1 + p1 * p0 ^ 6'] if V else ['0 < p0', '0 < p2', '0 < 1 + p1 * p0 ^ 6 * p2 ^ 6']
    return f

def spec(chart):
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)SP(K1|K2|K3|M2|P2|Z|M|P)(V|M)([pm])T((?:[pm]\d+){6})$', chart) or \
        re.search(r'(Mix1|Mx2|Mix2|Mix3)SD(K1|K2|K3|M2|P2|Z|M|P)(W|N)([pm])T((?:[pm]\d+){6})$', chart)
    if not m or CLSK[m.group(1)] == 1:
        return None
    return chart_sp(CLSK[m.group(1)], m.group(2), m.group(3), 1 if m.group(4) == 'p' else -1, _iv(m.group(5)))
