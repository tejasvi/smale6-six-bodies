"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _pw, _fac, _add, CLSK, _iv, _coll_spec

def _cw(K, it):
    pl, mi = 1 + it, 1 - it
    return {2: (pl, mi, mi), 1: (mi, pl, mi), 0: (mi, mi, pl)}[K]

def chart_sf(kind, K, E2):
    def f(X, p):
        s, a, t = p
        it = t * 1j
        c, w0, w1 = _cw(K, it)
        Cv = 1 + a * _pw(s, 18)
        P_ = {'s': s, 'C': Cv}
        x0 = ({'two': E2[0]}, X[0])
        U = [('s', s, '+'), ('two', 2, '+'), ('C', Cv, '+'), ('qk', c, 'c')]
        if kind in ('Z', 'M', 'P'):
            U.append(('al', X[0], 'c'))
            Qe, Qv = _fac([(w0, {'s': 18}), (w1 * X[0], {'two': E2[0]})], P_)
            nal = {'al': -1, 'two': -E2[0]}
            if kind == 'Z':
                U += [('ph', X[1], 'c'), ('eE', X[2], 'c')]
                own = [(_add({'s': 6}, nal), 1),
                       (_add({'s': -45, 'C': -1, 'ph': -1, 'eE': -1, 'two': -E2[1] - E2[2]}, nal), 1),
                       (_add(Qe, {'s': -45, 'qk': -1, 'C': -2, 'eE': -1, 'two': -E2[2]}, nal), Qv * -1),
                       (_add({'s': 6, 'two': E2[3]}, nal), X[3]),
                       ({'s': -9, 'two': E2[5]}, X[5]),
                       (_add({'s': -39, 'C': -1, 'eE': -1, 'two': E2[4] - E2[2]}, nal), X[4])]
            else:
                he, hv = _fac([(1, {}), (X[2], {'s': 72, 'two': E2[2]})], P_)
                U += [('hh', hv, 'c'), ('Q', Qv, 'c'), ('w1', w1, 'c')]
                nhh = _add({'hh': -1}, {k: -v for k, v in he.items()})
                nA = _add({'w1': -1}, nal)
                Qp = _add({'Q': 1}, Qe)
                if kind == 'M':
                    U.append(('ph', X[1], 'c'))
                    own = [(_add({'s': 6}, nal), 1),
                           (_add(Qp, {'C': -1, 'ph': -1, 'two': -E2[1]}, nA, nal, nhh), -1),
                           (_add(Qp, Qp, {'qk': -1, 'C': -2}, nA, nal, nhh), 1),
                           (_add({'s': 6, 'two': E2[3]}, nal), X[3]),
                           ({'s': -18, 'two': E2[5]}, X[5]),
                           (_add({'s': 6, 'C': -1, 'two': E2[4]}, Qp, nA, nal, nhh), X[4] * -1)]
                else:
                    U.append(('ff', X[1], 'c'))
                    base = _add({'s': 6, 'C': -1, 'ff': -1, 'two': -E2[1]}, Qp, nA, nal, nhh)
                    own = [(_add({'s': 6}, nal), 1),
                           (base, 1),
                           (_add(Qp, Qp, {'qk': -1, 'C': -2}, nA, nal, nhh), -1),
                           (_add(base, {'two': E2[3]}), X[3]),
                           (_add(base, {'s': -24, 'two': E2[5]}), X[5]),
                           (_add(base, {'two': E2[4]}), X[4])]
        else:
            Be, Bv = _fac([(X[0], {'two': E2[0]}), (w0 * -1, {})], P_)
            Ge, Gv = _fac([(1, {}), (X[2], {'s': 18, 'two': E2[2]})], P_)
            nume, numv = _fac([(Bv, Be), (c * X[1] * X[1] * X[1], {'s': 126, 'two': 3 * E2[1]})], P_)
            U += [('Bu', Bv, 'c'), ('ww', X[1], 'c'), ('Gu', Gv, 'c'), ('Pu', X[0], 'c'), ('w1', w1, 'c')]
            nB = _add({'Bu': -1}, {k: -v for k, v in Be.items()})
            Bp = _add({'Bu': 1}, Be)
            nG = _add({'Gu': -1}, {k: -v for k, v in Ge.items()})
            nP2 = {'Pu': -2, 'two': -2 * E2[0]}
            wp = {'ww': 1, 'two': E2[1]}
            own = [(_add({'w1': 1, 's': -12}, nB), 1),
                   (_add({'w1': 1, 's': 30}, wp, nB), 1),
                   (_add(nume, {'C': 1}, Bp, nG, nP2, {'w1': 1, 'qk': -1}), numv * -1),
                   (_add({'w1': 1, 's': 42, 'two': E2[3]}, wp, nB), X[3]),
                   ({'two': E2[5]}, X[5]),
                   (_add({'w1': 1, 's': 42, 'two': E2[4]}, wp, nB), X[4])]
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({}, t), own=own)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < 1 + p1 * p0 ^ 18']
    return f

def chart_cmst(K, EX, E2):
    def f(X, p):
        s, a, t = p
        Cv = 1 + a * _pw(s, 18)
        P_ = {'s': s, 'C': Cv}
        ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
        tE = ({'s': EX[1], 'two': E2[1]}, X[1])
        tF = ({'s': EX[2], 'two': E2[2]}, X[2])
        own, U, col, ex = _coll_spec(K, X, P_, ue, t * 1j, tE, tF, {'s': 12}, {}, [('s', s, '+'), ('two', 2, '+')], neg=True)
        return dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({}, t), own=own, q=({'qk': 1}, 1), col=col, **ex)
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < 1 + p1 * p0 ^ 18']
    return f

def spec(chart):
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)SF([ZMPL])(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_sf(m.group(2), CLSK[m.group(1)], _iv(m.group(3)))
    return None
