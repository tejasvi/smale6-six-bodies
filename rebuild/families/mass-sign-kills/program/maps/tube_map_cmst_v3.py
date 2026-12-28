"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _pw, _fac, _add, CLSK, _iv, _coll_spec

def _cm3(K, EX, E2, seam):
    def f(X, p):
        s, c, t = p
        Cv = (1 + c * _pw(s, 18)) if seam else c
        P = {'s': s, 'C': Cv}
        ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
        tE = _fac([(-2, {}), (X[1] * -1, ue[1])], P)
        tF = _fac([(-2, {}), (X[2] * -1, ue[2])], P)
        own, U, col, ex = _coll_spec(K, X, P, ue, t * 1j, tE, tF, {'s': 12}, {}, [('s', s, '+'), ('two', 2, '+')])

        g2u, g2v = _fac([(2, {}), (X[1], ue[1])], P)
        h2u, h2v = _fac([(2, {}), (X[2], ue[2])], P)
        f1u, f1v = _fac([(-1, {}), (X[2] * -1, ue[2])], P)
        col = ((_add(ue[1], g2u), X[1] * g2v), (_add(ue[2], h2u), X[2] * h2v), (f1u, f1v))
        d = dict(U=U, u=({'s': 12}, 1), C=({'C': 1}, 1), t=({}, t), own=own, q=({'qk': 1}, 1), col=col, **ex)
        if seam and K == 1:
            it = t * 1j
            cq, w0 = 1 - it, 1 + it
            Uv = {k: v for k, v, _ in U}
            Pd = {'s': s, 'C': Cv, 'a0': Uv['a0']}
            Ne, Nv = _fac([(w0, {'s': 12}), (c * cq * Uv['a0'] * -1, _add({'s': 18}, ue[0]))], Pd)
            d['PmC'] = (_add(Ne, {'a0': -1}, {k: -v for k, v in ue[0].items()}), Nv)
        return d
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < 1 + p1 * p0 ^ 18'] if seam else ['0 < p0', '0 < p1']
    return f

def spec(chart):
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMTE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return _cm3(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)), False)
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMSTE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return _cm3(CLSK[m.group(1)], _iv(m.group(2)), _iv(m.group(3)), True)
    return None
