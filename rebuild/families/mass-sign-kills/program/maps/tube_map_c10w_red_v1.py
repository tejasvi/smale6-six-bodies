"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tube_map_c10w_v1 as CW
from fbm_tube_map_v1 import _fac, _add

def spec(chart):
    f0 = CW.spec(chart)
    if f0 is None:
        return None
    import re
    from fbm_tube_map_v1 import _iv
    mS = re.search(r'CMWSE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    mM = re.search(r'CMWME((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)

    def f(X, p):
        c = dict(f0(X, p))
        if mS:
            EX, E2 = _iv(mS.group(1)), _iv(mS.group(2))
            ue = [{'s': EX[j], 'two': E2[j]} for j in range(6)]
            P = {'s': p[0], 'C': p[1]}
        else:
            EP, EQ, E2 = _iv(mM.group(1)), _iv(mM.group(2)), _iv(mM.group(3))
            ue = [{'T': EP[j], 'm': EQ[j], 'two': E2[j]} for j in range(6)]
            P = {'m': p[0], 'T': p[2], 'C': p[1]}
        e2u, e2v = _fac([(2, {}), (X[3] * X[1], _add(ue[3], ue[1]))], P)
        f2u, f2v = _fac([(2, {}), (X[3] * X[2], _add(ue[3], ue[2]))], P)
        f1 = c['col'][2]
        c['col'] = ((_add(ue[1], e2u), X[1] * e2v), (_add(ue[2], f2u), X[2] * f2v), f1)
        c['red_W'] = (ue[3], X[3])
        return c
    for k in ('K', 'cls', 'coll', 'even', 'wi', 'GG'):
        setattr(f, k, getattr(f0, k))
    return f
