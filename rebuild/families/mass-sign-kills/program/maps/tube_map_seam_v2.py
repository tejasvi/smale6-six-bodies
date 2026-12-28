"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _fac, _add, CLSK, _iv
import tube_map_seam_v1 as SV1
import tube_map_cm_v2 as CM2

def _neg(d):
    return {k: -v for k, v in d.items()}

def chart_sf2(kind, E2):
    base = SV1.chart_sf(kind, 1, E2)

    def f(X, p):
        d = base(X, p)
        if kind == 'L':
            return d
        s, a, t = p
        it = t * 1j
        c, w0 = 1 - it, 1 + it
        e0 = E2[0]
        Uv = {k: v for k, v, _ in d['U']}
        Cv = Uv['C']
        P = {'s': s, 'C': Cv, 'qk': c, 'al': X[0]}
        nal = {'al': -1, 'two': -e0}
        CAu = {'C': 1, 'qk': 1, 'al': 1, 'two': e0}
        nCA = _neg(CAu)
        A1e, A1v = _fac([(w0, {}), (a * c * X[0] * -1, {'two': e0})], P)
        d['PmC'] = (_add({'s': 18}, nal, A1e), A1v)
        if kind in ('M', 'P'):
            Qe, Qv = _fac([(w0, {'s': 18}), (c * X[0], {'two': e0})], P)
            Qp = _add({'Q': 1}, Qe)
            He = {'two': E2[2]}
            HHe = _fac([(1, {}), (X[2], {'s': 72, 'two': E2[2]})], P)[0]
            nhh = _add({'hh': -1}, _neg(HHe))
            if kind == 'M':
                QCe, QCv = _fac([(Qv, Qe), (1, CAu)], P)
                OMe, OMv = _fac([(X[2], _add(CAu, CAu, {'s': 54}, He)), (A1v * QCv * -1, _add(A1e, QCe))], P)
                d['omh'] = (_add({'s': 18}, OMe, nCA, nCA, nhh), OMv)
                CHe, CHv = _fac([(A1v, A1e), (X[2] * -1, _add(CAu, {'s': 54}, He))], P)
                d['ChmP'] = (_add(Qp, nal, {'s': 18}, nCA, nhh, CHe), CHv)
            else:
                PCe, PCv = _fac([(X[2], _add(CAu, {'s': 54}, He)), (A1v * -1, A1e)], P)
                d['PpCh'] = (_add(Qp, nal, {'s': 18}, nCA, nhh, PCe), PCv)
        return d
    f.K, f.cls, f.GG = base.K, base.cls, base.GG
    return f

def chart_cmst2(EX, E2):
    base = SV1.chart_cmst(1, EX, E2)

    def f(X, p):
        d = base(X, p)
        s, a, t = p
        it = t * 1j
        c, w0 = 1 - it, 1 + it
        Uv = {k: v for k, v, _ in d['U']}
        P = {'s': s, 'C': Uv['C'], 'a0': X[0]}
        ue0 = {'s': EX[0], 'two': E2[0]}
        Ne, Nv = _fac([(w0, {'s': 12}), (a * c * X[0] * -1, _add({'s': 18}, ue0))], P)
        d['PmC'] = (_add(Ne, {'a0': -1}, _neg(ue0)), Nv)
        return d
    f.K, f.cls, f.coll, f.GG = base.K, base.cls, True, base.GG
    return f

def spec(chart):
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)SF([ZMPL])(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_sf2(m.group(2), _iv(m.group(3))) if CLSK[m.group(1)] == 1 else None
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)CMSTE((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        return chart_cmst2(_iv(m.group(2)), _iv(m.group(3))) if CLSK[m.group(1)] == 1 else None
    return None
