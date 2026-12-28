"""triple rows of rows_sqh_S1.py (N = 11, J = 2)"""
import importlib.util as _u, os, sys
_H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _H)
import pair_lib_v1 as _P, tri_lib_v1 as _T
_s = _u.spec_from_file_location("_base_rows", _H + '/rows_sqh_S1.py'); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 33, 3, getattr(_B, "PARAMS", ("p0", "p1", "p2"))
_body, _outB = _P.G.chart_body(_B, 11)
BODY, OUTB = _T.tri_body(11, 2, _body), _T.tri_out(11, 2, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 36)
