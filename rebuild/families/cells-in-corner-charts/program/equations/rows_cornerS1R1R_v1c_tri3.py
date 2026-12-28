"""rows for THREE zeros of rows_cornerS1R1R_v1c.py (N = 12, J = 3): unknowns a_0 .. a_11, b_j (j != J), c_j (j != J), P, Q; zeros a + b t + c t^2 at t^3 + P t + Q = 0; body = triBody N J (Lean: T1PK1.TRI.ProgV1) of the chart body"""
import importlib.util as _u, os, sys
_H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, _H)
import pair_lib_v1 as _P, tri_lib_v1 as _T
_s = _u.spec_from_file_location("_base_rows", os.path.join(_H, 'rows_cornerS1R1R_v1c.py')); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 36, 3, getattr(_B, "PARAMS", ("p0", "p1", "p2"))
_body, _outB = _P.G.chart_body(_B, 12)
BODY, OUTB = _T.tri_body(12, 3, _body), _T.tri_out(12, 3, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 39)
