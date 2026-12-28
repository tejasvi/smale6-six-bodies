"""pair rows of rows_cornerS1R1II_v1c.py (N = 12, J = 10): unknowns c_0 .. c_11, v_j for j != J, D; body = pairBody N J of the chart body"""
import importlib.util as _u, os, sys
_H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, _H)
import pair_lib_v1 as _P
_s = _u.spec_from_file_location("_base_rows", os.path.join(_H, 'rows_cornerS1R1II_v1c.py')); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 24, 3, getattr(_B, "PARAMS", ("p0", "p1", "p2"))
_body, _outB = _P.G.chart_body(_B, 12)
BODY, OUTB = _P.pair_body(12, 10, _body), _P.pair_out(12, 10, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 27)
