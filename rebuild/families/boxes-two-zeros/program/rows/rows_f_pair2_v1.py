"""Doubled system of the far chart rows_e3f_v1.py (11 unknowns, pivot 2)."""
import importlib.util as _u, sys, os as _os
_D = _os.path.dirname(_os.path.abspath(__file__))
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'kit'))
import pair_lib_v1 as _P
_s = _u.spec_from_file_location("_base_rows", _os.path.join(_D, 'rows_e3f_v1.py')); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 22, 3, getattr(_B, "PARAMS", ("p0", "p1", "p2"))
_body, _outB = _P.G.chart_body(_B, 11)
BODY, OUTB = _P.pair_body(11, 2, _body), _P.pair_out(11, 2, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 25)
