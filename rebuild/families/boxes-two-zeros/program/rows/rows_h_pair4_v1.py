"""Doubled system of the scaled far chart rows_e3h_v1.py (11 unknowns, pivot 4)."""
import os as _os; _HERE = _os.path.dirname(_os.path.abspath(__file__))
import importlib.util as _u, sys, os
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'kit'))
import pair_lib_v1 as _P
_s = _u.spec_from_file_location("_base_rows_h", os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rows_e3h_v1.py')); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 22, 3, _B.PARAMS
_body, _outB = _P.G.chart_body(_B, 11)
BODY, OUTB = _P.pair_body(11, 4, _body), _P.pair_out(11, 4, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 25)
