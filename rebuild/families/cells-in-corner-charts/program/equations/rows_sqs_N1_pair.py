"""pair rows of rows_sqs_N1.py (N = 11, J = 10)"""
import importlib.util as _u, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pair_lib_v1 as _P
_s = _u.spec_from_file_location("_base_rows", os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rows_sqs_N1.py')); _B = _u.module_from_spec(_s); _s.loader.exec_module(_B)
NX, NP, PARAMS = 22, 3, getattr(_B, "PARAMS", ("p0", "p1", "p2"))
_body, _outB = _P.G.chart_body(_B, 11)
BODY, OUTB = _P.pair_body(11, 10, _body), _P.pair_out(11, 10, _body, _outB)


def rows(x, p): return _P.replay(BODY, OUTB, x, p, 25)
