"""Rows of the pair system, class mix3."""
import importlib.util
import os
_s = importlib.util.spec_from_file_location('rows_pair', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rows_pair.py'))
_B = importlib.util.module_from_spec(_s)
_s.loader.exec_module(_B)
NX = _B.NX
NP = _B.NP
PARAMS = _B.PARAMS
XNAMES = _B.XNAMES

def rows(x, p):
    return _B.rows_cls(x, p, 'mix3')
