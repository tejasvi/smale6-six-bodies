"""nz_w0M_v1"""
import importlib.util as _u
import os
_s = _u.spec_from_file_location('nz_w0S_v1', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nz_w0S_v1.py'))
_S = _u.module_from_spec(_s)
_s.loader.exec_module(_S)
NX = 8
SG = int(os.environ.get('NZ_SG', '1'))


def nz(x, p):
    q = _S.base(x, p)
    return [q['N2'] * SG, q['D1'], q['C23']]
