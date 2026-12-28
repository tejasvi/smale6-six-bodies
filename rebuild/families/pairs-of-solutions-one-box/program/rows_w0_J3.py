"""rows_w0_J3"""

import json as _j
import os as _o
import sys as _s
_s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__)))
import pair_lib_v1 as _P
_s.set_int_max_str_digits(0)
_C = _j.load(open(_o.path.join(_o.path.dirname(_o.path.abspath(__file__)), 'pairbody_w0_J3.json')))
BODY = [tuple(t) for t in _C['body']]
OUTB = list(_C['outB'])
NX = int(_C['N'])


def rows(x, p): return _P.replay(BODY, OUTB, x, p, NX + 3)
