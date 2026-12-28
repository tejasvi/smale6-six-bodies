# rows_fb2_F12s009375_0125t03125_0375e6.py (written by make_fb2_v1.py at s = 0.099609375, t = 0.3359375): both zeros of the fold in one box, base chart rows_fbn_F12s009375_0125t03125_0375e6.py, parameters (dl, s, t); z = c +- h v, h^2 = D, v_1 = SC_1.
import importlib.util as _u, sys as _s
_q = _u.spec_from_file_location("_base_F12s009375_0125t03125_0375e6", __file__.rsplit('/', 1)[0] + '/rows_fbn_F12s009375_0125t03125_0375e6.py'); _B = _u.module_from_spec(_q); _q.loader.exec_module(_B)
NX = 20
NP = 3
PARAMS = ('dl', 's', 't')
J = 1
SC = [64.0, 4.0, 128.0, 4.0, 0.125, 0.00048828125, 1.0, 0.00390625, 1.0, 1.0]
DD = [None]


class P:
    """a + b h with h^2 = DD[0]; b = None means 0"""
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None): s.a, s.b = a, b
    def __add__(s, o):
        if not isinstance(o, P): return P(s.a + o, s.b)
        return P(s.a + o.a, o.b if s.b is None else (s.b if o.b is None else s.b + o.b))
    __radd__ = __add__
    def __neg__(s): return P(0 - s.a, None if s.b is None else 0 - s.b)
    def __sub__(s, o):
        if not isinstance(o, P): return P(s.a - o, s.b)
        return P(s.a - o.a, s.b if o.b is None else (0 - o.b if s.b is None else s.b - o.b))
    def __rsub__(s, o): return P(o - s.a, None if s.b is None else 0 - s.b)
    def __mul__(s, o):
        if not isinstance(o, P): return P(s.a * o, None if s.b is None else s.b * o)
        e = s.a * o.a
        if s.b is not None and o.b is not None: e = e + DD[0] * (s.b * o.b)
        q = None
        if o.b is not None: q = s.a * o.b
        if s.b is not None: q = s.b * o.a if q is None else q + s.b * o.a
        return P(e, q)
    __rmul__ = __mul__


def rows(x, p):
    DD[0] = x[19]; z = []
    for k in range(10): z.append(P(x[k] * SC[k], (x[0] * 0 + SC[k]) if k == J else x[10 + (k if k < J else k - 1)] * SC[k]))
    o = _B.rows(z, [P(t) for t in p])
    return [r.a if isinstance(r, P) else r for r in o] + [(r.b if r.b is not None else x[0] * 0) if isinstance(r, P) else x[0] * 0 for r in o]
