import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import json
import os
SC = float(2 ** 80)
R7 = json.load(open(os.environ.get('NPNP_ROWS', (_ROOT + '/pair/data/rows/rows_PNb.json'))))['rows']


def ev(t, env, memo=None):
    op = t[0]
    if op == 'var':
        return env[t[1]]
    if op == 'cst':
        re, im = t[1] / SC, t[2] / SC
        return complex(re, im) if im != 0 else re
    if op == 'add':
        return ev(t[1], env) + ev(t[2], env)
    if op == 'sub':
        return ev(t[1], env) - ev(t[2], env)
    if op == 'mul':
        return ev(t[1], env) * ev(t[2], env)
    if op == 'neg':
        return -ev(t[1], env)
    raise ValueError(op)


class P2:
    pass
    __slots__ = ('a', 'b', 'Q')

    def __init__(s, a, b, Q):
        s.a, s.b, s.Q = a, b, Q

    def _c(s, o):
        return o if isinstance(o, P2) else P2(o, None, s.Q)

    def __add__(s, o):
        o = s._c(o)
        return P2(s.a + o.a, o.b if s.b is None else s.b if o.b is None else s.b + o.b, s.Q)

    def __radd__(s, o):
        return s._c(o) + s

    def __sub__(s, o):
        o = s._c(o)
        return P2(s.a - o.a, (None if o.b is None else -o.b) if s.b is None else s.b if o.b is None else s.b - o.b, s.Q)

    def __rsub__(s, o):
        return s._c(o) - s

    def __neg__(s):
        return P2(-s.a, None if s.b is None else -s.b, s.Q)

    def __mul__(s, o):
        o = s._c(o)
        if s.b is None and o.b is None:
            return P2(s.a * o.a, None, s.Q)
        if o.b is None:
            return P2(s.a * o.a, s.b * o.a, s.Q)
        if s.b is None:
            return P2(s.a * o.a, s.a * o.b, s.Q)
        bb = s.b * o.b
        if len(s.Q) == 1:
            return P2(s.a * o.a + s.Q[0] * bb, s.a * o.b + s.b * o.a, s.Q)
        return P2(s.a * o.a - s.Q[0] * bb, (s.a * o.b + s.b * o.a) - s.Q[1] * bb, s.Q)

    def __rmul__(s, o):
        return s._c(o) * s


def rows_cvD(x, p):
    pass
    Q = (x[11],)
    one = 1.0
    z = [P2(x[0], None, Q), P2(x[1], None, Q)] + [P2(x[j], x[5 + j], Q) for j in range(2, 6)] + [P2(x[6], one, Q)]
    env = [P2(p[0], None, Q), P2(p[1], None, Q), P2(p[2], None, Q)] + z
    out = [ev(R7[0], env).a, ev(R7[1], env).a]
    for r in range(2, 7):
        e = ev(R7[r], env)
        out += [e.a, e.b]
    return out


def rows_lift(x, p):
    pass
    Q = (x[6], x[11])
    z = [P2(x[0], None, Q), P2(x[1], None, Q)] + [P2(x[j], x[5 + j], Q) for j in range(2, 6)] + [P2(0.0, 1.0, Q)]
    env = [P2(p[0], None, Q), P2(p[1], None, Q), P2(p[2], None, Q)] + z
    out = [ev(R7[0], env).a, ev(R7[1], env).a]
    for r in range(2, 7):
        e = ev(R7[r], env)
        out += [e.a, e.b]
    return out


def lift_to_cvD(L):
    pass
    F0, F1 = L[6], L[11]
    m = -F1 / 2
    B = L[7:11]
    return [L[0], L[1]] + [L[j] + B[j - 2] * m for j in range(2, 6)] + [m] + list(B) + [F1 * F1 / 4 - F0]


def pair_to_cvD(z1, z2):
    pass
    d = [(a - b) / 2 for a, b in zip(z1, z2)]
    c = [(a + b) / 2 for a, b in zip(z1, z2)]
    return [c[0], c[1]] + c[2:7] + [d[j] / d[6] for j in range(2, 6)] + [d[6] * d[6]]


def cvD_to_lift(X):
    c, v, D = X[:7], X[7:11], X[11]
    F1 = -2 * c[6]
    return [c[0], c[1]] + [c[j] - v[j - 2] * c[6] for j in range(2, 6)] + [c[6] * c[6] - D] + list(v) + [F1]
