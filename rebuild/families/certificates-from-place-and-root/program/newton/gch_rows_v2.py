"""Straight-line programs of the closing equations in scaled coordinates, and their evaluation with derivatives."""
class PG:
    """straight-line program with common subexpressions"""
    def __init__(s): s.pr = []; s.ix = {}
    def let(s, t):
        if t not in s.ix: s.ix[t] = len(s.pr); s.pr.append(t)
        return X(s, s.ix[t])
    def var(s, i): return s.let(('v', i))
    def cst(s, a, b=0): return s.let(('c', a, b))
class X:
    def __init__(s, g, i): s.g, s.i = g, i
    def w(s, o): return o if isinstance(o, X) else s.g.cst(o)
    def __add__(a, b): return a.g.let(('a', a.i, a.w(b).i))
    __radd__ = __add__
    def __sub__(a, b): return a.g.let(('s', a.i, a.w(b).i))
    def __rsub__(a, b): return a.g.let(('s', a.w(b).i, a.i))
    def __mul__(a, b): return a.g.let(('k', a.i, b, 0)) if isinstance(b, int) else a.g.let(('m', min(a.i, b.i), max(a.i, b.i)))
    __rmul__ = __mul__
    def __neg__(a): return a.g.let(('n', a.i))
    def __pow__(a, n): return a if n == 1 else a.g.let(('p', a.i, n))
    def I(a): return a.g.let(('k', a.i, 0, 1))
def rows(kind, sg=1):
    """(program, output registers); sg = tau (kinds C, D2) or sig (kind D1)"""
    G = PG(); r2, r3, s, q = [G.var(i) for i in range(4)]; u = [G.var(4)] + [G.var(6 + i) for i in range(5)]; g = G.var(5); a = u[0]; it = (s ** 3).I(); cc = 1 - it; P = 1 + it + cc * r2 * a; P2 = P ** 2; c3 = cc * r3; k3 = c3 ** 2; a2 = a ** 2; a4 = a2 ** 2; P4 = P2 ** 2; q2 = g; R = [(r2 + a2) * P2 + a2 * r3 * k3, g * a2 * P2 - (P2 - a2 * k3)]
    def r3_(d12, e2): return d12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * e2
    def r4_(d13, f2): return d13 ** 2 * ((P2 - k3) * (k3 * f2 - P2)) - P2 * k3 * f2
    if kind == 'A':
        E, f, D12, d13, D23 = u[1:]; E2, f2 = E ** 2, f ** 2; q3 = g * q; q6 = g ** 3; q9 = q3 * q6; k6 = k3 ** 2
        R += [q9 * r2 * (E2 * E) * P2 + r3 * k3 * a2 * (f2 * f) + a2 * P2, D12 ** 2 * ((a2 - 1) * (q6 * E2 - a2)) - a2 * E2, r4_(d13, f2), D23 ** 2 * (k3 * a2 * f2 - P2 * q6 * E2) - k3 * E2 * f2,
              d13 ** 3 * E2 * (P4 - k6 * f2) - D23 ** 3 * (q6 * E2 * P4 - k6 * a4 * f2) + k6 * q3 * D12 ** 3 * f2 * (q6 * E2 - a4)]
    elif kind == 'B':
        e, F, d12, D13, D23 = u[1:]; e2, F2 = e ** 2, F ** 2; q3 = g * q; q6 = g ** 3; q9 = q3 * q6; k6 = k3 ** 2
        R += [r2 * (e2 * e) * P2 + q9 * r3 * k3 * a2 * (F2 * F) + a2 * P2, r3_(d12, e2), D13 ** 2 * ((P2 - k3) * (k3 * q6 * F2 - P2)) - P2 * k3 * F2, D23 ** 2 * (k3 * a2 * q6 * F2 - P2 * e2) - k3 * e2 * F2,
              k6 * d12 ** 3 * F2 * (e2 - a4) - D23 ** 3 * (e2 * P4 - k6 * a4 * q6 * F2) + q3 * D13 ** 3 * e2 * (P4 - k6 * q6 * F2)]
    elif kind == 'C':
        h, f, D12, d13, D23 = u[1:]; e = a * sg + q2 * h; e2, f2 = e ** 2, f ** 2; k6 = k3 ** 2
        R += [r2 * (e2 * e) * P2 + r3 * k3 * a2 * (f2 * f) + a2 * P2, D12 ** 2 * ((a2 - 1) * (h * (a * (2 * sg) + q2 * h))) - a2 * e2, r4_(d13, f2), D23 ** 2 * (k3 * a2 * f2 - P2 * e2) - k3 * e2 * f2,
              k6 * D12 ** 3 * f2 * (e2 - a4) - D23 ** 3 * (e2 * P4 - k6 * a4 * f2) + q2 * q * d13 ** 3 * e2 * (P4 - k6 * f2)]
    elif kind == 'D2':
        e, h, d12, D13, D23 = u[1:]; ch = c3 * h; fh = q2 * ch - P * sg; e2, fh2 = e ** 2, fh ** 2      # fh = c3 f
        R += [c3 * r2 * (e2 * e) * P2 + r3 * a2 * (fh2 * fh) + c3 * a2 * P2, r3_(d12, e2), D13 ** 2 * ((P2 - k3) * (ch * (q2 * ch - P * (2 * sg)))) - P2 * fh2, D23 ** 2 * (a2 * fh2 - P2 * e2) - e2 * fh2,
              D13 ** 3 * e2 * (P4 - k3 * fh2) - D23 ** 3 * (e2 * P4 - k3 * a4 * fh2) + q2 * q * k3 * d12 ** 3 * fh2 * (e2 - a4)]
    elif kind == 'D1':
        e, h, d12, d13, D23 = u[1:]; ch = c3 * h; Pe = P * e; F1 = q2 * ch - Pe * sg; e2, F2 = e ** 2, F1 ** 2; m = ch * (q2 * ch - Pe * (2 * sg))                        # F1 = c3 a f
        R += [c3 * a * r2 * (e2 * e) * P2 + r3 * (F2 * F1) + c3 * (a2 * a) * P2, r3_(d12, e2), d13 ** 2 * ((P2 - k3) * (F2 - a2 * P2)) - P2 * F2, D23 ** 2 * (m * a2) - e2 * F2,
              q2 ** 2 * (d13 ** 3 * e2 * (a2 * P4 - k3 * F2) + k3 * d12 ** 3 * F2 * (e2 - a4)) - D23 ** 3 * a4 * (e2 * P4 - k3 * m)]
    return [tuple(t) for t in G.pr], [r.i for r in R]
def run(prog, E, der=()):
    """values and derivatives in any commutative arithmetic with +, -, *, ** (used with mpmath and python complex)"""
    R, G = [], []; z = [0] * len(der)
    for t in prog:
        c = t[0]
        if c == 'v': v = E[t[1]]; g = [1 if d == t[1] else 0 for d in der]
        elif c == 'c': v = complex(t[1], t[2]) if not hasattr(E[0], 'ae') else type(E[4])(t[1], t[2]); g = z
        elif c == 'a': v = R[t[1]] + R[t[2]]; g = [x + y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 's': v = R[t[1]] - R[t[2]]; g = [x - y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 'm': v = R[t[1]] * R[t[2]]; g = [x * R[t[2]] + R[t[1]] * y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 'n': v = -R[t[1]]; g = [-x for x in G[t[1]]]
        elif c == 'k': k = complex(t[2], t[3]) if not hasattr(E[0], 'ae') else type(E[4])(t[2], t[3]); v = k * R[t[1]]; g = [k * x for x in G[t[1]]]
        elif c == 'p': v = R[t[1]] ** t[2]; k = t[2] * R[t[1]] ** (t[2] - 1); g = [k * x for x in G[t[1]]]
        R.append(v); G.append(g)
    return R, G
def scale(kind, sg, q, a, a3, e, f, d12, d13, d23):
    """plain numbers of a solution -> unknowns of the chart"""
    g = q ** 2
    if kind == 'A': return [a, g, e / q ** 3, f, d12 / q ** 3, d13, d23 / q ** 2]
    if kind == 'B': return [a, g, e, f / q ** 3, d12, d13 / q ** 3, d23 / q ** 2]
    if kind == 'C': return [a, g, (e - sg * a) / q ** 2, f, d12 * q, d13, d23 * q]
    if kind == 'D2': return [a, g, e, (f - sg * a3) / q ** 2, d12, d13 * q, d23 * q]
    return [a, g, e, (a * f - sg * a3 * e) / q ** 2, d12, d13, d23 * q ** 2]
