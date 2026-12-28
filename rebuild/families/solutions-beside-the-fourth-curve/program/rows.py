"""rows.py: the systems of equations as straight-line programs (the lists prog.. and out.. of the Lean modules GCH.ProgsA2V1, GCHS.ProgsV1, GCHS.ProgsABV1, SP36.ProgsV1, SPF.ProgsV1, SPG.BaseV1).

ORDINARY SOLUTIONS beside the fourth curve. Parameters rho2, rho3, s and q (complex; at a solution q^2 = g = x2 - x3, either sign).
Base equations (x2 = 1 / a^2, a = a2; a3 = -P / c3, P = 1 + i t + cc rho2 a, cc = 1 - i t, t = s^3, c3 = cc rho3, k3 = c3^2, P2 = P^2):
 r1  (rho2 + a^2) P2 + a^2 rho3 k3 = 0           r2  rho2 x2 e^3 + rho3 x3 f^3 = -1         (e = d25, f = d35)
 r3  d12^2 (a^2 - 1)(e^2 - a^2) = a^2 e^2         r4  d13^2 (a3^2 - 1)(f^2 - a3^2) = a3^2 f^2
 r5  d23^2 g (a^2 f^2 - a3^2 e^2) = e^2 f^2       r6  -d23^3 (e^2 a3^4 - a^4 f^2) + d13^3 e^2 (a3^4 - f^2) + d12^3 f^2 (e^2 - a^4) = 0
Kinds and their unknowns, with g as an unknown of its own:
 A  e = q^3 E, d12 = q^3 D12, d23 = q^2 D23 (a, g, E, f, D12, d13, D23)        B  f = q^3 F, d13 = q^3 D13, d23 = q^2 D23 (a, g, e, F, d12, D13, D23)
 A2, B2  the same solutions with X12 = D12 / E, X23 = D23 / E (X13 = D13 / F, X23 = D23 / F): regular where E = 0 (F = 0)
 C  e = tau a + q^2 h, d12 = D12 / q, d23 = D23 / q (a, g, h, f, D12, d13, D23)   D2  f = tau a3 + q^2 h, d13 = D13 / q, d23 = D23 / q (a, g, e, h, d12, D13, D23)
 D1  a f = sig a3 e + q^2 h, d23 = D23 / q^2 (a, g, e, h, d12, d13, D23)

THE 36 SPECIAL SOLUTIONS beside x2 = x3. Parameters rho2, d = rho3 - rho2, s, q. Letters a = a2, k = -a3 / a2, G = k^2 - 1, u = a2 / d25, v = a3 / d35:
 (1) cc rho3 a k = P   (2) k^2 a^2 + rho2 k^2 + rho3 = 0;  rho2 a / u^3 - rho3 k a / v^3 = -1;  d12^2 (a^2 - 1)(1 - u^2) = a^2;  d13^2 (k^2 a^2 - 1)(1 - v^2) = k^2 a^2;  d23^2 G (u^2 - v^2) = k^2 a^2;
 d23^3 (a^2 u^2 - k^2 a^2 v^2) + d13^3 (k^2 a^2 v^2 - 1) + d12^3 (1 - a^2 u^2) = 0
 E   u = k v (1 + G^3 H), d23 = D23 / G (a, k, v, H, d12, d13, D23)
 Da  v = sg (1 + G h), u = v (1 + w), d13 = D13 / q, d23 = D23 / q (a, k, w, h, d12, D13, D23)     Db  u = sg (1 + G h), v = u (1 + w), d12 = D12 / q, d23 = D23 / q
 Fa, Fb  the same points in plain d12, d13, d23, without q, for boxes away from x2 = x3"""
from big import Z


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
def rows_ordinary(kind, sg=1):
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
    elif kind == 'A2':
        E, f, X12, d13, X23 = u[1:]; E2, f2 = E ** 2, f ** 2; q3 = g * q; q6 = g ** 3; q9 = q3 * q6; k6 = k3 ** 2
        R += [q9 * r2 * (E2 * E) * P2 + r3 * k3 * a2 * (f2 * f) + a2 * P2, X12 ** 2 * ((a2 - 1) * (q6 * E2 - a2)) - a2, r4_(d13, f2), X23 ** 2 * (k3 * a2 * f2 - P2 * q6 * E2) - k3 * f2,
              d13 ** 3 * (P4 - k6 * f2) - E * X23 ** 3 * (q6 * E2 * P4 - k6 * a4 * f2) + k6 * q3 * (E * X12 ** 3) * f2 * (q6 * E2 - a4)]
    elif kind == 'B2':
        e, F, d12, X13, X23 = u[1:]; e2, F2 = e ** 2, F ** 2; q3 = g * q; q6 = g ** 3; q9 = q3 * q6; k6 = k3 ** 2
        R += [r2 * (e2 * e) * P2 + q9 * r3 * k3 * a2 * (F2 * F) + a2 * P2, r3_(d12, e2), X13 ** 2 * ((P2 - k3) * (k3 * q6 * F2 - P2)) - P2 * k3, X23 ** 2 * (k3 * a2 * q6 * F2 - P2 * e2) - k3 * e2,
              k6 * d12 ** 3 * (e2 - a4) - F * X23 ** 3 * (e2 * P4 - k6 * a4 * q6 * F2) + q3 * (F * X13 ** 3) * e2 * (P4 - k6 * q6 * F2)]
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
    """values and derivatives in any commutative arithmetic with +, -, *, ** (used with complex numbers in double precision and with those of big.py)"""
    R, G = [], []; z = [0] * len(der)
    for t in prog:
        c = t[0]
        if c == 'v': v = E[t[1]]; g = [1 if d == t[1] else 0 for d in der]
        elif c == 'c': v = (Z if hasattr(E[4], 'exact') else complex)(t[1], t[2]); g = z
        elif c == 'a': v = R[t[1]] + R[t[2]]; g = [x + y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 's': v = R[t[1]] - R[t[2]]; g = [x - y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 'm': v = R[t[1]] * R[t[2]]; g = [x * R[t[2]] + R[t[1]] * y for x, y in zip(G[t[1]], G[t[2]])]
        elif c == 'n': v = -R[t[1]]; g = [-x for x in G[t[1]]]
        elif c == 'k': k = (Z if hasattr(E[4], 'exact') else complex)(t[2], t[3]); v = k * R[t[1]]; g = [k * x for x in G[t[1]]]
        elif c == 'p': v = R[t[1]] ** t[2]; k = t[2] * R[t[1]] ** (t[2] - 1); g = [k * x for x in G[t[1]]]
        R.append(v); G.append(g)
    return R, G
def scale(kind, sg, q, a, a3, e, f, d12, d13, d23):
    """plain numbers of a solution -> unknowns of the chart"""
    g = q ** 2
    if kind == 'A': return [a, g, e / q ** 3, f, d12 / q ** 3, d13, d23 / q ** 2]
    if kind == 'B': return [a, g, e, f / q ** 3, d12, d13 / q ** 3, d23 / q ** 2]
    if kind == 'A2': return [a, g, e / q ** 3, f, d12 / e, d13, d23 * q / e]
    if kind == 'B2': return [a, g, e, f / q ** 3, d12, d13 / f, d23 * q / f]
    if kind == 'C': return [a, g, (e - sg * a) / q ** 2, f, d12 * q, d13, d23 * q]
    if kind == 'D2': return [a, g, e, (f - sg * a3) / q ** 2, d12, d13 * q, d23 * q]
    return [a, g, e, (a * f - sg * a3 * e) / q ** 2, d12, d13, d23 * q ** 2]


def rows_special_q(kind, sg=1):
    Gr = PG(); r2, d, s, q = [Gr.var(i) for i in range(4)]; U = [Gr.var(4 + i) for i in range(7)]; a, k = U[0], U[1]
    r3 = r2 + d; it = (s ** 3).I(); cc = 1 - it; P = 1 + it + cc * r2 * a; a2 = a ** 2; k2 = k ** 2; G = k2 - 1; ka = k * a; ka2 = k2 * a2; r3ka = r3 * ka
    R = [cc * r3ka - P, ka2 + r2 * k2 + r3]
    if kind == 'E':
        v, H, d12, d13, D23 = U[2:]; G2 = G ** 2; G3 = G2 * G; m = G3 * H; r = k + k * m; u = r * v; v2 = v ** 2; u2 = u ** 2; ra3 = r ** 3; n = H * 2 + m * H   # n = 2 H + G^3 H^2
        R += [r2 * a - r3ka * ra3 + ra3 * (v2 * v), d12 ** 2 * ((a2 - 1) * (1 - u2)) - a2, d13 ** 2 * ((ka2 - 1) * (1 - v2)) - ka2, D23 ** 2 * (v2 * (1 + k2 * G2 * n)) - ka2,
              D23 ** 3 * (ka2 * v2) * n + d13 ** 3 * (ka2 * v2 - 1) + d12 ** 3 * (1 - a2 * u2)]
    elif kind == 'Da':
        w, h, d12, D13, D23 = U[2:]; Gh = G * h; v = (Gh + 1) * sg; w1 = w + 1; u = v * w1; v2 = v ** 2; u2 = u ** 2; ww = w * 2 + w ** 2; hh = h * 2 + Gh * h; w3 = w1 ** 3     # 1 - v^2 = - G hh ; u^2 - v^2 = v^2 ww
        R += [r2 * a - r3ka * w3 + w3 * (v2 * v), d12 ** 2 * ((a2 - 1) * (G * hh + v2 * ww)) + a2, D13 ** 2 * ((ka2 - 1) * hh) + 1, D23 ** 2 * (v2 * ww) - 1,
              ka2 * (D23 ** 3 * (a2 * v2) * (ww - G) + D13 ** 3 * (ka2 * v2 - 1)) + q * G * d12 ** 3 * (1 - a2 * u2)]
    else:
        w, h, D12, d13, D23 = U[2:]; Gh = G * h; u = (Gh + 1) * sg; w1 = w + 1; v = u * w1; v2 = v ** 2; u2 = u ** 2; ww = w * 2 + w ** 2; hh = h * 2 + Gh * h; w3 = w1 ** 3     # 1 - u^2 = - G hh ; u^2 - v^2 = - u^2 ww
        R += [r2 * a * w3 - r3ka + w3 * (u2 * u), D12 ** 2 * ((a2 - 1) * k2 * hh) + 1, d13 ** 2 * ((ka2 - 1) * (G * hh + u2 * ww)) + ka2, D23 ** 2 * (u2 * ww) + 1,
              ka2 * (D23 ** 3 * (a2 * u2) * (1 - k2 - k2 * ww) + D12 ** 3 * (1 - a2 * u2)) + q * G * d13 ** 3 * (ka2 * v2 - 1)]
    return [tuple(t) for t in Gr.pr], [r.i for r in R]


def rows_special(kind, sg=1):
    if kind in ('E', 'Da', 'Db'): return rows_special_q(kind, sg)
    Gr = PG(); r2, d, s, q = [Gr.var(i) for i in range(4)]; U = [Gr.var(4 + i) for i in range(7)]; a, k, w, h, d12, d13, d23 = U
    r3 = r2 + d; it = (s ** 3).I(); cc = 1 - it; P = 1 + it + cc * r2 * a; a2 = a ** 2; k2 = k ** 2; G = k2 - 1; ka = k * a; ka2 = k2 * a2; r3ka = r3 * ka
    R = [cc * r3ka - P, ka2 + r2 * k2 + r3]; Gh = G * h; w1 = w + 1; ww = w * 2 + w ** 2; hh = h * 2 + Gh * h; w3 = w1 ** 3; Ghh = G * hh
    if kind == 'Fa':
        v = (Gh + 1) * sg; u = v * w1; v2 = v ** 2; u2 = u ** 2
        R += [r2 * a - r3ka * w3 + w3 * (v2 * v), d12 ** 2 * ((a2 - 1) * (Ghh + v2 * ww)) + a2, d13 ** 2 * ((ka2 - 1) * Ghh) + ka2, d23 ** 2 * (G * (v2 * ww)) - ka2,
              d23 ** 3 * (a2 * v2) * (ww - G) + d13 ** 3 * (ka2 * v2 - 1) + d12 ** 3 * (1 - a2 * u2)]
    else:
        u = (Gh + 1) * sg; v = u * w1; v2 = v ** 2; u2 = u ** 2
        R += [r2 * a * w3 - r3ka + w3 * (u2 * u), d12 ** 2 * ((a2 - 1) * Ghh) + a2, d13 ** 2 * ((ka2 - 1) * (Ghh + u2 * ww)) + ka2, d23 ** 2 * (G * (u2 * ww)) + ka2,
              d23 ** 3 * (a2 * u2) * (1 - k2 - k2 * ww) + d13 ** 3 * (ka2 * v2 - 1) + d12 ** 3 * (1 - a2 * u2)]
    return [tuple(t) for t in Gr.pr], [r.i for r in R]


def rows_two():
    """two unknowns a = a2 and g = x2 - x3 over the parameters rho2, d = rho3 - rho2, s"""
    G = PG(); r2, d, s = [G.var(i) for i in range(3)]; a, g = G.var(3), G.var(4); r3 = r2 + d; it = (s ** 3).I(); cc = 1 - it; P = 1 + it + cc * r2 * a; P2 = P ** 2; k3 = (cc * r3) ** 2; a2 = a ** 2; R = [(r2 + a2) * P2 + a2 * r3 * k3, g * a2 * P2 - (P2 - a2 * k3)]
    return [tuple(t) for t in G.pr], [r.i for r in R]
