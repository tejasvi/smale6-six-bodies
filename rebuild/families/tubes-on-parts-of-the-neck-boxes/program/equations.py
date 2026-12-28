"""The equations as graphs without repeated nodes, with all derivatives.

Parameters: s, A, Tau. Masses m1 = s^2, h = m1 A, m2 = (1 - m1)(1 + h)/2, m3 = (1 - m1)(1 - h)/2; T = 1 - m1 Tau. Two equations for (u2, u3), written
in two ways (ROOT_A, ROOT_B). Over a root (u2, u3), five equations for five unknowns, written in four charts:
  h   (x, y, h12, h13, h23)
  x   (X, K, C12, C13, G)   X = u2 x, K = y/x, C12 = h12 x / u2, C13 = h13 y / u2, G = h23 y
  v   (V, K, C12, C13, G)   V = 1/(u2 x), the others as in x
  d   (P, V, C12, C13, G)   P = D x, V = (y/x + u3^2/u2^2)/D, C12 = h12 x, C13 = h13 y, G = h23 y,  D = m1 a b (b - a) - (m3 - m2)(a^2 - a b + b^2), a = u2^2, b = u3^2
In every chart unknown j is 2^c[j] times the scaled one and equation i is multiplied by 2^r[i]. The order in which the nodes arise is part of the
program: products of double numbers are taken in this order."""
import ctypes

ONE = 1 << 60


class Graph:
    def __init__(self):
        self.nodes, self.at, self.der = [], {}, {}

    def put(self, *t):
        if t not in self.at:
            self.at[t] = len(self.nodes)
            self.nodes.append(t)
        return self.at[t]

    def cst(self, re, im=0):
        return self.put('cst', re, im)

    def two(self, e):
        return self.cst(ONE << e if e >= 0 else ONE >> -e)

    def add(self, x, y):
        return y if x is None else x if y is None else self.put('add', min(x, y), max(x, y))

    def sub(self, x, y):
        return x if y is None else self.neg(y) if x is None else self.put('sub', x, y)

    def neg(self, x):
        return None if x is None else self.put('neg', x)

    def mul(self, x, y):
        if x is None or y is None:
            return None
        one = self.at.get(('cst', ONE, 0))
        return y if x == one else x if y == one else self.put('mul', min(x, y), max(x, y))

    def smul(self, k, x):
        return None if x is None else x if k == 1 else self.neg(x) if k == -1 else self.put('smul', k, x)

    def pow(self, x, k):
        r = x
        for _ in range(k - 1):
            r = self.mul(r, x)
        return r

    def d(self, x, j):
        """derivative of node x by unknown j, None = zero"""
        if (x, j) not in self.der:
            t = self.nodes[x]
            if t[0] == 'fv':
                r = self.cst(ONE) if t[1] == j else None
            elif t[0] in ('pv', 'cst'):
                r = None
            elif t[0] == 'mul':
                r = self.add(self.mul(self.d(t[1], j), t[2]), self.mul(t[1], self.d(t[2], j)))
            elif t[0] == 'smul':
                r = self.smul(t[1], self.d(t[2], j))
            elif t[0] == 'neg':
                r = self.neg(self.d(t[1], j))
            else:
                r = (self.add if t[0] == 'add' else self.sub)(self.d(t[1], j), self.d(t[2], j))
            self.der[x, j] = r
        return self.der[x, j]


class E:
    """a node with the signs + - * **, whole numbers as factors"""

    def __init__(self, g, n):
        self.g, self.n = g, n

    def __add__(self, o):
        return E(self.g, self.g.add(self.n, o.n))

    def __sub__(self, o):
        return E(self.g, self.g.sub(self.n, o.n))

    def __neg__(self):
        return E(self.g, self.g.neg(self.n))

    def __mul__(self, o):
        if isinstance(o, int):
            return E(self.g, self.g.neg(self.g.smul(-o, self.n)) if o < 0 else self.g.smul(o, self.n))
        return E(self.g, self.g.mul(self.n, o.n))

    __rmul__ = __mul__

    def __pow__(self, k):
        return E(self.g, self.g.pow(self.n, k))


# ---- the two equations for (u2, u3); a number k behind an operation points k nodes back ----
H60 = ONE // 2
ROOT_A = ([('fv', 0), ('fv', 1), ('pv', 0), ('pv', 1), ('pv', 2), ('cst', ONE, 0), ('cst', H60, 0), ('mul', 5, 5), ('sub', 3, 1), ('mul', 6, 2),
           ('mul', 6, 3), ('sub', 6, 1), ('add', 7, 3), ('mul', 5, 1), ('mul', 8, 1), ('sub', 10, 6), ('mul', 8, 1), ('mul', 11, 1), ('cst', 0, ONE),
           ('add', 8, 1), ('sub', 9, 2), ('mul', 21, 21), ('mul', 21, 21), ('mul', 16, 4), ('mul', 10, 5), ('mul', 25, 1), ('add', 3, 1),
           ('mul', 10, 7), ('mul', 27, 1), ('add', 3, 1), ('mul', 23, 9), ('mul', 9, 1), ('mul', 18, 10), ('add', 2, 1), ('mul', 17, 13),
           ('add', 2, 1)], [29, 35])
ROOT_B = ([('cst', ONE, 0), ('cst', H60, 0), ('cst', ONE // 4, 0), ('cst', 0, 0), ('cst', 0, ONE), ('pv', 0), ('pv', 1), ('pv', 2), ('mul', 3, 3),
           ('sub', 9, 1), ('mul', 4, 2), ('add', 11, 1), ('mul', 3, 1), ('sub', 13, 3), ('mul', 5, 1), ('mul', 8, 7), ('sub', 16, 1), ('mul', 16, 5),
           ('mul', 17, 4), ('add', 15, 3), ('sub', 4, 16), ('fv', 0), ('fv', 1), ('mul', 4, 4), ('mul', 15, 15), ('mul', 16, 1), ('mul', 25, 1),
           ('mul', 20, 12), ('smul', 2, 21), ('sub', 2, 1), ('smul', 2, 30), ('smul', 6, 23), ('mul', 24, 1), ('mul', 27, 1), ('mul', 28, 1),
           ('add', 5, 1), ('mul', 7, 1), ('smul', 4, 33), ('mul', 22, 1), ('mul', 33, 1), ('smul', 3, 40), ('mul', 33, 33), ('mul', 36, 1),
           ('mul', 37, 1), ('add', 4, 1), ('mul', 6, 1), ('add', 10, 1), ('mul', 21, 1), ('mul', 36, 25), ('mul', 37, 1), ('mul', 29, 29), ('mul', 1, 1),
           ('mul', 3, 1), ('smul', 4, 30), ('mul', 46, 1), ('mul', 43, 1), ('mul', 35, 6), ('mul', 2, 1), ('add', 6, 1), ('mul', 51, 5), ('add', 13, 1),
           ('mul', 11, 1), ('add', 4, 1), ('smul', 2, 40), ('mul', 52, 1), ('mul', 53, 1), ('mul', 45, 1), ('add', 5, 1), ('mul', 60, 5), ('mul', 57, 1),
           ('add', 3, 1), ('smul', 2, 63), ('mul', 53, 1), ('mul', 61, 54), ('mul', 53, 1), ('add', 3, 1), ('mul', 62, 56), ('mul', 55, 1),
           ('add', 3, 1)], [70, 78])


def root(prog):
    def rows(g):
        v = []
        for t in prog[0]:
            if t[0] in ('fv', 'pv', 'cst'):
                v.append(g.put(*t))
            elif t[0] == 'smul':
                v.append(g.smul(t[1], v[-t[2]]))
            else:
                v.append(getattr(g, t[0])(v[-t[1]], v[-t[2]]))
        return [v[k] for k in prog[1]]
    return rows


# ---- the five equations ----
def masses(g):
    s, A, Tau = (g.put('pv', k) for k in range(3))
    half, one, mul, add, sub = g.cst(H60), g.cst(ONE), g.mul, g.add, g.sub
    m1 = mul(s, s)
    h = mul(m1, A)
    T = sub(one, mul(m1, Tau))
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    add(T, g.cst(0, ONE))
    sub(T, g.cst(0, ONE))
    return m1, m2, m3


def unknowns(g, c):
    return [g.mul(g.two(c[j]), g.put('fv', j)) for j in range(5)]


def chart_h(g, r, c):
    m1, m2, m3 = masses(g)
    one, mul, add, sub = g.cst(ONE), g.mul, g.add, g.sub
    u2, u3 = g.put('pv', 3), g.put('pv', 4)
    x, y, h12, h13, h23 = unknowns(g, c)

    def sq(e):
        return mul(e, e)

    def cube(e):
        return mul(sq(e), e)
    a, b = sq(u2), sq(u3)
    x2, y2 = sq(x), sq(y)
    G = add(mul(b, add(mul(m1, a), mul(m2, cube(x)))), mul(mul(m3, cube(y)), a))
    F2 = sub(mul(mul(sq(h12), sub(a, one)), sub(x2, a)), a)
    F3 = sub(mul(mul(sq(h13), sub(b, one)), sub(y2, b)), b)
    F4 = sub(mul(mul(sq(h23), sub(b, a)), sub(mul(a, y2), mul(b, x2))), mul(a, b))
    a2, b2 = sq(a), sq(b)
    F5 = sub(sub(mul(mul(cube(h12), x), sub(a2, x2)), mul(mul(cube(h13), y), sub(b2, y2))),
             mul(mul(mul(cube(h23), x), y), sub(mul(a2, y2), mul(b2, x2))))
    return [mul(g.two(r[i]), f) for i, f in enumerate([G, F2, F3, F4, F5])]


def nodes_of(g, r, rows):
    return [g.mul(g.two(r[i]), q.n) for i, q in enumerate(rows)]


def chart_x(g, r, c):
    m1, m2, m3 = (E(g, v) for v in masses(g))
    u2, u3 = E(g, g.put('pv', 3)), E(g, g.put('pv', 4))
    X, K, C12, C13, G = (E(g, v) for v in unknowns(g, c))
    one = E(g, g.cst(ONE))
    a, b = u2 * u2, u3 * u3
    F1 = X ** 3 * (m2 * b + m3 * a * K ** 3) + m1 * u2 ** 5 * b
    F2 = C12 ** 2 * (a - one) * (X ** 2 - a * a) - X ** 2
    F3 = a * C13 ** 2 * (b - one) * (K ** 2 * X ** 2 - a * b) - b * K ** 2 * X ** 2
    F4 = G ** 2 * (b - a) * (a * K ** 2 - b) - a * b * K ** 2
    F5 = (a * a * C12 ** 3 * K ** 2 * (u2 ** 6 - X ** 2) - a * a * C13 ** 3 * (a * b * b - K ** 2 * X ** 2)
          - G ** 3 * X ** 3 * (a * a * K ** 2 - b * b))
    return nodes_of(g, r, [F1, F2, F3, F4, F5])


def chart_v(g, r, c):
    m1, m2, m3 = (E(g, v) for v in masses(g))
    u2, u3 = E(g, g.put('pv', 3)), E(g, g.put('pv', 4))
    V, K, C12, C13, G = (E(g, v) for v in unknowns(g, c))
    one = E(g, g.cst(ONE))
    a, b = u2 * u2, u3 * u3
    F1 = (m2 * b + m3 * a * K ** 3) + m1 * u2 ** 5 * b * V ** 3
    F2 = C12 ** 2 * (a - one) * (one - a * a * V ** 2) - one
    F3 = a * C13 ** 2 * (b - one) * (K ** 2 - a * b * V ** 2) - b * K ** 2
    F4 = G ** 2 * (b - a) * (a * K ** 2 - b) - a * b * K ** 2
    F5 = (a * a * C12 ** 3 * K ** 2 * (u2 ** 6 * V ** 3 - V) - a * a * C13 ** 3 * (a * b * b * V ** 3 - K ** 2 * V)
          - G ** 3 * (a * a * K ** 2 - b * b))
    return nodes_of(g, r, [F1, F2, F3, F4, F5])


def chart_d(g, r, c):
    m1, m2, m3 = (E(g, v) for v in masses(g))
    u2, u3 = E(g, g.put('pv', 3)), E(g, g.put('pv', 4))
    a, b = u2 * u2, u3 * u3
    D = m1 * a * b * (b - a) - (m3 - m2) * (a * a - a * b + b * b)
    P, V, C12, C13, G = (E(g, v) for v in unknowns(g, c))
    rows = [
        lambda: D**2*P**3*V**3*m3*u2**6 + D**2*m1*u2**6*u3**2 - 3*D*P**3*V**2*m3*u2**4*u3**2 + 3*P**3*V*m3*u2**2*u3**4 + P**3*u3**2,
        lambda: -C12**2*D**2*u2**4 + C12**2*D**2*u2**2 + C12**2*P**2*u2**2 - C12**2*P**2 - P**2*u2**2,
        lambda: (C13**2*D**2*P**2*V**2*u2**4*u3**2 - C13**2*D**2*P**2*V**2*u2**4 - C13**2*D**2*u2**4*u3**4 + C13**2*D**2*u2**4*u3**2
                 - 2*C13**2*D*P**2*V*u2**2*u3**4 + 2*C13**2*D*P**2*V*u2**2*u3**2 + C13**2*P**2*u3**6 - C13**2*P**2*u3**4
                 - D**2*P**2*V**2*u2**4*u3**2 + 2*D*P**2*V*u2**2*u3**4 - P**2*u3**6),
        lambda: (-D**2*G**2*V**2*u2**6 + D**2*G**2*V**2*u2**4*u3**2 - D**2*V**2*u2**4*u3**2 + 2*D*G**2*V*u2**4*u3**2 - 2*D*G**2*V*u2**2*u3**4
                 + 2*D*V*u2**2*u3**4 + G**2*u2**4*u3**2 - 2*G**2*u2**2*u3**4 + G**2*u3**6 - u3**6),
        lambda: (C12**3*D**4*V**2*u2**8 - 2*C12**3*D**3*V*u2**6*u3**2 - C12**3*D**2*P**2*V**2*u2**4 + C12**3*D**2*u2**4*u3**4
                 + 2*C12**3*D*P**2*V*u2**2*u3**2 - C12**3*P**2*u3**4 + C13**3*D**2*P**2*V**2*u2**4 - C13**3*D**2*u2**4*u3**4
                 - 2*C13**3*D*P**2*V*u2**2*u3**2 + C13**3*P**2*u3**4 - D*G**3*P**3*V**2*u2**8 + 2*G**3*P**3*V*u2**6*u3**2)]
    out = []
    for i, f in enumerate(rows):
        q = f()
        out.append(g.mul(g.two(r[i]), q.n))
    return out


CHARTS = dict(h=chart_h, x=chart_x, v=chart_v, d=chart_d)
OPS = dict(fv=0, pv=1, cst=2, add=3, sub=4, neg=5, mul=6, smul=7)
Ints, Doubles = ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double)


class Code(ctypes.Structure):
    """system.h"""
    _fields_ = [('nodes', ctypes.c_int), ('n', ctypes.c_int)] + [(v, Ints) for v in ('op', 'a1', 'a2', 'equations', 'derivatives')] + [(v, Doubles) for v in ('cr', 'ci')]


class System:
    """n equations with all derivatives, and the same as a list of operations for newton.c and fit.c"""

    def __init__(self, n, rows, *arg):
        self.n, self.g = n, Graph()
        self.F = rows(self.g, *arg)
        zero = self.g.cst(0)
        self.J = [zero if d is None else d for d in (self.g.d(f, j) for f in self.F for j in range(n))]
        order = self.needed(self.F + self.J)
        pos = {v: i for i, v in enumerate(order)}
        op, a1, a2, cr, ci = ([0] * len(order) for _ in range(5))
        for i, v in enumerate(order):
            t = self.g.nodes[v]
            op[i] = OPS[t[0]]
            if t[0] == 'cst':
                cr[i], ci[i] = t[1] / ONE, t[2] / ONE
            elif t[0] == 'smul':
                cr[i], a1[i] = t[1], pos[t[2]]
            elif t[0] in ('fv', 'pv'):
                a1[i] = t[1]
            else:
                a1[i], a2[i] = pos[t[1]], pos[t[-1]]
        self.lists = [(ctypes.c_int * len(v))(*v) for v in (op, a1, a2, [pos[f] for f in self.F], [pos[f] for f in self.J])] + [(ctypes.c_double * len(v))(*v) for v in (cr, ci)]
        self.code = ctypes.byref(Code(len(order), n, *(ctypes.cast(v, t) for v, t in zip(self.lists, [Ints] * 5 + [Doubles] * 2))))

    def needed(self, outs):
        need, stack = set(), list(outs)
        while stack:
            v = stack.pop()
            if v not in need:
                need.add(v)
                t = self.g.nodes[v]
                stack += t[1:] if t[0] in ('add', 'sub', 'mul', 'neg') else t[2:] if t[0] == 'smul' else []
        return sorted(need)
