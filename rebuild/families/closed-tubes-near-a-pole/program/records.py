"""records.py: the numbers of one record, computed exactly from a few short ones.

A record belongs to a small box in three real parameters (centre pc, half widths h, integers in units of 2^-64) and to one zero of
eight polynomial equations in eight unknowns.  The table keeps the box, the zero at the centre to six digits, and sixteen radii.
This file finds the zero to more than sixty digits (Newton's method with integers in units of 2^-256) and, from there on with exact
integer arithmetic,
    start()   x0 = the zero and y0 = the inverse of the Jacobian matrix at the centre, both rounded to units of 2^-64
    digits()  the eight unknowns as polynomials of degree 6 in the three parameters: six steps of Newton's method for polynomials
              whose coefficients are integers in units of 2^-64, every product rounded down.  Lean's kernel repeats the same steps.
Only the standard library is needed; if gmpy2 or python-flint is installed, their long integers are used and the program is several times faster."""
from fractions import Fraction
try:
    from gmpy2 import mpz as _Z
except ImportError:
    try:
        from flint import fmpz as _Z
    except ImportError:
        _Z = int

SCALE = 64      # coefficients are integers in units of 2^-64
WIDTH = 192     # bits of one coefficient in a packed polynomial
FINE = 256      # units of 2^-256 for the zero

# ---------------------------------------------------------------- the equations, as a straight-line program


class _Prog:
    """instructions: ('v', i) variable, ('c', re, im) constant, ('a', x, y) sum, ('s', x, y) difference, ('m', x, y) product, ('n', x) minus, ('k', x, re, im) times a constant, ('p', x, n) power; equal instructions are kept once"""

    def __init__(self):
        self.pr, self.ix = [], {}

    def let(self, t):
        if t not in self.ix:
            self.ix[t] = len(self.pr)
            self.pr.append(t)
        return _Reg(self, self.ix[t])

    def var(self, i):
        return self.let(('v', i))

    def cst(self, a, b=0):
        return self.let(('c', a, b))


class _Reg:
    def __init__(self, g, i):
        self.g, self.i = g, i

    def w(self, o):
        return o if isinstance(o, _Reg) else self.g.cst(o)

    def __add__(a, b):
        return a.g.let(('a', a.i, a.w(b).i))
    __radd__ = __add__

    def __sub__(a, b):
        return a.g.let(('s', a.i, a.w(b).i))

    def __rsub__(a, b):
        return a.g.let(('s', a.w(b).i, a.i))

    def __mul__(a, b):
        return a.g.let(('k', a.i, b, 0)) if isinstance(b, int) else a.g.let(('m', min(a.i, b.i), max(a.i, b.i)))
    __rmul__ = __mul__

    def __neg__(a):
        return a.g.let(('n', a.i))

    def __pow__(a, n):
        return a if n == 1 else a.g.let(('p', a.i, n))

    def I(a):
        return a.g.let(('k', a.i, 0, 1))


_rows = {}


def equations(kind, sg):
    """(program, registers of the eight equations) for one kind of solution near the end of the curve.  Parameters: the real and the imaginary part of p and s; unknowns a, r2, r3 and five more, scaled so that they stay finite at p = 0:
    kind A  e = p^3 E, d12 = p^3 D12, d23 = p^2 D23              kind B  f = p^3 F, d13 = p^3 D13, d23 = p^2 D23
    kind C  e = sg a + p^2 h, d12 = D12/p, d23 = D23/p           kind D2  M f = sg L a + p^2 h, d13 = D13/p, d23 = D23/p           kind D1  M f = sg L e + p^2 h, d23 = D23/p^2"""
    k = (kind, sg)
    if k in _rows:
        return _rows[k]
    G = _Prog()
    U_, V_, s = [G.var(i) for i in range(3)]
    a, r2, r3 = [G.var(3 + i) for i in range(3)]
    u = [G.var(6 + i) for i in range(5)]
    p, pb = U_ + V_.I(), U_ - V_.I()
    it = (s ** 3).I()
    cp, cm = 1 + it, 1 - it
    p2, pb2 = p ** 2, pb ** 2
    L, M, Lb, Mb = 1 + p2, 1 - p2, 1 + pb2, 1 - pb2
    L2, M2, a2 = L ** 2, M ** 2, a ** 2
    Lb2, Mb2 = Lb ** 2, Mb ** 2
    L4, M4, a4 = L2 ** 2, M2 ** 2, a2 ** 2
    La = L * a
    La2 = La ** 2
    p3 = p2 * p
    p6 = p3 ** 2
    R = [a * (cp * M - cm * (r2 * L)) + M * (cm * r3), L2 + r2 * M2 + r3 * La2, (Lb2 + r2 * Mb2) * (cm * Mb - cp * (r2 * Lb)) ** 2 + r3 ** 3 * (cp * (Mb * Lb)) ** 2]
    r3_ = lambda d12, e2: d12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * e2
    r4_ = lambda d13, Mf2: d13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * Mf2
    if kind == 'A':
        E, f, D12, d13, D23 = u
        E2, f2 = E ** 2, f ** 2
        Mf2 = M2 * f2
        e2 = p6 * E2
        R += [L2 * (r3 * a2 + (p6 * p3) * (E2 * E)) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * (e2 - a2)) - a2 * E2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (E2 * Mf2),
              d13 ** 3 * (E2 * (L4 * a4 - M2 * Mf2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D12 ** 3 * (M2 * Mf2 * (e2 - a4)))]
    elif kind == 'B':
        e, F, d12, D13, D23 = u
        e2, F2 = e ** 2, F ** 2
        MF2 = M2 * F2
        Mf2 = p6 * MF2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * ((p6 * p3) * (MF2 * F)), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * (Mf2 - La2)) - La2 * MF2, 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * MF2),
              d12 ** 3 * (M2 * MF2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'C':
        h, f, D12, d13, D23 = u
        ph = p2 * h
        e = a * sg + ph
        m = h * (a * (2 * sg) + ph)
        e2, f2 = e ** 2, f ** 2
        Mf2 = M2 * f2
        R += [L2 * (r3 * a2 + e2 * e) + r2 * (Mf2 * f), D12 ** 2 * ((a2 - 1) * m) - a2 * e2, r4_(d13, Mf2), 4 * (D23 ** 2 * (Mf2 - L2 * e2)) - L2 * (e2 * Mf2),
              D12 ** 3 * (M2 * Mf2 * (e2 - a4)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * Mf2)))]
    elif kind == 'D2':
        e, h, d12, D13, D23 = u
        ph = p2 * h
        F = La * sg + ph
        m = h * (La * (2 * sg) + ph)
        e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), D13 ** 2 * ((La2 - M2) * m) - La2 * F2, 4 * (D23 ** 2 * (F2 - L2 * e2)) - L2 * (e2 * F2),
              D13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) - D23 ** 3 * (a4 * (L4 * e2 - M2 * F2)) + p3 * (d12 ** 3 * (M2 * F2 * (e2 - a4)))]
    elif kind == 'D1':
        e, h, d12, d13, D23 = u
        ph = p2 * h
        Le = L * e
        F = Le * sg + ph
        m = h * (Le * (2 * sg) + ph)
        e2, F2 = e ** 2, F ** 2
        R += [M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F), r3_(d12, e2), r4_(d13, F2), 4 * (D23 ** 2 * m) - L2 * (e2 * F2),
              p2 ** 2 * (d13 ** 3 * (e2 * (L4 * a4 - M2 * F2)) + d12 ** 3 * (M2 * F2 * (e2 - a4))) - D23 ** 3 * (a4 * (4 * (L2 * e2) - M2 * m))]
    else:
        raise ValueError(kind)
    _rows[k] = ([tuple(t) for t in G.pr], [r.i for r in R])
    return _rows[k]


# ---------------------------------------------------------------- the zero, complex numbers as pairs of integers in units of 2^-256

def _mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) >> FINE, (x[0] * y[1] + x[1] * y[0]) >> FINE)


def _inv(x):
    n = x[0] * x[0] + x[1] * x[1]
    return ((x[0] << (2 * FINE)) // n, (-x[1] << (2 * FINE)) // n)


def _add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _values(prog, env):
    """values of all registers and their derivatives by the eight unknowns (variables 3 to 10)"""
    one, nil = (_Z(1) << FINE, _Z(0)), (_Z(0), _Z(0))
    R, D = [], []
    for t in prog:
        c = t[0]
        if c == 'v':
            v = env[t[1]]
            d = [one if j + 3 == t[1] else None for j in range(8)]
        elif c == 'c':
            v, d = (_Z(t[1]) << FINE, _Z(t[2]) << FINE), [None] * 8
        elif c in 'as':
            f = _add if c == 'a' else _sub
            v = f(R[t[1]], R[t[2]])
            d = [None if x is None and y is None else f(x or nil, y or nil) for x, y in zip(D[t[1]], D[t[2]])]
        elif c == 'm':
            x, y = R[t[1]], R[t[2]]
            v = _mul(x, y)
            d = [None if a is None and b is None else _add(_mul(a, y) if a else nil, _mul(x, b) if b else nil) for a, b in zip(D[t[1]], D[t[2]])]
        elif c == 'n':
            v = (-R[t[1]][0], -R[t[1]][1])
            d = [None if a is None else (-a[0], -a[1]) for a in D[t[1]]]
        elif c == 'k':
            k = lambda a: (a[0] * t[2] - a[1] * t[3], a[0] * t[3] + a[1] * t[2])
            v = k(R[t[1]])
            d = [None if a is None else k(a) for a in D[t[1]]]
        else:
            x = R[t[1]]
            q = x
            for _ in range(t[2] - 2):
                q = _mul(q, x)
            v = _mul(q, x)
            q = (q[0] * t[2], q[1] * t[2])
            d = [None if a is None else _mul(q, a) for a in D[t[1]]]
        R.append(v)
        D.append(d)
    return R, D


def _solve(A, B):
    """A X = B for complex matrices, Gauss with the largest pivot; the rows are first divided by their largest entry"""
    n = len(A)
    M = []
    for i in range(n):
        m = max(max(abs(x[0]), abs(x[1])) for x in A[i])
        M.append([((x[0] << FINE) // m, (x[1] << FINE) // m) for x in A[i] + B[i]])
    for c in range(n):
        q = max(range(c, n), key=lambda i: M[i][c][0] ** 2 + M[i][c][1] ** 2)
        M[c], M[q] = M[q], M[c]
        v = _inv(M[c][c])
        M[c] = [None] * c + [_mul(v, x) for x in M[c][c:]]
        for i in range(n):
            if i != c and M[i][c] is not None and (M[i][c][0] or M[i][c][1]):
                w = M[i][c]
                M[i] = M[i][:c] + [_sub(x, _mul(w, y)) for x, y in zip(M[i][c:], M[c][c:])]
    return [M[i][n:] for i in range(n)]


def start(kind, sg, pc, seed):
    """x0, y0 from the centre and the rough zero (sixteen decimal numbers: real and imaginary parts)"""
    prog, out = equations(kind, sg)
    P = [(_Z(v) << (FINE - SCALE), _Z(0)) for v in pc]
    U = [(_dec(seed[2 * j]), _dec(seed[2 * j + 1])) for j in range(8)]
    nil, one = (_Z(0), _Z(0)), (_Z(1) << FINE, _Z(0))
    for step in range(12):
        R, D = _values(prog, P + U)
        J = [[x or nil for x in D[o]] for o in out]
        d = _solve(J, [[(-R[o][0], -R[o][1])] for o in out])
        U = [_add(x, y[0]) for x, y in zip(U, d)]
        if max(max(abs(y[0][0]), abs(y[0][1])) for y in d) < 1 << (FINE - 150):
            break
    else:
        raise ValueError('no zero near the seed')
    R, D = _values(prog, P + U)
    Y = _solve([[x or nil for x in D[o]] for o in out], [[one if i == j else nil for j in range(8)] for i in range(8)])
    r = lambda x: tuple(int((v + (1 << (FINE - SCALE - 1))) >> (FINE - SCALE)) for v in x)
    return [r(x) for x in U], [[r(x) for x in w] for w in Y]


def _dec(t):
    """a decimal number as an integer in units of 2^-256"""
    return _Z(int(Fraction(t) * (1 << FINE)))


# ---------------------------------------------------------------- polynomials of degree 0 to 6 in the three parameters, packed into one integer

_STRIDE = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71)}      # places of y and z against x: no two monomials of a product meet in the wrong place
MONO = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(a, b, d - a - b) for d in range(2, 7) for a in range(d, -1, -1) for b in range(d - a, -1, -1)]      # the order in which Lean keeps the 84 coefficients


class _Kit:
    def __init__(self, D):
        self.D, (w2, w3) = D, _STRIDE[D]
        self.pos = {(a, b, c): a + w2 * b + w3 * c for a in range(D + 1) for b in range(D + 1 - a) for c in range(D + 1 - a - b)}
        n = 2 * (D * w3 + 1) - 1
        self.half = _Z(sum(1 << (WIDTH * i + WIDTH - 1) for i in range(n)))
        self.mask = _Z(sum(((1 << (WIDTH - SCALE)) - 1) << (WIDTH * p) for p in self.pos.values()))
        self.off = _Z(sum(1 << (WIDTH * p + WIDTH - 1 - SCALE) for p in self.pos.values()))
        self.oin = _Z(sum(1 << (WIDTH * i + WIDTH - 1) for i in range(D * w3 + 1)))

    def keep(self, v):
        """every coefficient divided by 2^64 and rounded down, the terms of too high degree dropped"""
        return (((v + self.half) >> SCALE) & self.mask) - self.off

    def coeff(self, v, order):
        z = v + self.oin
        m = (1 << WIDTH) - 1
        return [int((z >> (WIDTH * self.pos[t])) & m) - (1 << (WIDTH - 1)) if t in self.pos else 0 for t in order]

    def pack(self, c, order):
        return _Z(sum(int(x) << (WIDTH * self.pos[t]) for x, t in zip(c, order) if x))

    def mul(self, x, y):
        a, b = x
        c, d = y
        k = self.keep(c * (a + b))
        return (k - self.keep(b * (c + d)), k + self.keep(a * (d - c)))


_kits = {}


def _kit(D):
    if D not in _kits:
        _kits[D] = _Kit(D)
    return _kits[D]


def _series(K, env, prog):
    R = []
    for t in prog:
        c = t[0]
        if c == 'v':
            r = env[t[1]]
        elif c == 'c':
            r = (_Z(t[1]) << SCALE, _Z(t[2]) << SCALE)
        elif c == 'a':
            r = _add(R[t[1]], R[t[2]])
        elif c == 's':
            r = _sub(R[t[1]], R[t[2]])
        elif c == 'm':
            r = K.mul(R[t[1]], R[t[2]])
        elif c == 'n':
            r = (-R[t[1]][0], -R[t[1]][1])
        elif c == 'k':
            x = R[t[1]]
            r = (x[0] * t[2] - x[1] * t[3], x[1] * t[2] + x[0] * t[3])
        else:
            x = r = R[t[1]]
            for _ in range(t[2] - 1):
                r = K.mul(r, x)
        R.append(r)
    return R


def digits(kind, sg, pc, h, x0, y0):
    """sixteen lists of 84 integers: the coefficients of the real and imaginary part of each unknown"""
    prog, out = equations(kind, sg)
    X = [(_Z(a), _Z(b)) for a, b in x0]
    Y = [[(_Z(a), _Z(b)) for a, b in w] for w in y0]
    for i in range(1, 7):
        K, old = _kit(i), _kit(i - 1)
        order = [t for t in MONO if sum(t) < i]
        X = [tuple(K.pack(old.coeff(v, order), order) for v in x) for x in X]
        ax = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        env = [(_Z(pc[j]) + (_Z(h[j]) << (WIDTH * K.pos[ax[j]])), _Z(0)) for j in range(3)] + X
        V = _series(K, env, prog)
        N = []
        for a in range(8):
            s = (_Z(0), _Z(0))
            for j in range(8):
                if Y[a][j][0] or Y[a][j][1]:
                    s = _add(s, K.mul(Y[a][j], V[out[j]]))
            N.append(_sub(X[a], s))
        X = N
    K = _kit(6)
    return [K.coeff(v, MONO) for x in X for v in x]


def packed(D):
    """width and the eight pairs of long integers that Lean reads: coefficient d is stored as 2|d| + (1 if d < 0)"""
    w = max(2, max(abs(d).bit_length() for v in D for d in v) + 1)
    w = (w + 7) // 8 * 8

    def one(v):
        x = 0
        for i, d in enumerate(v):
            x |= (2 * abs(d) + (1 if d < 0 else 0)) << (w * i)
        return x
    return w, [(one(D[2 * j]), one(D[2 * j + 1])) for j in range(8)]
