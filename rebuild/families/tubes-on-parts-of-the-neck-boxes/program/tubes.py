"""Records in numbers: the tube around a root (u2, u3) and around a solution above it, over a box |s - sc| <= rs, |A - Ac| <= rA, |Tau - Uc| <= rU.

Centres and inverses are polynomials of degree 6 and dy in the three box coordinates z, found with double numbers: Newton steps from the middle of
the box out to the N x N x N points with |z| = 1 (newton.c), a discrete Fourier transform (fit.c), coefficients rounded to multiples of 2^-60. No
step is left to a library, so every processor gives the same digits."""
import ctypes
from fractions import Fraction as Fr

import equations as eq
from equations import ONE

K = [(i, j, k) for t in range(7) for i in range(t, -1, -1) for j in range(t - i, -1, -1) for k in [t - i - j]]      # the 84 monomials of degree <= 6
ORDER = sorted(K, key=lambda a: (sum(a), a[0] + 13 * a[1] + 169 * a[2]))                                             # the order in a packed number
Double, Int = ctypes.c_double, ctypes.c_int
_lib, _systems, _monomials = [None], {}, {}
# cosine and sine of 2 pi k / 32, k = 0 .. 31, as double numbers, last digits as they came out in the first run: for the points of the torus, and for the Fourier transform
CIRCLE = """0x1.0000000000000p+0 0 0x1.f6297cff75cb0p-1 0x1.8f8b83c69a60ap-3 0x1.d906bcf328d46p-1 0x1.87de2a6aea963p-2 0x1.a9b66290ea1a3p-1
          0x1.1c73b39ae68c8p-1 0x1.6a09e667f3bcdp-1 0x1.6a09e667f3bccp-1 0x1.1c73b39ae68c9p-1 0x1.a9b66290ea1a3p-1 0x1.87de2a6aea964p-2 0x1.d906bcf328d46p-1
          0x1.8f8b83c69a60dp-3 0x1.f6297cff75cb0p-1 0x1.1a62633145c07p-54 0x1.0000000000000p+0 -0x1.8f8b83c69a608p-3 0x1.f6297cff75cb0p-1
          -0x1.87de2a6aea962p-2 0x1.d906bcf328d46p-1 -0x1.1c73b39ae68c6p-1 0x1.a9b66290ea1a5p-1 -0x1.6a09e667f3bccp-1 0x1.6a09e667f3bcdp-1
          -0x1.a9b66290ea1a4p-1 0x1.1c73b39ae68c8p-1 -0x1.d906bcf328d46p-1 0x1.87de2a6aea965p-2 -0x1.f6297cff75cb0p-1 0x1.8f8b83c69a617p-3
          -0x1.0000000000000p+0 0x1.1a62633145c07p-53 -0x1.f6297cff75cb0p-1 -0x1.8f8b83c69a60ep-3 -0x1.d906bcf328d47p-1 -0x1.87de2a6aea961p-2
          -0x1.a9b66290ea1a5p-1 -0x1.1c73b39ae68c6p-1 -0x1.6a09e667f3bcep-1 -0x1.6a09e667f3bccp-1 -0x1.1c73b39ae68c8p-1 -0x1.a9b66290ea1a3p-1
          -0x1.87de2a6aea96dp-2 -0x1.d906bcf328d44p-1 -0x1.8f8b83c69a619p-3 -0x1.f6297cff75cafp-1 -0x1.a79394c9e8a0ap-53 -0x1.0000000000000p+0
          0x1.8f8b83c69a60cp-3 -0x1.f6297cff75cb0p-1 0x1.87de2a6aea967p-2 -0x1.d906bcf328d45p-1 0x1.1c73b39ae68c5p-1 -0x1.a9b66290ea1a5p-1
          0x1.6a09e667f3bcbp-1 -0x1.6a09e667f3bcep-1 0x1.a9b66290ea1a3p-1 -0x1.1c73b39ae68c8p-1 0x1.d906bcf328d44p-1 -0x1.87de2a6aea96ep-2
          0x1.f6297cff75cafp-1 -0x1.8f8b83c69a61bp-3"""
ROOTS = """0x1.0000000000000p+0 0 0x1.f6297cff75cb0p-1 0x1.8f8b83c69a60ap-3 0x1.d906bcf328d46p-1 0x1.87de2a6aea963p-2 0x1.a9b66290ea1a3p-1
          0x1.1c73b39ae68c8p-1 0x1.6a09e667f3bccp-1 0x1.6a09e667f3bcdp-1 0x1.1c73b39ae68c8p-1 0x1.a9b66290ea1a3p-1 0x1.87de2a6aea963p-2 0x1.d906bcf328d46p-1
          0x1.8f8b83c69a60ap-3 0x1.f6297cff75cb0p-1 0 0x1.0000000000000p+0 -0x1.8f8b83c69a60ap-3 0x1.f6297cff75cb0p-1 -0x1.87de2a6aea963p-2
          0x1.d906bcf328d46p-1 -0x1.1c73b39ae68c8p-1 0x1.a9b66290ea1a3p-1 -0x1.6a09e667f3bcdp-1 0x1.6a09e667f3bccp-1 -0x1.a9b66290ea1a3p-1
          0x1.1c73b39ae68c8p-1 -0x1.d906bcf328d46p-1 0x1.87de2a6aea963p-2 -0x1.f6297cff75cb0p-1 0x1.8f8b83c69a60ap-3 -0x1.0000000000000p+0 0
          -0x1.f6297cff75cb0p-1 -0x1.8f8b83c69a60ap-3 -0x1.d906bcf328d46p-1 -0x1.87de2a6aea963p-2 -0x1.a9b66290ea1a3p-1 -0x1.1c73b39ae68c8p-1
          -0x1.6a09e667f3bcdp-1 -0x1.6a09e667f3bccp-1 -0x1.1c73b39ae68c8p-1 -0x1.a9b66290ea1a3p-1 -0x1.87de2a6aea963p-2 -0x1.d906bcf328d46p-1
          -0x1.8f8b83c69a60ap-3 -0x1.f6297cff75cb0p-1 0 -0x1.0000000000000p+0 0x1.8f8b83c69a60ap-3 -0x1.f6297cff75cb0p-1 0x1.87de2a6aea963p-2
          -0x1.d906bcf328d46p-1 0x1.1c73b39ae68c8p-1 -0x1.a9b66290ea1a3p-1 0x1.6a09e667f3bccp-1 -0x1.6a09e667f3bcdp-1 0x1.a9b66290ea1a3p-1
          -0x1.1c73b39ae68c8p-1 0x1.d906bcf328d46p-1 -0x1.87de2a6aea963p-2 0x1.f6297cff75cb0p-1 -0x1.8f8b83c69a60ap-3"""


def numbers(v):
    v = list(v)
    return (Double * len(v))(*v)


def pairs(z):
    return [x for v in z for x in (v.real, v.imag)]


def product(a, b):
    """complex numbers in single steps: no compiler decides about the last digit"""
    return complex(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real)


def quotient(a, b):
    if abs(b.real) >= abs(b.imag):
        t = b.imag / b.real
        d = b.real + b.imag * t
        return complex((a.real + a.imag * t) / d, (a.imag - a.real * t) / d)
    t = b.real / b.imag
    d = b.real * t + b.imag
    return complex((a.real * t + a.imag) / d, (a.imag * t - a.real) / d)


def power(a, n):
    """a^n as the first run had it: a a with a fused step (fit.c), higher powers by plain products of a, a^2, a^4, a^8"""
    if n < 2:
        return a if n else 1 + 0j
    r, p = 1 + 0j, a
    while n:
        r = product(r, p) if n & 1 else r
        p, n = product(p, p), n // 2
    return r


def load(path):
    _lib[0] = ctypes.CDLL(path)
    c = [complex(a, b) for a, b in zip(*[iter(map(float.fromhex, CIRCLE.split()))] * 2)]
    _lib.append(numbers(pairs(c)))
    _lib.append(numbers(map(float.fromhex, ROOTS.split())))
    P = [[power(v, a) for v in c] for a in range(11)]
    P[2] = [square(v) for v in c]
    _lib.append(numbers(pairs(v for p in P for v in p)))


def square(v):
    o = (Double * 2)()
    _lib[0].square(numbers([v.real, v.imag]), o)
    return complex(o[0], o[1])


def monomials(deg):
    if deg not in _monomials:
        m = [(i, j, k) for i in range(deg + 1) for j in range(deg + 1 - i) for k in range(deg + 1 - i - j)]
        _monomials[deg] = m, (Int * (3 * len(m)))(*(x for a in m for x in a))
    return _monomials[deg]


def system(kind, r=None, c=None):
    key = kind, r, c
    if key not in _systems:
        if len(_systems) > 400:
            _systems.clear()
        _systems[key] = eq.System(2, eq.root(eq.ROOT_A if kind == 'A' else eq.ROOT_B)) if kind in 'AB' else eq.System(5, eq.CHARTS[kind], r, c)
    return _systems[key]


def newton(sysm, z, pv, steps):
    """steps Newton steps at P points; z: lists of n x P complex numbers, pv: 5 x P or 3 x P; the new z"""
    P, w, v = len(z[0]), numbers(pairs(x for row in z for x in row)), numbers(pairs(x for row in pv for x in row))
    if _lib[0].newton_steps(sysm.code, P, v, w, steps):
        raise ArithmeticError('zero pivot')
    return [[complex(w[2 * (k * P + p)], w[2 * (k * P + p) + 1]) for p in range(P)] for k in range(sysm.n)]


class Box:
    """six whole numbers over 2^60: middle and half width of s, A, Tau"""

    def __init__(self, six, N=16):
        self.N, self.P = N, N ** 3
        par = [Fr(v, ONE) for v in six]
        self.centre = tuple(float(par[i]) for i in (0, 2, 4))
        self.c, self.r, self.below = numbers(self.centre), numbers(float(par[i]) for i in (1, 3, 5)), {}


def move(root, state, a, b, steps):
    """Newton continuation of (u2, u3) and of solutions in chart h along the segment from point a to point b"""
    P = len(state[2])
    u, z = numbers(pairs(state[:2])), numbers(x for i in range(5) for row in state[2] for x in (row[i].real, row[i].imag))
    if _lib[0].segment(system(root).code, system('h', (0,) * 5, (0,) * 5).code, u, P, z, numbers(a), numbers(b), steps):
        raise ArithmeticError('zero pivot')
    return complex(u[0], u[1]), complex(u[2], u[3]), [[complex(z[2 * (i * P + q)], z[2 * (i * P + q) + 1]) for i in range(5)] for q in range(P)]


def way_out(box, sysm, start, below, keep):
    """the values on the torus and the parameters there"""
    z, pv = numbers(x for v in start for x in [v.real, v.imag] * box.P), (Double * (10 * box.P))()
    if _lib[0].way_out(sysm.code, box.N, box.c, box.r, _lib[1], below, keep, pv, z):
        raise ArithmeticError('zero pivot')
    return z, pv


def root_way(box, root, u):
    """(u2, u3) at the points of every step, once for a box"""
    if root not in box.below:
        keep = (Double * (33 * 4 * box.P))()
        box.below[root] = way_out(box, system(root), u, None, keep) + (keep,)
    return box.below[root]


def whole(v, mons, first):
    at = {a: first + i for i, a in enumerate(mons)}
    return [[int(round(v[2 * at[a] + part] * ONE)) if a in at else 0 for a in ORDER] for part in (0, 1)]


def fit(box, sysm, z, pv, deg, dy):
    """centres (n pairs of 84 whole numbers) and inverse of the matrix of derivatives (n x n pairs)"""
    n, (m, mc), (d, dc) = sysm.n, monomials(deg), monomials(dy)
    cen, inv = (Double * (2 * n * len(m)))(), (Double * (2 * n * n * len(d)))()
    if _lib[0].fit(sysm.code, box.N, pv, z, _lib[3], _lib[2], len(m), mc, deg, len(d), dc, dy, cen, inv):
        raise ArithmeticError('no inverse')
    return [whole(cen, m, k * len(m)) for k in range(n)], [whole(inv, d, k * len(d)) for k in range(n * n)]


def root_tube(box, root, u, dy):
    z, pv, _ = root_way(box, root, u)
    return fit(box, system(root), z, pv, 6, dy)


def start_in_chart(kind, z, u2, u3, centre):
    """a solution in chart h as the start in another chart"""
    x, y, h12, h13, h23 = z
    if kind == 'h':
        return [x, y, h12, h13, h23]
    if kind in 'xv':
        c12, c13, c23, X = product(h12, x), product(h13, y), product(product(h23, x), y), product(u2, x)
        return [X if kind == 'x' else quotient(1 + 0j, X), quotient(y, x), quotient(c12, u2), quotient(c13, u2), quotient(c23, x)]
    s, A, _ = centre
    m1 = s * s
    h = m1 * A
    m2 = (1 - m1) * (1 + h) / 2
    m3 = (1 - m1) * (1 - h) / 2
    a, b = product(u2, u2), product(u3, u3)
    D = product(product(product(complex(m1), a), b), b - a) - product(complex(m3 - m2), product(a, a) - product(a, b) + product(b, b))
    w = [product(D, x), quotient(quotient(y, x) + quotient(b, a), D), product(h12, x), product(h13, y), product(h23, y)]
    return [v[0] for v in newton(system('d', (0,) * 5, (0,) * 5), [[v] for v in w], [[complex(v)] for v in centre + (u2, u3)], 10)]


def tube(box, root, kind, state, z, r, c, deg, dy):
    """centres and inverse for the solution z (chart h, middle of the box) over the root (u2, u3) = state[:2]"""
    u2, u3 = state[:2]
    sysm = system(kind, r, c)
    w = [complex(v.real / 2.0 ** e, v.imag / 2.0 ** e) for v, e in zip(start_in_chart(kind, z, u2, u3, box.centre), c)]
    z, pv = way_out(box, sysm, w, root_way(box, root, (u2, u3))[2], None)
    return fit(box, sysm, z, pv, deg, dy)


# ---- whole numbers ----
def packed(v):
    """84 whole numbers as one: power of two (8 bits), width (8), count (10), then sign and size of each"""
    m = 84
    while m and v[m - 1] == 0:
        m -= 1
    v = v[:m]
    e = min([min((x & -x).bit_length() - 1 for x in v if x)] + [255]) if v else 0
    w = max([(abs(x) >> e).bit_length() for x in v] + [0]) + 1
    f = 0
    for x in reversed(v):
        f = f << w | abs(x) >> e << 1 | (x < 0)
    return e | w << 8 | m << 16 | f << 26


def disc(re, im, rad):
    """middle and radius of a disc that holds all values of a centre polynomial, with the radius rad added"""
    z = [2 * v if v >= 0 else -2 * v - 1 for v in (re[0], im[0])]
    return z + [sum(map(abs, re[1:])) + sum(map(abs, im[1:])) + rad]


BINOMIAL = [[1]]
for _n in range(1, 7):
    BINOMIAL.append([1] + [BINOMIAL[-1][_i] + BINOMIAL[-1][_i + 1] for _i in range(_n - 1)] + [1])


def carried(v, cn, hn, k):
    """a polynomial in the coordinates of the part z -> (cn + hn z) / 2^k of its box, coefficients rounded to the nearest whole number"""
    out, Q = {}, 1 << 18 * k
    rows = [[[BINOMIAL[a][j] * cn[i] ** (a - j) * hn[i] ** j for j in range(a + 1)] for a in range(7)] for i in range(3)]
    for a, x in zip(ORDER, v):
        if x:
            f = x << k * (18 - sum(a))
            for j0, v0 in enumerate(rows[0][a[0]]):
                for j1, v1 in enumerate(rows[1][a[1]]):
                    for j2, v2 in enumerate(rows[2][a[2]]):
                        out[j0, j1, j2] = out.get((j0, j1, j2), 0) + f * v0 * v1 * v2
    return [(2 * out.get(a, 0) + Q) // (2 * Q) for a in ORDER]
