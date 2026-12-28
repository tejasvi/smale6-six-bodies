"""poly.py: exact integer arithmetic with complex polynomials of degree at most 4 in three variables u0, u1, u2 from [-1, 1], with a bound for the error.

A value is  P(u) + r : P has 35 complex coefficients, whole numbers in units 2^-64; r bounds the distance of the true value from P on the box, in the same unit.
The 35 real parts are packed into one large integer x (256 bits a coefficient), the imaginary parts into y; so one product of integers multiplies two polynomials.
This is the same calculation, step by step, as the one that Lean's kernel does in EBLeaf.Fine (type T4). Therefore a box that passes here passes there.
"""
import math

W, NS = 256, 209                       # bits a slot, number of slots of a product
ONE_ = 1 << 64                         # the number 1
LIM, LIM2 = 1 << 120, 1 << 236         # limits below which no slot overflows
HALF = 1 << 255
MON = sorted([(i, j, k) for i in range(5) for j in range(5) for k in range(5) if i + j + k <= 4], key=lambda m: (sum(m), tuple(-t for t in m)))
SLOT = [21 * (i + j + k) + j + 5 * k for i, j, k in MON]
DEG = [e // 21 for e in SLOT]
OFF = sum(HALF << (W * e) for e in range(NS))
OFFL = sum(HALF << (W * e) for e in range(105))


def pack(cs):
    return sum(c << (W * e) for c, e in zip(cs, SLOT) if c)


def digits(x):
    b = (x + OFFL).to_bytes(32 * 105 + 1, 'little')
    return [int.from_bytes(b[32 * e:32 * e + 32], 'little') - HALF for e in SLOT]


def reduce(x):
    """divide every coefficient of a product by 2^64 (rounded down) and drop the degrees above 4"""
    b = (x + OFF).to_bytes(32 * NS + 1, 'little')
    return sum(((int.from_bytes(b[32 * e + 8:32 * e + 32], 'little')) - (1 << 191)) << (W * e) for e in SLOT)


def hyp(a, b):
    """a whole number above sqrt(a^2 + b^2)"""
    if a <= b:
        return b + ((242 * a) >> 10) + 1 if 2 * a <= b else ((842 * b + 607 * a) >> 10) + 1
    return a + ((242 * b) >> 10) + 1 if 2 * b <= a else ((842 * a + 607 * b) >> 10) + 1


class T4:
    __slots__ = ('x', 'y', 'm', 'r', 'ok', '_n', '_d')

    def __init__(s, x, y, m, r, ok=True):
        s.x, s.y, s.m, s.r, s.ok, s._n, s._d = x, y, m, r, ok, None, None

    def add(a, b):
        return T4(a.x + b.x, a.y + b.y, a.m + b.m, a.r + b.r, a.ok and b.ok)

    def neg(a):
        return T4(-a.x, -a.y, a.m, a.r, a.ok)

    def sub(a, b):
        return T4(a.x - b.x, a.y - b.y, a.m + b.m, a.r + b.r, a.ok and b.ok)

    def times(a, k):
        return T4(k * a.x, k * a.y, k * a.m, k * a.r, a.ok)

    def dg(a):
        if a._d is None:
            a._d = (digits(a.x), digits(a.y))
        return a._d

    def norms(a):
        """bound of the whole polynomial, and of its parts of degree >= 1, 2, 3, 4"""
        if a._n is None:
            dx, dy = a.dg()
            sx = sy = 0
            u = [0] * 6
            for d, x, y in zip(DEG, dx, dy):
                p = x if x >= 0 else -x - 1
                q = y if y >= 0 else -y - 1
                sx += p
                sy += q
                u[d] += p + q + 2
            for k in (3, 2, 1):
                u[k] += u[k + 1]
            a._n = (hyp(sx + 35, sy + 35), u[1], u[2], u[3], u[4])
        return a._n

    @property
    def small(a):
        return a.m < LIM

    def mul(a, b):
        x = a.x * b.x - a.y * b.y
        y = a.x * b.y + a.y * b.x
        na, a1, a2, a3, a4 = a.norms()
        nb, b1, b2, b3, b4 = b.norms()
        t = (a1 - a2) * b4 + (a2 - a3) * b3 + (a3 - a4) * b2 + a4 * b1
        return T4(reduce(x), reduce(y), ((na * nb) >> 62) + 1, ((t + (na * b.r + (nb + b.r) * a.r)) >> 64) + 51, a.ok and b.ok and a.small and b.small and na * nb <= LIM2)

    def bound(a):
        return a.norms()[0] + a.r

    @property
    def sure(a):
        return a.ok and a.small

    def wide(a, r):
        return T4(a.x, a.y, a.m, a.r + r, a.ok)

    def guard(a, g):
        return T4(a.x, a.y, a.m, a.r, a.ok and g)

    def centre(a):
        dx, dy = a.dg()
        return dx[0], dy[0]


def const(p, q, r):
    return T4(p, q, abs(p) + abs(q), r)


ONE = const(ONE_, 0, 0)


def poly(xs, ys, r):
    return T4(pack(xs), pack(ys), sum(abs(v) for v in xs) + sum(abs(v) for v in ys), r)


def inverse(s, n):
    """n is close to 1/s: the same polynomial with a radius that contains 1/s"""
    d = s.mul(n).sub(ONE)
    e = d.bound()
    r = (n.bound() * e) // (ONE_ - e if ONE_ > e else 1) + 1
    return n.wide(r).guard(d.sure and n.sure and e < ONE_)


def scale(a, e, f):
    """a times the constant (e + i f) / 2^64"""
    s = abs(e) + abs(f)
    return T4(reduce(e * a.x - f * a.y), reduce(e * a.y + f * a.x), ((s * a.m) >> 64) + 1, ((s * a.r) >> 64) + 51, a.ok and s * a.m <= LIM2)


def conj(a):
    return T4(a.x, -a.y, a.m, a.r, a.ok)


def times_i(a):
    return T4(-a.y, a.x, a.m, a.r, a.ok)


def cube(a):
    return a.mul(a).mul(a)


def low(a):
    """a lower bound of the real part on the box, in units 2^-64, doubled"""
    dx, _ = a.dg()
    s = sum(x if x >= 0 else -x - 1 for x in dx)
    return 2 * max(dx[0], 0) - s - 35 - a.r


def near_inverse(s, k=3):
    """approximate inverse: the constant 1/s(0), then k steps of Newton"""
    x, y = s.centre()
    n2 = x * x + y * y
    if n2 == 0:
        return ONE

    def q(v):
        return (1 if v > 0 else -1) * ((abs(v) << 128) // n2)
    n = const(q(x), q(-y), 0)
    for _ in range(k):
        n = n.mul(ONE.times(2).sub(s.mul(n)))
    return T4(n.x, n.y, n.m, 0, n.ok)


__all__ = ['T4', 'ONE', 'ONE_', 'MON', 'hyp', 'const', 'poly', 'inverse', 'near_inverse', 'scale', 'conj', 'times_i', 'cube', 'low', 'math']
