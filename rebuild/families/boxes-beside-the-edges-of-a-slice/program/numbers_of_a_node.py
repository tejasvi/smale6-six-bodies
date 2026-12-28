"""The four numbers of a node of a tree, out of its box (plain Python, whole numbers; only the first guess of a cube root is a floating-point number).

A box has four coordinates: two real ones (x, y) and the complex number P. On a box the third power Q3 = Q^3 of an unknown Q is a function of
x, y, P; data/charts.json says for every chart by which steps it comes out of them. Everything is a polynomial of degree 2 in the
four coordinates of the box, scaled to -1 .. 1, with ten coefficients at the scale 2^40. The ten coefficients stand in one long integer for the
real parts and in one for the imaginary parts, 144 bits each, so a product of polynomials is a product of long integers. (Lean
computes the same way; there every polynomial also has a bound for its error. The bounds are not needed to find the numbers.)

The numbers of a node: an approximate cube root q of Q3 and 1 / (3 q^2), each as real and imaginary part at the scale 2^40. At the top of a tree q comes from
the centre of Q3. Below a node whose branch is followed, q is the value at the centre of the box of the refined root of the node above.

The search took the cube roots at the top of a tree from the library of its machine, which is right to 15 or 16 digits, and rounded them. Here they
are computed exactly, so in one case of some thousands the rounded number differs by one; the tables name these cases."""
import math
SC = 1 << 40
PW = 144
MASK = (1 << PW) - 1
HALF = 1 << (PW - 1)
SH = [0, 7 * PW, 8 * PW, 10 * PW, 14 * PW, 15 * PW, 17 * PW, 16 * PW, 18 * PW, 20 * PW]     # places of 1, x, y, P, x^2, xy, xP, y^2, yP, P^2


def all10(v):
    return sum(v << s for s in SH)


BIAS = sum((1 << 140) << (k * PW) for k in range(41))                # makes every place positive before the higher terms are cut off
HIGH = all10(((1 << 104) - 1) << 40)
BACK = all10(1 << 100)
W3 = (-(1 << 39), 952205001410)                     # a third root of one


def slot0(x):
    """the constant term"""
    v = x & MASK
    return v - (1 << PW) if v >= HALF else v


def mul(a, b):
    """product, every coefficient rounded down to the scale; three products of long integers for four"""
    r, i = a
    s, j = b
    p, q = r * s, i * j
    return (((BIAS + p - q) & HIGH) >> 40) - BACK, (((BIAS + (r + i) * (s + j) - p - q) & HIGH) >> 40) - BACK


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


ONE = SC, 0


def inverse(a):
    r, i = slot0(a[0]), slot0(a[1])
    n = r * r + i * i
    y = r * SC * SC // n, -i * SC * SC // n
    u = sub(mul(y, a), ONE)
    return mul(y, add(sub(ONE, u), mul(u, u)))


def sqrt_real(a):
    y0 = math.isqrt(abs(slot0(a[0])) * SC)
    c, y = (y0, 0), (SC * SC // (2 * y0), 0)
    for _ in range(2):
        c = sub(c, mul(y, sub(mul(c, c), a)))
    return c


def cube_root(q3, q, y):
    """two Newton steps from q for z^3 = q3, y about 1 / (3 q^2)"""
    c = q
    for _ in range(2):
        c = sub(c, mul(y, sub(mul(c, mul(c, c)), q3)))
    return c


def middle(lo, hi):
    m = (lo + hi) // 2
    return m, max(hi - m, m - lo)


def norm_up(r, i):
    a, b = abs(r), abs(i)
    if a < b:
        a, b = b, a
    return a + (5 * b + 11) // 12


def run(steps, first, last, val, box):
    for k in range(first, last):
        s = steps[k]
        op = s[0]
        if op == 'mul':
            v = mul(val[s[1]], val[s[2]])
        elif op == 'add':
            v = add(val[s[1]], val[s[2]])
        elif op == 'sub':
            v = sub(val[s[1]], val[s[2]])
        elif op == 'sq':
            v = mul(val[s[1]], val[s[1]])
        elif op == 'pow3':
            v = mul(mul(val[s[1]], val[s[1]]), val[s[1]])
        elif op == 'pow5':
            t = mul(val[s[1]], val[s[1]])
            v = mul(mul(t, t), val[s[1]])
        elif op == 'neg':
            v = -val[s[1]][0], -val[s[1]][1]
        elif op == 'mulI':
            a = val[s[1]]
            v = -a[1], a[0]
        elif op == 'scale':
            a, n = val[s[1]], s[2]
            v = n * a[0], n * a[1]
        elif op == 'inv':
            v = inverse(val[s[1]])
        elif op == 'sqrtR':
            v = sqrt_real(val[s[1]])
        elif op == 'one':
            v = ONE
        elif op == 'var0':
            m, r = middle(box[0], box[1])
            v = m + (r << SH[1]), 0
        elif op == 'var1':
            m, r = middle(box[2], box[3])
            v = m + (r << SH[2]), 0
        elif op == 'varP':
            m, r = middle(box[4], box[5])
            n, t = middle(box[6], box[7])
            v = m + (norm_up(r, t) << SH[3]), n
        else:
            raise ValueError(op)
        val[k] = v


class Chart:
    """Q3 on a box; what depends on the first two coordinates alone is kept for the next box"""

    def __init__(self, steps, geometry, q3):
        self.steps, self.geometry, self.q3 = steps, geometry, q3
        self.key, self.val = None, [None] * len(steps)

    def Q3(self, box):
        k = tuple(box[:4])
        if k != self.key:
            run(self.steps, 0, self.geometry, self.val, box)
            self.key = k
        run(self.steps, self.geometry, len(self.steps), self.val, box)
        return self.val[self.q3]


def reciprocal(a, b):
    """1 / (3 c^2) for c = a + b i as whole numbers at the scale 2^40, in single double-precision steps"""
    s, t = 3.0 * a, 3.0 * b
    p, q = s * a - t * b, s * b + t * a
    if abs(p) >= abs(q):
        r = q / p
        d = p + q * r
        u, v = 1.0 / d, -r / d
    else:
        r = p / q
        d = p * r + q
        u, v = r / d, -1.0 / d
    return round(u * SC), round(v * SC)


T = 100                                             # working scale of the cube root


def first(q3):
    """at the top of a tree: the cube root of the centre of Q3 with argument between -60 and 60 degrees, exact to the last place; a floating-point value is only the start"""
    r, i = slot0(q3[0]), slot0(q3[1])
    m, a = math.hypot(r, i), math.atan2(i, r) / 3.0
    m = (m / SC) ** (1.0 / 3.0)
    x, y = int(m * math.cos(a) * 2.0 ** 60) << (T - 60), int(m * math.sin(a) * 2.0 ** 60) << (T - 60)
    zr, zi = r << (T - 40), i << (T - 40)
    for _ in range(3):
        sr, si = (x * x - y * y) >> T, (2 * x * y) >> T
        fr, fi = ((sr * x - si * y) >> T) - zr, ((sr * y + si * x) >> T) - zi
        n = 3 * (sr * sr + si * si)
        x -= ((fr * sr + fi * si) << T) // n
        y -= ((fi * sr - fr * si) << T) // n
    h = 1 << (T - 41)
    return ((x + h) >> (T - 40), (y + h) >> (T - 40)), reciprocal(x / (1 << T), y / (1 << T))


def next_one(root):
    """below a node whose branch is followed"""
    r, i = slot0(root[0]), slot0(root[1])
    return (r, i), reciprocal(r / SC, i / SC)


def three(r):
    """the root and its two companions"""
    return r, mul(W3, r), mul((W3[0], -W3[1]), r)
