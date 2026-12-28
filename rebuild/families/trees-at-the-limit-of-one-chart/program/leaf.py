"""leaf.py: the numbers of one leaf of a tree at the limit of the chart, out of its box alone, in whole numbers k that stand for k / 2^36.

At the limit the unknowns a, b, c, d, e are square roots: a^2 = 4 / (i - x2), b^2 = 4 / (-i - x2), c^2 = y / q and d^2 = y' / q with y = 4 / (i - x3), y' = 4 / (-i - x3), e^2 = w / (1 - q)
with w = 4 / (x3 - x2). With zeta = c / sqrt(y), so that q = 1 / zeta^2, the first equation is a quintic k5 zeta^5 + k3 zeta^3 + k2 zeta^2 + k0 = 0, one for each choice of the signs of a, b, d.
A leaf holds the square roots of the four known quantities, each as a centre with a proved radius, and for each of the eight quintics a list of discs with the numbers of Pellet's test: centre,
radius (the smallest power of two that passes; in the four small packages nearly the smallest number that passes), number of roots in the disc, a lower bound for one Taylor coefficient at the centre, upper bounds for the others, a square root of e^2 on the disc,
and whether the second equation has no zero there (false) or the disc needs the ball of a known branch of solutions (true)."""
from math import isqrt
from from_glibc import size
from from_python import square_root
from roots5 import roots
SC = 1 << 36; S2 = SC * SC
ONE, FOUR, I, NI = (SC, SC, 0, 0), (4 * SC, 4 * SC, 0, 0), (0, 0, SC, SC), (0, 0, -SC, -SC)      # a ball is a rectangle: (low, high) of the real part, (low, high) of the imaginary part


def prod(a, b, c, d):                # the interval [a, b] times [c, d], rounded outwards
    p, q, r, s = a * c, a * d, b * c, b * d; return min(p, q, r, s) >> 36, -(-max(p, q, r, s) >> 36)


def add(a, b): return a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]
def neg(a): return -a[1], -a[0], -a[3], -a[2]
def sub(a, b): return a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2]
def times_i(a): return -a[3], -a[2], a[0], a[1]
def times(n, a): return n * a[0], n * a[1], n * a[2], n * a[3]      # n a whole number above 0
def sign(s, a): return a if s else neg(a)


def mul(a, b):
    p, q = prod(a[0], a[1], b[0], b[1]), prod(a[2], a[3], b[2], b[3]); r, s = prod(a[0], a[1], b[2], b[3]), prod(a[2], a[3], b[0], b[1])
    return p[0] - q[1], p[1] - q[0], r[0] + s[0], r[1] + s[1]


def low(a, b): return a * a if a > 0 else b * b if b < 0 else 0      # least square in [a, b]
def size_low(z): return low(z[0], z[1]) + low(z[2], z[3])
def size_high(z): return max(z[0] * z[0], z[1] * z[1]) + max(z[2] * z[2], z[3] * z[3])


def inverse(z):
    lo, hi = size_low(z), size_high(z)
    if lo <= 0: return None
    f = lambda x: x * S2 // (hi if x >= 0 else lo); c = lambda x: -(-x * S2 // (lo if x >= 0 else hi)); return f(z[0]), c(z[1]), f(-z[3]), c(-z[2])


def div(a, b): b = inverse(b); return None if b is None else mul(a, b)
def middle(z): return complex((z[0] + z[1]) / 2 / SC, (z[2] + z[3]) / 2 / SC)


def witness(z):
    """a square root of all points of the ball z: centre (two numbers), a whole number just below its size, a radius that is proved by |z - w^2| <= r (2 |w| - r)"""
    if z is None: return None
    m = middle(z)
    if size(m) < 1e-14: return None
    w = square_root(m); x, y = round(w.real * SC), round(w.imag * SC); a = isqrt(x * x + y * y); p, q = x * x - y * y, 2 * x * y
    dx = max(abs(SC * z[0] - p), abs(SC * z[1] - p)); dy = max(abs(SC * z[2] - q), abs(SC * z[3] - q)); D = isqrt(dx * dx + dy * dy) + 1
    if D >= a * a: return None
    r = a - isqrt(a * a - D) + 1; return (x, y, a, r) if r < a else None


def ball(w): return w[0] - w[3], w[0] + w[3], w[1] - w[3], w[1] + w[3]


def holds(z, w):
    """the witness w is good for every point of the ball z"""
    if z is None: return False
    x, y, a, r = w; p, q = x * x - y * y, 2 * x * y; dx = max(abs(SC * z[0] - p), abs(SC * z[1] - p)); dy = max(abs(SC * z[2] - q), abs(SC * z[3] - q))
    return a * a <= x * x + y * y and dx * dx + dy * dy <= (r * (2 * a - r)) ** 2


class Box:
    """the quantities that hang on x2 and x3 only"""
    def __init__(s, x0, x1, y0, y1):
        x, y = (x0, x1, 0, 0), (y0, y1, 0, 0); s.zA, s.zB, s.yC, s.yD, s.w = (div(FOUR, sub(p, q)) for p, q in ((I, x), (NI, x), (I, y), (NI, y), (y, x)))
        s.al, s.alb, s.be, s.beb = add(ONE, times_i(x)), sub(ONE, times_i(x)), add(ONE, times_i(y)), sub(ONE, times_i(y))
        s.wit = [witness(z) for z in (s.zA, s.zB, s.yC, s.yD)]; s.a, s.b, s.c, s.d = map(ball, s.wit)

    def quintic(s, sa, sb, sd):
        A, B, C, D = mul(s.zA, sign(sa, s.a)), mul(s.zB, sign(sb, s.b)), mul(s.yC, s.c), mul(s.yD, sign(sd, s.d))
        return A, B, sub(mul(s.beb, D), mul(s.be, C)), sub(mul(s.al, C), mul(s.alb, D)), sub(mul(s.be, A), mul(s.beb, B)), sub(mul(s.alb, B), mul(s.al, A))


def taylor(k5, k3, k2, k0, c):
    """the six Taylor coefficients of k5 z^5 + k3 z^3 + k2 z^2 + k0 at the point c"""
    c2 = mul(c, c); c3 = mul(c2, c); c4 = mul(c3, c); c5 = mul(c4, c)
    return (add(add(add(k0, mul(k2, c2)), mul(k3, c3)), mul(k5, c5)), add(add(times(2, mul(k2, c)), times(3, mul(k3, c2))), times(5, mul(k5, c4))),
            add(add(k2, times(3, mul(k3, c))), times(10, mul(k5, c3))), add(k3, times(10, mul(k5, c2))), times(5, mul(k5, c)), k5)


def around(B, x, y, r):
    """on the disc's square: q = 1 / zeta^2 and e^2"""
    z = (x - r, x + r, y - r, y + r); q = div(ONE, mul(z, z)); return q, q and div(B.w, sub(ONE, q))


def excluded(B, A3, B3, x, y, r, w, depth):
    """the second equation A a^3 - B b^3 = (A - B) e^3 has no zero on the square: by sizes alone or with the square root of e^2; if not, by its four quarters, depth times"""
    q, E = around(B, x, y, r)
    if q:
        A, C = sub(B.be, mul(q, B.al)), sub(B.beb, mul(q, B.alb)); p, m, o = sub(mul(A, A3), mul(C, B3)), sub(A, C), sub(ONE, q)
        if size_low(m) ** 2 * size_low(B.w) ** 3 > size_high(p) ** 2 * size_high(o) ** 3 or size_low(p) ** 2 * size_low(o) ** 3 > size_high(m) ** 2 * size_high(B.w) ** 3: return True
        if holds(E, w):
            g = mul(m, mul(E, ball(w))); h = mul(m, mul(E, neg(ball(w))))
            if all(z[0] > 0 or z[1] < 0 or z[2] > 0 or z[3] < 0 for z in (sub(p, g), sub(p, h))): return True
    if not depth or r % 2: return False
    h = r // 2; return all(excluded(B, A3, B3, x + i, y + j, h, w, depth - 1) for i, j in ((-h, -h), (h, -h), (-h, h), (h, h)))


def second(B, ks, x, y, r, w):
    """the same with the equation times zeta^2: k2 zeta^2 + k0 = - zeta^3 (k5 zeta^2 + k3) = M e^3, two balls for the left side, no quotient by zeta^2"""
    k5, k3, k2, k0 = ks; z = (x - r, x + r, y - r, y + r); s = mul(z, z); E = div(mul(B.w, s), sub(s, ONE))
    if w is None: return witness(E)
    if not holds(E, w): return False
    u, v = add(mul(k2, s), k0), neg(mul(mul(s, z), add(mul(k5, s), k3))); m = sub(mul(sub(B.be, B.beb), s), sub(B.al, B.alb)); off = lambda z: z[0] > 0 or z[1] < 0 or z[2] > 0 or z[3] < 0
    return all(off(sub(u, t)) or off(sub(v, t)) for t in (mul(m, mul(E, ball(w))), mul(m, mul(E, neg(ball(w))))))


def disc(B, A3, B3, ks, z, way, k=1, least=1):
    """the disc around the point z with k roots, or None: no power of two up to 1/8 passes Pellet's test"""
    x, y = round(z.real * SC), round(z.imag * SC); b = taylor(*ks, (x, x, y, y)); L = isqrt(size_low(b[k])); U = []
    for j in range(6): n = size_high(b[j]); s = isqrt(n); U.append(0 if j == k else s + (s * s < n))
    def passes(r):                                                   # sum of U_j r^j over j other than k < L r^k
        s = 0
        for j in range(5, -1, -1): s = s * r + (U[j] << 36 * (5 - j))
        return s < L * r ** k << 36 * (5 - k)
    r = next((1 << t for t in range(34) if 1 << t >= least and passes(1 << t)), None)
    if r is None: return None
    if way in 'lms':                                                 # the four small packages: nearly the smallest radius that passes, by twelve halvings
        lo = max(r // 2, least - 1, 0)
        for _ in range(12):
            m = (lo + r) // 2
            if m <= lo: break
            if m >= least and passes(m): r = m
            else: lo = m
    w = (second(B, ks, x, y, r, None) if way in 'ms' else witness(around(B, x, y, r)[1])) or (SC, 0, SC // 2, 1)
    return x, y, r, k, L, U, w, not (second(B, ks, x, y, r, w) if way in 'ms' else excluded(B, A3, B3, x, y, r, w, 3 if way == 'k' else 0))


def leaf(x0, x1, y0, y1, way):
    """the four square roots and the discs of the eight quintics; way = the letter of the edition (texts.py): it says how the radius is chosen and which of the two tests is used"""
    B = Box(x0, x1, y0, y1); out = []
    for s in range(8):
        A3, B3, k5, k3, k2, k0 = B.quintic(s < 4, not s & 2, not s & 1); z = roots(middle(k5), 0j, middle(k3), middle(k2), 0j, middle(k0)); left = list(range(5)); row = []
        while left:
            i = left.pop(0); D = disc(B, A3, B3, (k5, k3, k2, k0), z[i], way)
            if D is None:                                            # two roots close together: one disc around both
                j = min(left, key=lambda j: size(z[j] - z[i])); D = disc(B, A3, B3, (k5, k3, k2, k0), (z[i] + z[j]) / 2, way, 2, int(size(z[j] - z[i]) / 2 * SC * 1.5) + 1); left.remove(j)
            row.append(D)
        out.append(row)
    return B.wit, out


def four(w): return '⟨(%d), (%d), (%d), (%d)⟩' % tuple(w)
def one(D): return '⟨(%d), (%d), (%d), %d, (%d), [%s], %s, %s⟩' % (*D[:5], ', '.join('(%d)' % u for u in D[5]), four(D[6]), 'true' if D[7] else 'false')
def printed(box, way): w, c = leaf(*box, way); return '⟨%s, %s⟩' % (', '.join(map(four, w)), ', '.join('[%s]' % ', '.join(map(one, r)) for r in c))
