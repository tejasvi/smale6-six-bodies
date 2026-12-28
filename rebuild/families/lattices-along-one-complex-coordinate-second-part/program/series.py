"""series.py: polynomials in two variables of absolute value at most 1, with whole complex coefficients in units of 2^-60 and a bound for everything left out.

p[a][b] = (re, im) is the coefficient of the a-th power of the first and the b-th power of the second variable; e bounds the rest.  Every step is the step of the
Lean functions on the same data, with the same rounding (down) and the same count of rounded coefficients, so the bounds come out as the kernel gets them."""
ONE = 1 << 60


def size(c):
    return abs(c[0]) + abs(c[1])


def up(n):
    """n / 2^60, rounded up"""
    return -(-n // ONE)


class Series:
    __slots__ = ('p', 'e')

    def __init__(self, p, e=0):
        self.p, self.e = p, e

    def bound(self):
        return sum(size(c) for r in self.p for c in r) + self.e


UNIT, NOTHING = Series([[(ONE, 0)]]), Series([])


def linear(c, a, b):
    """c + a times the first variable + b times the second"""
    return Series([[c, b], [a]])


def add_rows(p, q):
    if len(p) < len(q):
        p, q = q, p
    return [(x[0] + y[0], x[1] + y[1]) for x, y in zip(p, q)] + list(p[len(q):])


def plus(x, y):
    p, q = (x.p, y.p) if len(x.p) >= len(y.p) else (y.p, x.p)
    return Series([add_rows(r, s) for r, s in zip(p, q)] + list(p[len(q):]), x.e + y.e)


def times_whole(k, x):
    return Series([[(k * c[0], k * c[1]) for c in r] for r in x.p], abs(k) * x.e)


def minus(x):
    return times_whole(-1, x)


def by_degree(p):
    """sums of the sizes of the coefficients of each total degree"""
    s = [0] * max((a + len(r) for a, r in enumerate(p)), default=0)
    for a, r in enumerate(p):
        for b, c in enumerate(r):
            s[a + b] += size(c)
    return s


def times(N, x, y):
    """the product up to total degree N.  Degree N + 1 is computed and its size added to the bound, for the higher ones the sizes of the factors are multiplied"""
    X, Y, K = x.p, y.p, N + 2
    rows = min(K, len(X) + len(Y) - 1 if Y else len(X)) if X else 0
    kept, rest, count = [], 0, 0
    for r in range(rows):
        n = K - r
        L = 0
        re, im = [0] * n, [0] * n
        for i in range(max(0, r - len(Y) + 1), min(r, len(X) - 1) + 1):
            u, v = X[i], Y[r - i]
            if not u:
                continue
            L = max(L, min(n, len(u) + len(v) - 1 if v else len(u)))
            for a in range(min(n, len(u))):
                c, d = u[a]
                if c or d:
                    for b, (f, g) in enumerate(v[:n - a], a):
                        re[b] += c * f - d * g
                        im[b] += c * g + d * f
        k = min(L, n - 1)
        kept.append([(re[b] // ONE, im[b] // ONE) for b in range(k)])
        count += k
        rest += sum(abs(re[b]) + abs(im[b]) for b in range(k, L))
    A, B = by_degree(X), by_degree(Y)
    sa, sb = sum(A), sum(B)
    tail = [0] * (len(B) + 1)
    for i in range(len(B) - 1, -1, -1):
        tail[i] = tail[i + 1] + B[i]
    for i, a in enumerate(A):
        rest += a * tail[min(max(K - i, 0), len(B))]
    return Series(kept, up(rest + sa * y.e + sb * x.e + x.e * y.e) + 2 * count)


def scaled(k, x):
    """x times the whole number k, in units of 2^-60"""
    return Series([[(k * c[0] // ONE, k * c[1] // ONE) for c in r] for r in x.p], up(abs(k) * x.e) + 2 * sum(len(r) for r in x.p))


def cut(N, x):
    """the coefficients above total degree N moved into the bound"""
    return Series([r[:max(0, N + 1 - a)] for a, r in enumerate(x.p)], x.e + sum(size(c) for a, r in enumerate(x.p) for c in r[max(0, N + 1 - a):]))


class Values:
    """polynomials in x[0] .. x[7] at eight series, up to total degree N"""
    def __init__(self, N, x, top):
        self.N, self.powers, self.products = N, [], {(): UNIT}
        for y, m in zip(x, top):
            t = [UNIT]
            for _ in range(m):
                t.append(times(N, t[-1], y))
            self.powers.append(t)

    def product(self, k):
        """the product of the powers with exponents k, from the left"""
        while k and not k[-1]:
            k = k[:-1]
        if k not in self.products:
            self.products[k] = times(self.N, self.product(k[:-1]), self.powers[len(k) - 1][k[-1]])
        return self.products[k]

    def __call__(self, P):
        s = NOTHING
        for k, c in P:
            s = plus(s, times_whole(c, self.product(k)))
        return s


def shifted(N, p, a, w):
    """p with a + w times the second variable in place of the second variable (a complex, w real, in units of 2^-60)"""
    if not p:
        return NOTHING
    x, s = Series([[a, (w, 0)]]), NOTHING
    for c in reversed(p[0]):
        s = plus(Series([[c]]), times(N, x, s))
    t = shifted(N, p[1:], a, w)
    return plus(s, Series([[]] + t.p, t.e))
