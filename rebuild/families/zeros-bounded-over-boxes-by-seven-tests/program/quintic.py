"""quintic.py: the roots of a polynomial with complex coefficients, in plain double steps.

numpy.roots writes the coefficients into a matrix and asks LAPACK (zgeev: balancing by powers of 2, then the QR steps of zlahqr) for its eigenvalues.
The certificates hang on the last digits and on the order of these roots, so every step of it is written out here, in the order of LAPACK 3.12
(Univ. of Tennessee, Univ. of California Berkeley, Univ. of Colorado Denver and NAG Ltd., modified BSD licence). Complex numbers are pairs (real part, imaginary part)."""
import math
from from_glibc import length, root

ULP = 2.0 ** -52
TINY = 2.0 ** -1022


def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def rl(r, a): return r * a[0], r * a[1]
def conj(a): return a[0], -a[1]
def one(a): return abs(a[0]) + abs(a[1])


def smith(a, b):
    """a / b as numpy takes it"""
    if abs(b[0]) >= abs(b[1]):
        t = b[1] / b[0]
        s = 1.0 / (b[0] + b[1] * t)
        return (a[0] + a[1] * t) * s, (a[1] - a[0] * t) * s
    t = b[0] / b[1]
    s = 1.0 / (b[1] + b[0] * t)
    return (a[0] * t + a[1]) * s, (a[1] * t - a[0]) * s


def ladiv(a, b):
    """a / b as LAPACK takes it (dladiv, numbers of middle size)"""
    def half(a, b, c, d, r, t):
        if r != 0.0:
            br = b * r
            return (a + br) * t if br != 0.0 else a * t + (b * t) * r
        return (a + d * (b / c)) * t

    def both(a, b, c, d):
        r = d / c
        t = 1.0 / (c + d * r)
        return half(a, b, c, d, r, t), half(b, -a, c, d, r, t)
    if abs(b[1]) <= abs(b[0]):
        return both(a[0], a[1], b[0], b[1])
    p, q = both(a[1], a[0], b[1], b[0])
    return p, -q


def norm(v):
    """length of a column; it only decides about powers of 2"""
    return math.sqrt(math.fsum(x * x for c in v for x in c))


def balance(H):
    """zgebal without exchanges: rows and columns times powers of 2"""
    n, again, scale = len(H), True, [1.0] * len(H)
    while again:
        again = False
        for i in range(n):
            c, r = norm([H[k][i] for k in range(n)]), norm(H[i])
            if c == 0.0 or r == 0.0:
                continue
            g, f, s = r / 2.0, 1.0, c + r
            while c < g:
                f, c, r, g = f * 2.0, c * 2.0, r / 2.0, g / 2.0
            g = c / 2.0
            while g >= r:
                f, c, g, r = f / 2.0, c / 2.0, g / 2.0, r * 2.0
            if c + r >= 0.95 * s:
                continue
            scale[i], again = scale[i] * f, True
            H[i] = [rl(1.0 / f, x) for x in H[i]]
            for k in range(n):
                H[k][i] = rl(f, H[k][i])


def reflect(a, x):
    """zlarfg for two entries: (new first entry, second entry of the vector, tau)"""
    xn = length(*x) if x[1] else abs(x[0])
    if xn == 0.0 and a[1] == 0.0:
        return a, x, (0.0, 0.0)
    w = max(abs(a[0]), abs(a[1]), xn)
    beta = -math.copysign(w * math.sqrt((abs(a[0]) / w) * (abs(a[0]) / w) + (abs(a[1]) / w) * (abs(a[1]) / w) + (xn / w) * (xn / w)), a[0])
    tau = (beta - a[0]) / beta, -a[1] / beta
    return (beta, 0.0), mul(ladiv((1.0, 0.0), (a[0] - beta, a[1])), x), tau


def eigenvalues(H):
    """zlahqr, eigenvalues only; H is a list of rows with zeros below the first lower diagonal"""
    n = len(H)
    W = [None] * n
    o = (0.0, 0.0)
    small = TINY * (n / ULP)
    for i in range(1, n):                               # lower diagonal real
        h = H[i][i - 1]
        if h[1] != 0.0:
            c = one(h)
            s = h[0] / c, h[1] / c
            q = length(*s)
            s = s[0] / q, -s[1] / q
            H[i][i - 1] = (length(*h), 0.0)
            for j in range(i, n):
                H[i][j] = mul(s, H[i][j])
            for j in range(0, min(n - 1, i + 1) + 1):
                H[j][i] = mul(conj(s), H[j][i])
    i, turns = n - 1, 0
    while i >= 0:
        l = 0
        for step in range(30 * max(10, n) + 1):
            k = i
            while k > l:                                # a small entry on the lower diagonal?
                h = H[k][k - 1]
                if one(h) <= small:
                    break
                t = one(H[k - 1][k - 1]) + one(H[k][k])
                if t == 0.0:
                    if k - 2 >= 0:
                        t += abs(H[k - 1][k - 2][0])
                    if k + 1 < n:
                        t += abs(H[k + 1][k][0])
                if abs(h[0]) <= ULP * t:
                    u, v = one(h), one(H[k - 1][k])
                    ab, ba = max(u, v), min(u, v)
                    u, v = one(H[k][k]), one(sub(H[k - 1][k - 1], H[k][k]))
                    aa, bb = max(u, v), min(u, v)
                    s = aa + ab
                    if ba * (ab / s) <= max(small, ULP * (bb * (aa / s))):
                        break
                k -= 1
            l = k
            if l > 0:
                H[l][l - 1] = o
            if l >= i:
                break
            turns += 1
            if turns % 20 == 0:
                t = add((0.75 * abs(H[i][i - 1][0]), 0.0), H[i][i])
            elif turns % 10 == 0:
                t = add((0.75 * abs(H[l + 1][l][0]), 0.0), H[l][l])
            else:                                       # Wilkinson's shift
                t = H[i][i]
                u = mul(root(*H[i - 1][i]), root(*H[i][i - 1]))
                s = one(u)
                if s != 0.0:
                    x = rl(0.5, sub(H[i - 1][i - 1], t))
                    sx = one(x)
                    s = max(s, sx)
                    p, q = (x[0] / s, x[1] / s), (u[0] / s, u[1] / s)
                    y = rl(s, root(*add(mul(p, p), mul(q, q))))
                    if sx > 0.0 and (x[0] / sx) * y[0] + (x[1] / sx) * y[1] < 0.0:
                        y = -y[0], -y[1]
                    t = sub(t, mul(u, ladiv(u, add(x, y))))
            m = i - 1
            while True:                                 # where the step begins
                h11, h22, h21 = H[m][m], H[m + 1][m + 1], H[m + 1][m][0]
                e = sub(h11, t)
                s = one(e) + abs(h21)
                e, h21 = (e[0] / s, e[1] / s), h21 / s
                if m == l or abs(H[m][m - 1][0]) * abs(h21) <= ULP * (one(e) * (one(h11) + one(h22))):
                    break
                m -= 1
            v = e, (h21, 0.0)
            for k in range(m, i):
                if k > m:
                    v = H[k][k - 1], H[k + 1][k - 1]
                a, v2, t1 = reflect(*v)
                if k > m:
                    H[k][k - 1], H[k + 1][k - 1] = a, o
                t2 = t1[0] * v2[0] - t1[1] * v2[1]
                for j in range(k, i + 1):
                    p = add(mul(conj(t1), H[k][j]), rl(t2, H[k + 1][j]))
                    H[k][j], H[k + 1][j] = sub(H[k][j], p), sub(H[k + 1][j], mul(p, v2))
                for j in range(l, min(k + 2, i) + 1):
                    p = add(mul(t1, H[j][k]), rl(t2, H[j][k + 1]))
                    H[j][k], H[j][k + 1] = sub(H[j][k], p), sub(H[j][k + 1], mul(p, conj(v2)))
                if k == m and m > l:
                    q = 1.0 - t1[0], 0.0 - t1[1]
                    d = length(*q)
                    q = q[0] / d, q[1] / d
                    H[m + 1][m] = mul(H[m + 1][m], conj(q))
                    if m + 2 <= i:
                        H[m + 2][m + 1] = mul(H[m + 2][m + 1], q)
                    for j in range(m, i + 1):
                        if j != m + 1:
                            for c in range(j + 1, i + 1):
                                H[j][c] = mul(q, H[j][c])
                            for r in range(l, j):
                                H[r][j] = mul(conj(q), H[r][j])
            h = H[i][i - 1]
            if h[1] != 0.0:
                d = length(*h)
                H[i][i - 1], q = (d, 0.0), (h[0] / d, h[1] / d)
                for r in range(l, i):
                    H[r][i] = mul(q, H[r][i])
        else:
            raise ArithmeticError("no eigenvalue after many steps")
        W[i], turns, i = H[i][i], 0, l - 1
    return W


def roots(p):
    """as numpy.roots for coefficients p[0] .. p[n], the first and the last not 0"""
    n = len(p) - 1
    H = [[smith((-c[0], -c[1]), p[0]) for c in p[1:]]] + [[(1.0, 0.0) if j == i else (0.0, 0.0) for j in range(n)] for i in range(n - 1)]
    balance(H)
    return eigenvalues(H)
