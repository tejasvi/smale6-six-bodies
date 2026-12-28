"""roots5.py: the five roots of a quintic with complex coefficients, in the order and with the digits of numpy.roots: eigenvalues of the companion matrix by the single-shift QR iteration.

The steps follow the routines ZGEBAL, ZLAHQR, ZLARFG, DLAPY3 and DLADIV of LAPACK (Univ. of Tennessee, Univ. of California Berkeley, Univ. of Colorado Denver and NAG Ltd., modified BSD licence),
reduced to what a matrix of five rows that is zero below its subdiagonal needs, ZSCAL as OpenBLAS computes it (BSD licence), and one line of numpy (BSD licence) for the quotients of the coefficients.
Plain double precision, one operation after the other."""
from math import sqrt, copysign
from from_glibc import size, csqrt
ULP = 2.0 ** -52; SMALL = 2.0 ** -1022 * (5 / ULP)


def one_norm(z): return abs(z.real) + abs(z.imag)


def quotient(x, y):
    """x / y by the scaled steps of DLADIV"""
    def part(a, b, c, d, r, t):
        if r != 0.0: b2 = b * r; return (a + b2) * t if b2 != 0.0 else a * t + (b * t) * r
        return (a + d * (b / c)) * t
    a, b, c, d = x.real, x.imag, y.real, y.imag; turned = abs(d) > abs(c)
    if turned: a, b, c, d = b, a, d, c
    r = d / c; t = 1.0 / (c + d * r); p, q = part(a, b, c, d, r, t), part(b, -a, c, d, r, t); return complex(p, -q if turned else q)


def square(x): return x * x            # x ** 2 is not always the rounded square


def norm(v):
    m = max(max(abs(z.real), abs(z.imag)) for z in v); s = 0.0
    if m == 0.0: return m
    for z in v: s += square(z.real / m) + square(z.imag / m)         # not sum(): from Python 3.12 on it adds in another way
    return m * sqrt(s)


def balance(H, n):
    """scale rows and columns by powers of two until their norms are close"""
    again = True
    while again:
        again = False
        for i in range(n):
            c, r = norm([H[j][i] for j in range(n)]), norm(H[i])
            if c == 0.0 or r == 0.0: continue
            g, f, s = r / 2.0, 1.0, c + r
            while c < g: f, c, r, g = f * 2.0, c * 2.0, r / 2.0, g / 2.0
            g = c / 2.0
            while g >= r: f, c, g, r = f / 2.0, c / 2.0, g / 2.0, r * 2.0
            if c + r >= 0.95 * s: continue
            again = True; H[i] = [complex(z.real / f, z.imag / f) for z in H[i]]
            for j in range(n): z = H[j][i]; H[j][i] = complex(z.real * f, z.imag * f)


# products and quotients keep the sign of a zero as the compiled routine does: it decides which root of a pair x + i y, -x + i y comes first
def product(a, b): return complex(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real)
def scaled(t, z): return complex(t * z.real - 0.0 * z.imag, t * z.imag + 0.0 * z.real)
def over(z, s): return complex((z.imag * 0.0 + z.real) / s, (z.imag - z.real * 0.0) / s)


def turned(a, z):
    if a.real == 0.0: return complex(-a.imag * z.imag, a.imag * z.real)
    if a.imag == 0.0: return complex(a.real * z.real, a.real * z.imag)
    return product(a, z)


def eigenvalues(H, n):
    """the eigenvalues of a matrix that is zero below its subdiagonal; the last one splits off first"""
    W = [0j] * n; i = n - 1
    while i >= 0:
        l = 0; since = 0
        while True:
            for k in range(i, l, -1):
                a = one_norm(H[k][k - 1])
                if a <= SMALL: break
                t = one_norm(H[k - 1][k - 1]) + one_norm(H[k][k])
                if t == 0.0: t += (abs(H[k - 1][k - 2].real) if k >= 2 else 0.0) + (abs(H[k + 1][k].real) if k + 1 < n else 0.0)
                if abs(H[k][k - 1].real) <= ULP * t:
                    b = one_norm(H[k - 1][k]); c = one_norm(H[k][k]); d = one_norm(H[k - 1][k - 1] - H[k][k]); ab, ba, aa, bb = max(a, b), min(a, b), max(c, d), min(c, d); s = aa + ab
                    if ba * (ab / s) <= max(SMALL, ULP * (bb * (aa / s))): break
            else: k = l
            l = k
            if l > 0: H[l][l - 1] = 0j
            if l >= i: break
            since += 1
            if since % 20 == 0: t = complex(0.75 * abs(H[i][i - 1].real) + H[i][i].real, 0.0 + H[i][i].imag)
            elif since % 10 == 0: t = complex(0.75 * abs(H[l + 1][l].real) + H[l][l].real, 0.0 + H[l][l].imag)
            else:                                                  # the eigenvalue of the last two rows and columns that is closer to the corner
                t = H[i][i]; u = product(csqrt(H[i - 1][i]), csqrt(H[i][i - 1])); s = one_norm(u)
                if s != 0.0:
                    x = scaled(0.5, H[i - 1][i - 1] - t); sx = one_norm(x); s = max(s, sx); p, q = over(x, s), over(u, s); y = scaled(s, csqrt(product(p, p) + product(q, q)))
                    if sx > 0.0:
                        p = over(x, sx)
                        if p.real * y.real + p.imag * y.imag < 0.0: y = -y
                    t = t - product(u, quotient(u, x + y))
            for m in range(i - 1, l - 1, -1):
                h = H[m][m] - t; h21 = H[m + 1][m].real; s = one_norm(h) + abs(h21); h = over(h, s); h21 = h21 / s; v1, v2 = h, complex(h21, 0.0)
                if m > l and abs(H[m][m - 1].real) * abs(h21) <= ULP * (one_norm(h) * (one_norm(H[m][m]) + one_norm(H[m + 1][m + 1]))): break
            for k in range(m, i):
                if k > m: v1, v2 = H[k][k - 1], H[k + 1][k - 1]
                xn = size(v2)
                if xn == 0.0 and v1.imag == 0.0: t1 = 0j
                else:
                    a, b = abs(v1.real), abs(v1.imag); w = max(a, b, xn); beta = -copysign(w * sqrt(square(a / w) + square(b / w) + square(xn / w)), v1.real)
                    t1 = complex((beta - v1.real) / beta, -v1.imag / beta); v2 = turned(quotient(1 + 0j, complex(v1.real - beta, v1.imag)), v2); v1 = complex(beta, 0.0)
                if k > m: H[k][k - 1] = v1; H[k + 1][k - 1] = 0j
                t2 = product(t1, v2).real; tc, vc = t1.conjugate(), v2.conjugate()
                for j in range(k, i + 1): s = product(tc, H[k][j]) + scaled(t2, H[k + 1][j]); H[k][j] = H[k][j] - s; H[k + 1][j] = H[k + 1][j] - product(s, v2)
                for j in range(l, min(k + 2, i) + 1): s = product(t1, H[j][k]) + scaled(t2, H[j][k + 1]); H[j][k] = H[j][k] - s; H[j][k + 1] = H[j][k + 1] - product(s, vc)
                if k == m and m > l:                               # started below the first row: keep the subdiagonal real
                    e = complex(1.0 - t1.real, 0.0 - t1.imag); e = over(e, size(e)); ec = e.conjugate(); H[m + 1][m] = product(H[m + 1][m], ec)
                    if m + 2 <= i: H[m + 2][m + 1] = product(H[m + 2][m + 1], e)
                    for j in range(m, i + 1):
                        if j != m + 1:
                            for c in range(j + 1, i + 1): H[j][c] = turned(e, H[j][c])
                            for c in range(l, j): H[c][j] = turned(ec, H[c][j])
            e = H[i][i - 1]
            if e.imag != 0.0:
                r = size(e); H[i][i - 1] = complex(r, 0.0); e = over(e, r)
                for c in range(l, i): H[c][i] = turned(e, H[c][i])
        W[i] = H[i][i]; i = l - 1
    return W


def roots(*p):
    """the roots of p[0] z^5 + p[1] z^4 + .. + p[5]"""
    c, d = p[0].real, p[0].imag; row = []
    for z in p[1:]:
        a, b = -z.real, -z.imag
        if abs(c) >= abs(d): r = d / c; s = 1.0 / (c + d * r); row.append(complex((a + b * r) * s, (b - a * r) * s))
        else: r = c / d; s = 1.0 / (d + c * r); row.append(complex((a * r + b) * s, (b * r - a) * s))
    n = len(row); H = [row] + [[complex(j == i - 1) for j in range(n)] for i in range(1, n)]; balance(H, n); return eigenvalues(H, n)
