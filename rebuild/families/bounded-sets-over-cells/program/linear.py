"""linear.py: small linear systems in plain steps of double precision.

The files hold the last digits of numpy.linalg.solve and numpy.linalg.inv, as numpy 2.5.3 gave them with its library OpenBLAS 0.3.34 on a
processor with AVX-512. Which digits come out depends on the order of the additions and on which product is joined with a sum into one
rounding (fma). Here the same order is written out, so every machine gives them: elimination with row exchanges in blocks of columns, then the
two triangular systems. Matrices come as lists of rows; inside they are lists of columns.

Origin: the order of the operations is that of two libraries, OpenBLAS 0.3.34 and numpy 2.5.3. Copyright (c) 2011-2014, The OpenBLAS Project;
Copyright (c) 2005-2025, NumPy Developers. Both are under the BSD-3-Clause licence, whose texts stand once in the release."""
from doubles import fma, mul, sub


# ---- real numbers
def chain(p):
    s = 0.0
    for a, b in p:
        s = fma(a, b, s)
    return s


def dot(x, y):
    """two sums, over the even and the odd places"""
    m = len(x) - len(x) % 4
    a = b = 0.0
    for i in range(0, m, 4):
        a += fma(x[i], y[i], x[i + 2] * y[i + 2])
        b += fma(x[i + 1], y[i + 1], x[i + 3] * y[i + 3])
    for i in range(m, len(x)):
        a = fma(x[i], y[i], a)
    return a + b


def minus_product(A, left, j, n):
    """rows j .. n - 1 of column j minus the columns left .. j - 1 times the numbers above"""
    b = A[j]
    m = n - (n - j) % 4
    for t in range(j, m):
        y, c = b[t], left
        while c < j:
            if j - c >= 4:
                s = fma(A[c + 3][t], b[c + 3], fma(A[c + 2][t], b[c + 2], fma(A[c][t], b[c], A[c + 1][t] * b[c + 1])))
                c += 4
            elif j - c >= 2:
                s = fma(A[c][t], b[c], A[c + 1][t] * b[c + 1])
                c += 2
            else:
                s = A[c][t] * b[c]
                c += 1
            y -= s
        b[t] = y
    for t in range(m, n):
        b[t] -= chain([(A[c][t], b[c]) for c in range(left, j)])


def columns(A, piv, left, right, n):
    """a block of at most four or six columns, one after the other"""
    for j in range(left, right):
        b = A[j]
        for i in range(left, j):
            b[i], b[piv[i]] = b[piv[i]], b[i]
        for i in range(left + 1, j):
            b[i] -= dot([A[c][i] for c in range(left, i)], b[left:i])
        if j > left:
            minus_product(A, left, j, n)
        p = max(range(j, n), key=lambda t: (abs(b[t]), -t))
        piv[j] = p
        if p != j:
            for c in range(left, j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = 1.0 / b[j]
        for t in range(j + 1, n):
            b[t] *= q


def groups(n, full):
    """n rows in groups: as many full ones as possible, then half, quarter, .."""
    out, i = [], 0
    while full:
        while n - i >= full:
            out.append((i, i + full))
            i += full
        full //= 2
    return out


def forward(A, y, lo, hi):
    """L x = y for the rows lo .. hi - 1, ones on the diagonal"""
    for a, b in groups(hi - lo, 16):
        a, b = a + lo, b + lo
        if a > lo:
            for t in range(a, b):
                y[t] -= chain([(A[s][t], y[s]) for s in range(lo, a)])
        for s in range(a, b):
            for t in range(s + 1, b):
                y[t] = fma(-y[s], A[s][t], y[t])


def factor(A, piv, left, right, n, columns=columns, forward=forward, below=None):
    """L and U in the place of A; the block is halved until it is small"""
    w = min(n - left, right - left)
    size = (w // 2 + 1) // 2 * 2
    if size <= 4:
        return columns(A, piv, left, right, n)
    for l in range(left, left + w, size):
        r = min(l + size, left + w)
        factor(A, piv, l, r, n, columns, forward, below)
        for y in A[r:right]:
            for i in range(l, r):
                y[i], y[piv[i]] = y[piv[i]], y[i]
            forward(A, y, l, r)
            if below:
                below(A, y, l, r, n)
            else:
                for t in range(r, n):
                    y[t] -= chain([(A[s][t], y[s]) for s in range(l, r)])
    for l in range(left, left + w, size):
        r = min(l + size, left + w)
        for i in range(r, left + w):
            for y in A[l:r]:
                y[i], y[piv[i]] = y[piv[i]], y[i]


def inverse(M):
    """numpy.linalg.inv of a real matrix"""
    n = len(M)
    A, piv = [[M[i][j] for i in range(n)] for j in range(n)], [0] * n
    factor(A, piv, 0, n, n)
    diag = [1.0 / A[j][j] for j in range(n)]
    out = []
    for k in range(n):
        y = [0.0] * n
        y[k] = 1.0
        for i, p in enumerate(piv):
            y[i], y[p] = y[p], y[i]
        forward(A, y, 0, n)
        for a, b in reversed(groups(n, 16)):
            if b < n:
                for t in range(a, b):
                    y[t] -= chain([(A[s][t], y[s]) for s in range(b, n)])
            for s in range(b - 1, a - 1, -1):
                y[s] *= diag[s]
                for t in range(a, s):
                    y[t] = fma(-y[s], A[s][t], y[t])
        out.append(y)
    return [[out[j][i] for j in range(n)] for i in range(n)]


# ---- complex numbers as pairs
def joined(a, b):
    """one product as the library's C code forms it"""
    return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])


def total(p):
    """the sum of products in four chains"""
    a = b = c = d = 0.0
    for x, y in p:
        a, b, c, d = fma(x[0], y[0], a), fma(x[1], y[1], b), fma(x[1], y[0], c), fma(x[0], y[1], d)
    return a - b, c + d


def crossed(p):
    """the sum of products in two chains"""
    c = d = 0.0
    for x, y in p:
        c = fma(x[0], y[0], -fma(x[1], y[1], -c))
        d = fma(x[1], y[0], fma(x[0], y[1], d))
    return c, d


def reciprocal(a, fused):
    r, i = a
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if fused else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if fused else 1.0 + q * q))
    return q * d, -d


def complex_columns(A, piv, left, right, n):
    for j in range(left, right):
        b = A[j]
        for i in range(left, j):
            b[i], b[piv[i]] = b[piv[i]], b[i]
        for i in range(left, j):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = joined(x, A[i][t])
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        if j > left:
            m = n - (n - j) % 4
            for t in range(j, n):
                y = z = 0.0
                if t < m:
                    c = left
                    while c < j:
                        g = 4 if j - c >= 4 else 2 if j - c >= 2 else 1
                        u = total([(A[s][t], b[s]) for s in range(c, c + g)])
                        y, z, c = y + u[0], z + u[1], c + g
                else:
                    for c in range(left, j):
                        u = joined(A[c][t], b[c])
                        y, z = y + u[0], z + u[1]
                b[t] = (b[t][0] - y, b[t][1] - z)
        p = max(range(j, n), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        piv[j] = p
        if p != j:
            for c in range(left, j + 1):
                A[c][j], A[c][p] = A[c][p], A[c][j]
        q = reciprocal(b[j], False)
        for t in range(j + 1, n):
            b[t] = mul(q, b[t])


def complex_forward(A, y, lo, hi):
    for a, b in groups(hi - lo, 4):
        a, b = a + lo, b + lo
        if a > lo:
            for t in range(a, b):
                y[t] = sub(y[t], (total if b - a == 4 else crossed)([(A[s][t], y[s]) for s in range(lo, a)]))
        for s in range(a, b):
            y[s] = v = joined((1.0, 0.0), y[s])
            for t in range(s + 1, b):
                y[t] = sub(y[t], joined(v, A[s][t]))


def complex_below(A, y, l, r, n):
    m = n - (n - r) % 4
    for t in range(r, n):
        y[t] = sub(y[t], (total if t < m else crossed)([(A[s][t], y[s]) for s in range(l, r)]))


def complex_factor(M):
    n = len(M)
    A, piv = [[M[i][j] for i in range(n)] for j in range(n)], [0] * n
    factor(A, piv, 0, n, n, complex_columns, complex_forward, complex_below)
    return A, piv, [reciprocal(A[j][j], True) for j in range(n)]


def complex_solve(F, v):
    A, piv, diag = F
    n, y = len(v), list(v)
    for i, p in enumerate(piv):
        y[i], y[p] = y[p], y[i]
    complex_forward(A, y, 0, n)
    for a, b in reversed(groups(n, 4)):
        if b < n:
            for t in range(a, b):
                y[t] = sub(y[t], (total if b - a == 4 else crossed)([(A[s][t], y[s]) for s in range(b, n)]))
        for s in range(b - 1, a - 1, -1):
            y[s] = w = joined(diag[s], y[s])
            for t in range(a, s):
                y[t] = sub(y[t], joined(w, A[s][t]))
    return y


def solve(M, v):
    """numpy.linalg.solve of a complex matrix with one right side"""
    return complex_solve(complex_factor(M), v)


def inverse_complex(M):
    """numpy.linalg.inv of a complex matrix"""
    n, F = len(M), complex_factor(M)
    out = [complex_solve(F, [(1.0 if i == j else 0.0, 0.0) for i in range(n)]) for j in range(n)]
    return [[out[j][i] for j in range(n)] for i in range(n)]


def direction(n):
    """weights 1 .. 2^20 in the direction that the matrix n (whole numbers >= 0) stretches most"""
    k = len(n)
    x = [1.0] * k
    for _ in range(2000):
        y = [sum_of(n[i], x) for i in range(k)]
        t = max(y)
        y = [s / t for s in y]
        same = max(abs(s - r) for s, r in zip(x, y)) <= 1e-15
        x = y
        if same:
            break
    return [max(1, round(max(s, 1e-9) * 2 ** 20)) for s in x]


def sum_of(r, x):
    s = 0.0
    for a, b in zip(r, x):
        s += a * b
    return s
