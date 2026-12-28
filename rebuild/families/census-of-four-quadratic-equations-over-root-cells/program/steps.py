# NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
# OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
# Changed: plain C for small matrices in place of assembler and of blocks for the cache.
# NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
# Their notices:
#
# Copyright 2009, 2010 The University of Texas at Austin.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or
# without modification, are permitted provided that the following
# conditions are met:
#
# 1. Redistributions of source code must retain the above
# copyright notice, this list of conditions and the following
# disclaimer.
#
# 2. Redistributions in binary form must reproduce the above
# copyright notice, this list of conditions and the following
# disclaimer in the documentation and/or other materials
# provided with the distribution.
#
# THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
# AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
# INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
# MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
# DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
# AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
# INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
# (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
# GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
# BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
# LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
# OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
# POSSIBILITY OF SUCH DAMAGE.
#
# The views and conclusions contained in the software and
# documentation are those of the authors and should not be
# interpreted as representing official policies, either expressed
# or implied, of The University of Texas at Austin.
#
# Copyright (c) 2011-2014, The OpenBLAS Project
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#    1. Redistributions of source code must retain the above copyright
#       notice, this list of conditions and the following disclaimer.
#
#    2. Redistributions in binary form must reproduce the above copyright
#       notice, this list of conditions and the following disclaimer in
#       the documentation and/or other materials provided with the
#       distribution.
#    3. Neither the name of the OpenBLAS project nor the names of
#       its contributors may be used to endorse or promote products
#       derived from this software without specific prior written
#       permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
# AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
# IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
# ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
# LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
# SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
# OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
# USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""steps.py: the few matrix steps whose last digits numpy leaves to its linear algebra library (OpenBLAS), and so to the kind of processor,
written out in a fixed order.  With them a certificate has the same digits on every x86 processor with AVX2, whatever kernels the library chooses.

Two kinds of files exist: b were made on an Intel processor with AVX-512, c on an AMD processor without it.  They differ
  - in the length of the pieces in which a long sum is added up (128 terms in b, 192 in c),
  - in which products are fused with the following addition in the kernels for small matrices.
fma(x, y, z) = x y + z with one rounding (Python 3.13 or later has it; before that exact fractions, slowly)."""
import os
import numpy as np
try:
    from math import fma
except ImportError:
    from fractions import Fraction

    def fma(x, y, z):
        if x == 0 or y == 0:
            return x * y + z
        r = Fraction(x) * Fraction(y) + Fraction(z)
        return r.numerator / r.denominator if r else x * y + z

KIND = os.environ.get('CERTIFICATE_SETTING', 'c')
WIDE = KIND == 'b'                      # kernels for AVX-512
PIECE = {'b': 128, 'c': 192}[KIND]
PLANS = {}


# ---------------------------------------------------------------- products of series: X @ S, S a matrix of zeros and ones
def pieces(k):
    """how the library cuts a sum of k terms: whole pieces, and two halves (the first rounded up to a multiple of 4) at the end"""
    out, a = [], 0
    while a < k:
        m = k - a
        if m >= 2 * PIECE:
            m = PIECE
        elif m > PIECE:
            m = (m // 2 + 3) // 4 * 4
        out.append((a, a + m))
        a += m
    return out


def table(groups, targets, empty):
    """groups = lists of (target, term) in the order in which they are added -> index[g][r][t] = the r-th term of target t in group g (empty: none)"""
    lists = []
    for g in groups:
        rows = [[] for _ in range(targets)]
        for t, p in g:
            rows[t].append(p)
        lists.append(rows)
    depth = max(len(r) for rows in lists for r in rows)
    return np.array([[[r[d] if d < len(r) else empty for r in rows] for d in range(depth)] for rows in lists])


def plans(S):
    key = id(S)
    if key not in PLANS:
        K, n = S.argmax(1).tolist(), S.shape[1]
        k = len(K)
        many = table([[(K[p], p) for p in range(a, b)] for a, b in pieces(k)], n, k)
        fours, a = [[] for _ in range(n)], 0     # one row: terms in groups of 4 (2, 1 at the end); what falls on one target within a group is a sum of its own
        while a < k:
            w = 4
            while w > k - a:
                w //= 2
            here = {}
            for p in range(a, a + w):
                here.setdefault(K[p], []).append(p)
            for t, terms in here.items():
                fours[t].append(terms)
            a += w
        single = table([[(t, p) for t in range(n) if g < len(fours[t]) for p in fours[t][g]] for g in range(max(map(len, fours)))], n, k)
        PLANS[key] = (S, many, single)
    return PLANS[key]


def select(X, S):
    """X @ S.  add.reduce over an axis that is not the last one adds slice after slice, in order"""
    _, many, single = plans(S)
    Y = np.zeros(X.shape[:-1] + (X.shape[-1] + 1,), dtype=complex)
    Y[..., :-1] = X
    Y = Y.take(single if X.ndim == 1 or X.shape[-2] == 1 else many, axis=-1)
    return np.add.reduce(np.add.reduce(Y, axis=-2), axis=-2)


# ---------------------------------------------------------------- real matrices with 4 or 11 rows
def lanes(a, x, count, fused):
    """count sums side by side (term i goes into sum i mod count), then the halves added"""
    s = [0.0] * count
    for i, (u, v) in enumerate(zip(a, x)):
        s[i % count] = fma(u, v, s[i % count]) if fused else s[i % count] + u * v
    while len(s) > 1:
        h = len(s) // 2
        s = [s[t] + s[t + h] for t in range(h)]
    return s[0]


def real(A, B):
    """A @ B for real A (m, m) and B (m, q), q = 1 or q >= 4"""
    m, q = B.shape
    out = np.zeros((m, q))
    if not A.any() or not B.any():
        return out
    A, C = A.tolist(), B.T.tolist()
    if q == 1:
        x, k = C[0], m - m % 4
        for i, a in enumerate(A):
            count, fused = (2, False) if m < 8 else (4, True) if i < m - m % 4 else (4, False) if i == m - 1 else (2, False)
            y = lanes(a[:k], x[:k], count, fused)
            if m - k == 3:
                y += fma(a[k + 2], x[k + 2], fma(a[k], x[k], a[k + 1] * x[k + 1]))
            out[i, 0] = y
        return out
    for i, a in enumerate(A):
        for j, x in enumerate(C):
            if not WIDE and m == 11 and i == 10 and j < q - q % 4:   # the odd row: four sums side by side
                s = [0.0] * 4
                for t in range(8):
                    s[t % 4] = fma(a[t], x[t], s[t % 4])
                for t in range(8, 11):
                    s[0] = fma(a[t], x[t], s[0])
                out[i, j] = (s[0] + s[1]) + (s[2] + s[3])
            else:
                c = 0.0
                for u, v in zip(a, x):
                    c = fma(u, v, c)
                out[i, j] = c
    return out


# ---------------------------------------------------------------- complex matrices: pairs (real part, imaginary part)
def times(a, b, fused):
    if fused:
        return fma(a[0], b[0], -(a[1] * b[1])), fma(a[0], b[1], a[1] * b[0])
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def dot(a, b, form):
    """sum of a[k] b[k]: form 0 four sums side by side; 1 and 2 alternating fused steps, b.re first or b.im first"""
    if form == 0:
        p = q = r = s = 0.0
        for (xr, xi), (yr, yi) in zip(a, b):
            p, q, r, s = fma(xr, yr, p), fma(xi, yi, q), fma(xi, yr, r), fma(xr, yi, s)
        return p - q, r + s
    c = d = 0.0
    if form == 1:
        for (xr, xi), (yr, yi) in zip(a, b):
            c = fma(xi, yi, -fma(xr, yr, -c))
            d = fma(xr, yi, fma(xi, yr, d))
        return -c, d
    for (xr, xi), (yr, yi) in zip(a, b):
        c = fma(xr, yr, -fma(xi, yi, -c))
        d = fma(xi, yr, fma(xr, yi, d))
    return c, d


def as_pairs(M):
    return [[(z.real, z.imag) for z in row] for row in M.tolist()]


def product(A, B):
    """A @ B for complex A (m, m) and B (m, n), n >= 4"""
    m, n = B.shape
    A, C, out = as_pairs(A), as_pairs(B.T), np.zeros((m, n), dtype=complex)
    i = 0
    while i < m:                        # rows of A in groups of 6, then 2, then 1
        g = 6 if m - i >= 6 else 2 if m - i >= 2 else 1
        for j in range(n):
            four = j < n - n % 4
            form = (0 if four else 2) if WIDE else (1 if four and g >= 4 else 0)
            for h in range(i, i + g):
                out[h, j] = complex(*dot(C[j], A[h], form))
        i += g
    return out


def reciprocal(z, fused):
    r, i = z
    if abs(r) >= abs(i):
        q = i / r
        d = 1.0 / (r * (fma(q, q, 1.0) if fused else 1.0 + q * q))
        return d, -q * d
    q = r / i
    d = 1.0 / (i * (fma(q, q, 1.0) if fused else 1.0 + q * q))
    return q * d, -d


def minus(z, w):
    return z[0] - w[0], z[1] - w[1]


def swap(c, piv, lo, hi):
    for i in range(lo, hi):
        c[i], c[piv[i]] = c[piv[i]], c[i]


def minus_block(a, rows, cols, b, c, wide):
    """c[r] -= sum of a[k][r] b[k] over the columns k, for one block of 4, 2 or 1 rows; wide: one of 4 and more right sides together"""
    form = (0 if len(rows) == 4 else 2) if WIDE else (1 if len(rows) == 4 and wide else 0)
    right = [b[k] for k in cols]
    for r in rows:
        c[r] = minus(c[r], dot([a[k][r] for k in cols], right, form))


def blocks(lo, hi):
    while lo < hi:
        g = 4 if hi - lo >= 4 else 2 if hi - lo >= 2 else 1
        yield range(lo, lo + g)
        lo += g


def lower(a, lo, hi, c):
    """one right side c under the lower triangle a[lo..hi), ones on the diagonal"""
    for rows in blocks(lo, hi):
        if rows.start > lo:
            minus_block(a, rows, range(lo, rows.start), c, c, False)
        for i in rows:
            for k in range(i + 1, rows.stop):
                c[k] = minus(c[k], times(c[i], a[i][k], WIDE))


def upper(a, n, d, c):
    """one right side under the upper triangle; d = reciprocals of the diagonal"""
    done = n
    for size in [1] * (n & 1) + [2] * (n >> 1 & 1) + [4] * (n // 4):
        rows = range(done - size, done)
        if done < n:
            minus_block(a, rows, range(done, n), c, c, False)
        for i in reversed(rows):
            c[i] = times(d[i], c[i], WIDE)
            for k in range(rows.start, i):
                c[k] = minus(c[k], times(c[i], a[i][k], WIDE))
        done -= size


def eliminate(a, lo, hi, m, piv):
    """columns lo .. hi of a, rows lo .. m: elimination with row exchanges, column by column"""
    for j in range(lo, hi):
        b = a[j]
        swap(b, piv, lo, j)
        for i in range(lo, j - 1):
            x = (-b[i][0], -b[i][1])
            for t in range(i + 1, j):
                u = times(x, a[i][t], WIDE)
                b[t] = (b[t][0] + u[0], b[t][1] + u[1])
        k, four = j - lo, m - (m - j) % 4
        for t in range(j, m) if k else ():
            sr = si = 0.0
            if t < four:
                for cols in blocks(lo, j):
                    p = q = r = s = None
                    for c in cols:
                        (wr, wi), (xr, xi) = a[c][t], b[c]
                        if p is None:
                            p, q, r, s = wr * xr, wi * xi, wi * xr, wr * xi
                        else:
                            p, q, r, s = fma(wr, xr, p), fma(wi, xi, q), fma(wi, xr, r), fma(wr, xi, s)
                    sr, si = sr + (p - q), si + (r + s)
            else:
                for c in range(lo, j):
                    u = times(a[c][t], b[c], WIDE)
                    sr, si = sr + u[0], si + u[1]
            b[t] = (b[t][0] - sr, b[t][1] - si)
        p = max(range(j, m), key=lambda t: (abs(b[t][0]) + abs(b[t][1]), -t))
        piv[j] = p
        if b[p] == (0.0, 0.0):
            raise np.linalg.LinAlgError('Singular matrix')
        q = reciprocal(b[p], False)
        if p != j:
            for c in range(lo, j + 1):
                a[c][j], a[c][p] = a[c][p], a[c][j]
        for t in range(j + 1, m):
            b[t] = times(q, b[t], False)


def factors(a, lo, hi, m, piv):
    """the same in blocks of columns for ten and more columns"""
    size = ((hi - lo) // 2 + 1) // 2 * 2
    if size <= 4:
        return eliminate(a, lo, hi, m, piv)
    for j in range(lo, hi, size):
        e = min(j + size, hi)
        rest = hi - e
        wide = rest // 6 * 6 + (4 if rest % 6 >= 4 else 0)
        factors(a, j, e, m, piv)
        for k in range(e, hi):
            swap(a[k], piv, j, e)
            lower(a, j, e, a[k])
            for rows in blocks(e, m):
                minus_block(a, rows, range(j, e), a[k], a[k], k - e < wide)
    for j in range(lo, hi, size):
        e = min(j + size, hi)
        for k in range(j, e):
            swap(a[k], piv, e, hi)


def inverse(M):
    """np.linalg.inv(M) for a complex matrix with 2 to 16 rows"""
    n = len(M)
    a = [list(col) for col in zip(*as_pairs(M))]
    piv = [0] * n
    factors(a, 0, n, n, piv)
    d = [reciprocal(a[i][i], WIDE) for i in range(n)]
    out = np.zeros((n, n), dtype=complex)
    for j in range(n):
        c = [(1.0 if i == j else 0.0, 0.0) for i in range(n)]
        swap(c, piv, 0, n)
        lower(a, 0, n, c)
        upper(a, n, d, c)
        out[:, j] = [complex(*z) for z in c]
    return out


# ---------------------------------------------------------------- the path following for the start solutions: four unknowns
def solve(A, b):
    """np.linalg.solve(A, b) for a complex matrix with 4 rows and one right side; written out line by line, because it is called thousands of times"""
    cols = A.T.tolist()
    a = [[(z.real, z.imag) for z in c] for c in cols]
    c = [(z.real, z.imag) for z in b.tolist()]
    piv = [0, 0, 0, 0]
    eliminate(a, 0, 4, 4, piv)
    swap(c, piv, 0, 4)
    lower(a, 0, 4, c)
    upper(a, 4, [reciprocal(a[i][i], WIDE) for i in range(4)], c)
    return np.array([complex(*z) for z in c])


def vector(A):
    """the map x -> A @ x for a complex 4 x 4 matrix: terms 0, 2 and terms 1, 3 are added up side by side"""
    rows = [[(z.real, z.imag) for z in r] for r in A.tolist()]

    def times_x(x):
        (ar, ai), (br, bi), (cr, ci), (dr, di) = [(z.real, z.imag) for z in x.tolist()]
        out = []
        for (kr, ki), (lr, li), (mr, mi), (nr, ni) in rows:
            out.append(complex((fma(mr, cr, kr * ar) - fma(mi, ci, ki * ai)) + (fma(nr, dr, lr * br) - fma(ni, di, li * bi)),
                               (fma(mr, ci, kr * ai) + fma(mi, cr, ki * ar)) + (fma(nr, di, lr * bi) + fma(ni, dr, li * br))))
        return np.array(out)
    return times_x
