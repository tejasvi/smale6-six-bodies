"""Solution and inverse of small complex matrices with the last digits that numpy 2.5.3 gives on a processor with AVX-512, on every processor.

A linear algebra library chooses its order of operations and its fused multiply-adds by the processor. small_systems.c repeats these steps one by one; it is
compiled into a folder of its own that is removed at the end. Without a C compiler the same steps are done in Python (some ten times slower).

Source: the order of the operations is that of OpenBLAS 0.3.34 (BSD-3-Clause), found by comparing results number by number; no line of its code stands here."""
import atexit
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
import numpy as np

FORM = 0          # 0: as on a processor with AVX-512, 1: AVX2
HERE = os.path.dirname(os.path.abspath(__file__))
if hasattr(math, 'fma'):          # Python 3.13 and later
    fma = math.fma
else:
    from fractions import Fraction

    def fma(x, y, z):
        return float(Fraction(x) * Fraction(y) + Fraction(z))


def compiled():
    path = os.environ.get('SMALL_SYSTEMS')
    cc = next((c for c in ('cc', 'gcc', 'clang') if shutil.which(c)), None)
    if not path and cc:
        folder = tempfile.mkdtemp()
        atexit.register(shutil.rmtree, folder, True)
        path = os.path.join(folder, 'small_systems.so')
        if subprocess.run([cc, '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', path, os.path.join(HERE, 'small_systems.c'), '-lm']).returncode:
            path = None
    return ctypes.CDLL(path) if path else None


LIB = compiled()


def solve(A, b):
    """the solutions of the systems A[.., :, :] x = b[.., :]"""
    n = b.shape[-1]
    A = np.ascontiguousarray(A, dtype=complex)
    x = np.array(b, dtype=complex, order='C')
    if LIB is None:
        out = [one_solution(M, v) for M, v in zip(A.reshape(-1, n, n).tolist(), x.reshape(-1, n).tolist())]
        return np.array(out).reshape(b.shape)
    if LIB.solve_all(x.size // n, n, A.ctypes.data_as(ctypes.c_void_p), x.ctypes.data_as(ctypes.c_void_p), FORM):
        raise np.linalg.LinAlgError('Singular matrix')
    return x


def inverse(A):
    n = A.shape[-1]
    A = np.ascontiguousarray(A, dtype=complex)
    if LIB is None:
        return np.array([one_inverse(M) for M in A.reshape(-1, n, n).tolist()]).reshape(A.shape)
    Y = np.empty_like(A)
    if LIB.invert_all(A.size // (n * n), n, A.ctypes.data_as(ctypes.c_void_p), Y.ctypes.data_as(ctypes.c_void_p), FORM):
        raise np.linalg.LinAlgError('Singular matrix')
    return Y


# ---- the same steps in Python
def product(a, b, fused):
    """a b; fused: the second of two products is rounded, the first one is added to it without rounding"""
    if fused:
        return fma(a.real, b.real, -(a.imag * b.imag)), fma(a.real, b.imag, a.imag * b.real)
    return a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real


def reciprocal(z, fused):
    x, y = z.real, z.imag
    if abs(x) >= abs(y):
        q = y / x
        d = 1.0 / (x * (fma(q, q, 1.0) if fused else 1.0 + q * q))
        return complex(d, -q * d)
    q = x / y
    d = 1.0 / (y * (fma(q, q, 1.0) if fused else 1.0 + q * q))
    return complex(q * d, -d)


def less(c, u, z, fused):
    """c - u z"""
    p, q = product(u, z, fused)
    return complex(c.real - p, c.imag - q)


def four_sums(A, i, left, right, x):
    """the sum of A[i][k] x[k] for left <= k < right as four real sums of fused steps"""
    rr = ri = ir = ii = None
    for k in range(left, right):
        z, w = A[i][k], x[k]
        if rr is None:
            rr, ri, ir, ii = z.real * w.real, z.real * w.imag, z.imag * w.real, z.imag * w.imag
        else:
            rr, ri, ir, ii = fma(z.real, w.real, rr), fma(z.real, w.imag, ri), fma(z.imag, w.real, ir), fma(z.imag, w.imag, ii)
    return rr - ii, ir + ri


def eliminate(A, form):
    """LU with row exchanges, column by column, in place; the list of exchanges"""
    n = len(A)
    swaps = [0] * n
    for j in range(n):
        for i in range(j):
            p = swaps[i]
            if p != i:
                A[i][j], A[p][j] = A[p][j], A[i][j]
        for i in range(j - 1):
            z = -A[i][j]
            for r in range(i + 1, j):
                u, v = product(z, A[r][i], form == 0)
                A[r][j] = complex(A[r][j].real + u, A[r][j].imag + v)
        rows = n - j
        column = [A[k][j] for k in range(j)]
        for i in range(j, n) if j else ():
            sr = si = 0.0
            if i - j < rows - rows % 4:
                k = 0
                while k < j:
                    g = 4 if j - k >= 4 else 2 if j - k >= 2 else 1
                    u, v = four_sums(A, i, k, k + g, column)
                    sr, si = sr + u, si + v
                    k += g
            else:
                for k in range(j):
                    u, v = product(A[i][k], column[k], form == 0)
                    sr, si = sr + u, si + v
            A[i][j] = complex(A[i][j].real - sr, A[i][j].imag - si)
        p, best = j, -1.0
        for i in range(j, n):
            q = abs(A[i][j].real) + abs(A[i][j].imag)
            if q > best:
                p, best = i, q
        swaps[j] = p
        t = reciprocal(A[p][j], False)
        if p != j:
            A[j][:j + 1], A[p][:j + 1] = A[p][:j + 1], A[j][:j + 1]
        for i in range(j + 1, n):
            A[i][j] = complex(*product(t, A[i][j], False))
    return swaps


def block(A, rows, left, right, c, form):
    """c[i] minus the sum of A[i][k] c[k], left <= k < right, for a block of 4, 2 or 1 rows"""
    new = []
    for i in rows:
        if form or len(rows) == 4:
            rr = ri = ir = ii = 0.0
            for k in range(left, right):
                z, w = A[i][k], c[k]
                rr, ri, ir, ii = fma(z.real, w.real, rr), fma(z.real, w.imag, ri), fma(z.imag, w.real, ir), fma(z.imag, w.imag, ii)
            u, v = rr - ii, ri + ir
        else:
            u = v = 0.0
            for k in range(left, right):
                z, w = A[i][k], c[k]
                t, s = fma(z.imag, w.imag, -u), fma(z.real, w.imag, v)
                u, v = fma(z.real, w.real, -t), fma(z.imag, w.real, s)
        new.append(complex(c[i].real - u, c[i].imag - v))
    for i, x in zip(rows, new):
        c[i] = x


def substitute(A, swaps, d, c, form):
    """the solution for one right side c, in place"""
    n = len(A)
    for i, p in enumerate(swaps):
        if p != i:
            c[i], c[p] = c[p], c[i]
    r = 0
    while r < n:
        m = 4 if n - r >= 4 else 2 if n - r >= 2 else 1
        if r:
            block(A, range(r, r + m), 0, r, c, form)
        for i in range(r, r + m):
            for k in range(i + 1, r + m):
                c[k] = less(c[k], c[i], A[k][i], form == 0)
        r += m
    done = n
    for m in ([1] if n & 1 else []) + ([2] if n & 2 else []) + [4] * (n // 4):
        r = done - m
        if done < n:
            block(A, range(r, done), done, n, c, form)
        for i in range(done - 1, r - 1, -1):
            c[i] = complex(*product(d[i], c[i], form == 0))
            for k in range(r, i):
                c[k] = less(c[k], c[i], A[k][i], form == 0)
        done = r
    return c


def prepare(M, form):
    A = [[complex(x) for x in row] for row in M]
    swaps = eliminate(A, form)
    return A, swaps, [reciprocal(A[i][i], form == 0) for i in range(len(A))]


def one_solution(M, b):
    A, swaps, d = prepare(M, FORM)
    return substitute(A, swaps, d, [complex(x) for x in b], FORM)


def one_inverse(M):
    A, swaps, d = prepare(M, FORM)
    n = len(A)
    columns = [substitute(A, swaps, d, [complex(i == j) for i in range(n)], FORM) for j in range(n)]
    return [[columns[j][i] for j in range(n)] for i in range(n)]
