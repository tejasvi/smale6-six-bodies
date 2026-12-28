"""The small steps of a certificate with the same last digits on every processor.

numpy gives for systems, inverses and products of small matrices other last digits on other processors, because it takes other routines there.
small_steps.c writes the steps of these routines out one by one, in two kinds: DIGITS = d as on processors with AVX-512 (letter s in the
table of the boxes), DIGITS = h as on those without (letter h).
solve and inv: up to 8 rows for complex numbers, up to 14 for real ones (one right side); at(A, B) is A @ B.
Without the compiled file small_steps.py takes the same steps in plain Python, slower."""
import ctypes
import os
import numpy as np
import small_steps as SP

SKY = 1 if os.environ.get('DIGITS', 'd') == 'd' else 0
LIB = None
for _d in (os.environ.get('KERNELS'), os.environ.get('KERNEL_DIR'), os.path.dirname(os.path.abspath(__file__))):
    if _d and LIB is None and os.path.isfile(os.path.join(_d, 'small_steps.so')):
        LIB = ctypes.CDLL(os.path.join(_d, 'small_steps.so'))


def _pairs(a):
    return [_pairs(x) for x in a] if a.ndim == 2 else [(float(x.real), float(x.imag)) for x in a]


def _array(r):
    return np.array([[complex(*x) for x in l] if isinstance(l, list) else complex(*l) for l in r])


def _at(a):
    return ctypes.c_void_p(a.ctypes.data)


def solve(A, b):
    if np.ndim(A) == 3:                                  # a stack of systems, each with its right side as a matrix of one column
        b = np.asarray(b)
        assert b.ndim == 3 and b.shape[2] == 1
        if LIB is None or not (np.iscomplexobj(A) or np.iscomplexobj(b)):
            return np.array([solve(x, y[:, 0])[:, None] for x, y in zip(A, b)]).reshape(b.shape)
        A, f = np.ascontiguousarray(A, complex), np.ascontiguousarray(b, complex)
        assert A.shape == (len(f), f.shape[1], f.shape[1]) and f.shape[1] <= 8
        x = np.empty(f.shape, complex)
        if len(f) and LIB.fixed_zsolve(SKY, f.shape[1], len(f), _at(A), _at(f), _at(x)):
            raise np.linalg.LinAlgError('Singular matrix')
        return x
    c = np.iscomplexobj(A) or np.iscomplexobj(b)
    t = complex if c else float
    A, b = np.ascontiguousarray(A, t), np.ascontiguousarray(b, t)
    n = len(b)
    assert A.shape == (n, n) and b.shape == (n,) and n <= (8 if c else 14)
    if LIB is None:
        x = SP.zsolve(_pairs(A), _pairs(b), SKY) if c else SP.dsolve(A.tolist(), b.tolist(), SKY)
        if x is None:
            raise np.linalg.LinAlgError('Singular matrix')
        return _array(x) if c else np.array(x)
    x = np.empty(n, t)
    if LIB.fixed_zsolve(SKY, n, 1, _at(A), _at(b), _at(x)) if c else LIB.fixed_dsolve(SKY, n, _at(A), _at(b), _at(x)):
        raise np.linalg.LinAlgError('Singular matrix')
    return x


def inv(A):
    A = np.ascontiguousarray(A, complex)
    n = len(A)
    assert A.shape == (n, n) and n <= 8
    if LIB is None:
        X = SP.zinv(_pairs(A), SKY)
        if X is None:
            raise np.linalg.LinAlgError('Singular matrix')
        return _array(X)
    X = np.empty((n, n), complex)
    if LIB.fixed_zinv(SKY, n, 1, _at(A), _at(X)):
        raise np.linalg.LinAlgError('Singular matrix')
    return X


def _one_row(a, B):
    """one row times a matrix of one row, or times a vector: plain products, added one after the other"""
    f = lambda x, y: complex(x.real * y.real - x.imag * y.imag, x.real * y.imag + x.imag * y.real)
    if B.ndim == 2:
        assert len(a) == 1
        return np.array([[f(a[0], complex(y)) for y in B[0]]])
    s = f(a[0], complex(B[0]))
    for x, y in zip(a[1:], B[1:]):
        s = s + f(x, complex(y))
    return np.array([s])


def at(A, B):
    A, B = np.ascontiguousarray(A, complex), np.ascontiguousarray(B, complex)
    n, k = A.shape
    assert B.shape[0] == k
    if n == 1:
        return _one_row([complex(x) for x in A[0]], B)
    if LIB is None:
        return _array(SP.ztimes(_pairs(A), _pairs(B), SKY)) if B.ndim == 1 else _array(SP.zproduct(_pairs(A), _pairs(B), SKY))
    if B.ndim == 1:
        y = np.empty(n, complex)
        LIB.fixed_ztimes(SKY, n, k, _at(A), _at(B), _at(y))
        return y
    m = B.shape[1]
    assert m >= 2
    C = np.empty((n, m), complex)
    LIB.fixed_zproduct(SKY, n, k, m, _at(A), _at(B), _at(C))
    return C


def power(x, y):
    """x ** y for an array x of positive numbers and a whole number y, with pow of the C library.
    With AVX-512 numpy has a power routine of its own, which rounds one number in twenty otherwise; what that did to our records stands in data/ends.tsv.xz (path_ends.py)."""
    x = np.asarray(x, float)
    return x * x if y == 2 else np.array([v ** float(y) for v in x.reshape(-1).tolist()]).reshape(x.shape)
