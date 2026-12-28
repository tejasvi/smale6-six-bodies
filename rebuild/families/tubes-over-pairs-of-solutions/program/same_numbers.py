"""same_numbers.py: numpy's solve, inv, lstsq, norm and products for the small matrices of this folder in a fixed order of operations (fixed_linear_v5.c, fixed_fit.c),
so that the last digits are the same on every processor. make.sh compiles the two files and names the library in SAME_LIB; without it numpy's own functions stay."""
import ctypes, os
import numpy as np
LIB = ctypes.CDLL(os.environ['SAME_LIB']) if os.environ.get('SAME_LIB') else None
own_solve, own_inv, own_lstsq, own_norm = np.linalg.solve, np.linalg.inv, np.linalg.lstsq, np.linalg.norm
G = np.linspace(-1, 1, 5)
GRID = np.array([[1, u, v, u * u, u * v, v * v] for u in G for v in G], dtype=float)          # the matrix that fit_quadratic is made for


def at(a):
    return ctypes.c_void_p(a.ctypes.data)


def solve(a, b):
    if a.shape == (7, 7) and b.shape == (7,):
        a_, x = np.ascontiguousarray(a, complex), np.array(b, complex)
        LIB.solve_one(7, at(a_), at(x), 0)
        if np.all(np.isfinite(x)):
            return x
    return own_solve(a, b)                                                                    # a singular matrix: numpy raises


def inv(a):
    a_, y = np.ascontiguousarray(a, complex), np.empty((7, 7), complex)
    if a.shape == (7, 7) and LIB.inverse(1, 7, at(a_), at(y), 0) == 0 and np.all(np.isfinite(y)):
        return y
    return own_inv(a)


def lstsq(a, b, rcond=None):
    if a.shape == (25, 6) and b.shape == (25,) and np.array_equal(a, GRID):
        b_, x = np.ascontiguousarray(b, complex), np.empty(6, complex)
        LIB.fit_quadratic(at(b_), at(x))
        return x, None, None, None
    if a.shape[1] == 2 and b.ndim == 2:
        a_, b_, x = np.ascontiguousarray(a, complex), np.ascontiguousarray(b, complex), np.empty((2, b.shape[1]), complex)
        if LIB.fit_two(len(a), b.shape[1], at(a_), at(b_), at(x)) == 0:
            return x, None, None, None
    return own_lstsq(a, b, rcond=rcond)


def norm(v):
    return np.float64(LIB.norm_seven(at(np.ascontiguousarray(v)))) if v.shape == (7,) and v.dtype == float else own_norm(v)


def mul(a, b):
    """a @ b for a 7 x 7 matrix and a vector or matrix with 7 rows, both real or both complex"""
    if LIB is None:
        return a @ b
    a_, b_ = np.ascontiguousarray(a), np.ascontiguousarray(b)
    y = np.empty(b.shape, a.dtype)
    if a.dtype == float:
        LIB.product_seven(at(a_), at(b_), at(y))
    else:
        LIB.small_product(7, 7, 1 if b.ndim == 1 else b.shape[1], at(a_), at(b_), at(y), 0)
    return y


if LIB is not None:
    LIB.norm_seven.restype = ctypes.c_double
    np.linalg.solve, np.linalg.inv, np.linalg.lstsq, np.linalg.norm = solve, inv, lstsq, norm
