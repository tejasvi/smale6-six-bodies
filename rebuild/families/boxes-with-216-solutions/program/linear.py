"""Linear systems and inverses of small complex matrices in one fixed order of operations (linear.c): the last digits depend on no processor and on no matrix library."""
import ctypes
import numpy as np
from c_code import library


def _run(name, J, out):
    J = np.ascontiguousarray(J, dtype=complex)
    n = getattr(library('linear'), name)(J.shape[0], J.shape[1], ctypes.c_void_p(J.ctypes.data), ctypes.c_void_p(out.ctypes.data), 0)
    if n:
        raise np.linalg.LinAlgError('Singular matrix' if n > 0 else 'more than 16 rows')
    return out


def solve(J, f):
    """x with J x = f for every point; J: (K, n, n), f: (K, n)"""
    return _run('solve', J, np.array(f, dtype=complex, order='C'))


def inverse(J):
    return _run('inverse', J, np.empty(J.shape, dtype=complex))
