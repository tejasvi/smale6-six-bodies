"""small complex linear systems, inverses and products, and the way of a solution over a box, by a small C library (linear.c), with the digits that numpy gives on a processor with AVX-512 or without it, on every processor"""
import ctypes
import os
import numpy as np
SKY = int(os.environ.get('SKY', '1'))
LIB = ctypes.CDLL(os.environ['LINEAR']) if os.environ.get('LINEAR') else None


def solve(a, b):
    a, b = np.asarray(a), np.asarray(b)
    n = a.shape[-1]
    if LIB is None or n > 22 or not (np.iscomplexobj(a) or np.iscomplexobj(b)) or not (b.ndim == 1 and a.ndim == 2 or b.ndim == a.ndim and b.shape[-1] == 1):
        return np.linalg.solve(a, b)
    m = np.ascontiguousarray(a, dtype=complex)
    v = np.ascontiguousarray(b, dtype=complex)
    x = np.empty(b.shape, dtype=complex)
    LIB.zsolve(int(np.prod(a.shape[:-2], dtype=int)), n, ctypes.c_void_p(m.ctypes.data), ctypes.c_void_p(v.ctypes.data), ctypes.c_void_p(x.ctypes.data), SKY)
    return x if np.isfinite(x).all() else np.linalg.solve(a, b)


def inv(a):
    a = np.asarray(a)
    n = a.shape[-1]
    if LIB is None or n > 22 or not np.iscomplexobj(a):
        return np.linalg.inv(a)
    m = np.ascontiguousarray(a, dtype=complex)
    x = np.empty(a.shape, dtype=complex)
    LIB.zinv(int(np.prod(a.shape[:-2], dtype=int)), n, ctypes.c_void_p(m.ctypes.data), ctypes.c_void_p(x.ctypes.data), SKY)
    return x if np.isfinite(x).all() else np.linalg.inv(a)


def times(a, b):
    """a @ b for a matrix and a matrix or a vector"""
    a, b = np.asarray(a), np.asarray(b)
    if LIB is None or a.ndim != 2 or b.ndim > 2 or max(a.shape + b.shape) > 22 or not (np.iscomplexobj(a) or np.iscomplexobj(b)):
        return a @ b
    p = np.ascontiguousarray(a, dtype=complex)
    q = np.ascontiguousarray(b, dtype=complex)
    m = 1 if b.ndim == 1 else b.shape[1]
    x = np.empty((a.shape[0],) if b.ndim == 1 else (a.shape[0], m), dtype=complex)
    LIB.small_product(a.shape[0], a.shape[1], m, ctypes.c_void_p(p.ctypes.data), ctypes.c_void_p(q.ctypes.data), ctypes.c_void_p(x.ctypes.data), 1 - SKY)
    return x


def program(fs, prog, outs):
    """a straight-line program as linear.c takes it: step 0 is the number 0, an operand x means x steps back"""
    one, q = 2.0 ** fs.SC, [(2, 0, 0, 0., 0.)]
    for n, nd in enumerate(prog):
        def at(x):
            i = n - 1 - (x - 1 if x >= 1 else 0)
            return i + 1 if 0 <= i < n else 0
        t = nd[0]
        if t == 'fv':
            q.append((0, nd[1], 0, 0., 0.))
        elif t == 'pv':
            q.append((1, nd[1], 0, 0., 0.) if nd[1] < 3 else (2, 0, 0, 0., 0.))
        elif t == 'cst':
            q.append((2, 0, 0, nd[1] / one, nd[2] / one))
        elif t == 'neg':
            q.append((5, at(nd[1]), 0, 0., 0.))
        elif t == 'smul':
            q.append((7, at(nd[2]), 0, float(nd[1]), 0.))
        else:
            q.append(({'add': 3, 'sub': 4, 'mul': 6}[t], at(nd[1]), at(nd[2]), 0., 0.))
    a = [np.array(x, dtype=np.int32) for x in list(zip(*q))[:3]] + [np.array(x, dtype=float) for x in list(zip(*q))[3:]] + [np.array([k + 1 for k in outs], dtype=np.int32)]
    return a, [len(q)] + [ctypes.c_void_p(x.ctypes.data) for x in a]


def follow(fs, seed, c, h, Z):
    """from the solution at the centre c to the solutions at the 1,728 points Z of the box, 40 steps; None: not a case for the library"""
    if LIB is None or len(Z) != 3 or Z[0].shape != (1728,) or fs.m > 20:
        return None
    if not hasattr(fs, 'steps'):
        fs.steps = program(fs, fs.K['FP'], fs.K['FO']) + program(fs, fs.K['JP'], [k for row in fs.K['JO'] for k in row])
    z = np.empty((fs.m, 1728), dtype=complex)
    a = [np.array(x, dtype=t) for x, t in (([complex(v) for v in seed], complex), ([float(v) for v in c], float), ([float(v) for v in h], float))] + [np.array(Z, dtype=complex)]
    last = ctypes.c_double()
    r = LIB.follow(*fs.steps[1], *fs.steps[3], fs.m, *[ctypes.c_void_p(x.ctypes.data) for x in a], ctypes.c_void_p(z.ctypes.data), ctypes.byref(last), 1 - SKY)
    return None if r < 0 else ([z[k].copy() for k in range(fs.m)], r == 1, last.value)
