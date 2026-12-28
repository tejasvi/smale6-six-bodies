"""numerics.py: the floating-point steps: values on a torus, their Taylor coefficients by Fourier sums, and Newton's method (newton.c).

The last digits of these steps depend on the numerical library. All files were made with numpy 2.5.5 and with the switches below: they make
every processor with AVX2 use the same kernels. They have to be set before numpy starts, so import this module first."""
import os
for _k, _v in (('OPENBLAS_CORETYPE', 'Haswell'), ('NPY_DISABLE_CPU_FEATURES', 'X86_V4 AVX512_ICL AVX512_SPR'), ('OPENBLAS_NUM_THREADS', '1'),
               ('OMP_NUM_THREADS', '1')):
    os.environ[_k] = _v
import ctypes
import warnings
with warnings.catch_warnings():
    warnings.simplefilter('ignore')        # numpy says so when the processor has no AVX-512 that could be switched off
    import numpy as np
import models as M

OPS = {'fv': 0, 'pv': 1, 'cst': 2, 'add': 3, 'sub': 4, 'neg': 5, 'mul': 6, 'smul': 7}
_LIB = []
_PROG = {}


def lib():
    if not _LIB:
        L = ctypes.CDLL(os.environ['NEWTON_LIB'])
        p, i = ctypes.c_void_p, ctypes.c_int
        L.newton_c.restype = i
        L.newton_c.argtypes = [i, p, p, p, p, p, i, p, p, i, p, p, i, p, p]
        _LIB.append(L)
    return _LIB[0]


def compiled(sysm):
    """the node list of F and J as arrays for newton.c"""
    if id(sysm) not in _PROG:
        B = sysm.B
        order = B.order(list(sysm.F) + [o for row in sysm.J for o in row])
        pos = {v: i for i, v in enumerate(order)}
        nn = len(order)
        op, a1, a2 = (np.zeros(nn, np.int32) for _ in range(3))
        cr, ci = np.zeros(nn), np.zeros(nn)
        npv = 0
        for i, v in enumerate(order):
            t = B.nodes[v]
            op[i] = OPS[t[0]]
            if t[0] in ('fv', 'pv'):
                a1[i] = t[1]
                if t[0] == 'pv':
                    npv = max(npv, t[1] + 1)
            elif t[0] == 'cst':
                cr[i], ci[i] = t[1] / B.ONE, t[2] / B.ONE
            elif t[0] in ('add', 'sub', 'mul'):
                a1[i], a2[i] = pos[t[1]], pos[t[2]]
            elif t[0] == 'neg':
                a1[i] = pos[t[1]]
            else:
                cr[i], a1[i] = float(t[1]), pos[t[2]]
        fo = np.array([pos[o] for o in sysm.F], np.int32)
        jo = np.array([pos[o] for row in sysm.J for o in row], np.int32)
        _PROG[id(sysm)] = (sysm, nn, npv, (op, a1, a2, cr, ci), (fo, jo), np.empty(nn * 64, np.complex128))
    return _PROG[id(sysm)]


def newton(sysm, z, pv, iters=6):
    """(roots, size of the last step) for arrays of parameters"""
    _, nn, npv, A, O, work = compiled(sysm)
    shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
    P = int(np.prod(shp))
    Z = np.empty((sysm.n, P), np.complex128)
    Zv = Z.reshape((sysm.n,) + shp)
    for k in range(sysm.n):
        Zv[k] = z[k]
    PV = np.empty((npv, P), np.complex128)
    PVv = PV.reshape((npv,) + shp)
    for q in range(npv):
        PVv[q] = pv[q]
    err = np.zeros(1)
    d = [a.ctypes.data for a in A + O]
    if lib().newton_c(nn, d[0], d[1], d[2], d[3], d[4], sysm.n, d[5], d[6], P, PV.ctypes.data, Z.ctypes.data, int(iters), err.ctypes.data, work.ctypes.data):
        raise np.linalg.LinAlgError('a pivot is zero')
    return [Zv[k] for k in range(sysm.n)], np.float64(err[0])


def torus3(N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    T0, T1, T2 = np.meshgrid(w, w, w, indexing='ij')
    return T0.ravel(), T1.ravel(), T2.ravel()


def taylor3(vals, N, d):
    """the Taylor coefficients up to degree d of a function given on the torus"""
    C = np.fft.fftn(np.asarray(vals).reshape((N, N, N)), axes=(-3, -2, -1)) / N ** 3
    return {(a0, a1, a2): C[a0, a1, a2] for a0 in range(d + 1) for a1 in range(d + 1 - a0) for a2 in range(d + 1 - a0 - a1)}


def value3(co, t0, t1, t2):
    return sum(c * t0 ** a[0] * t1 ** a[1] * t2 ** a[2] for a, c in co.items())


def packed(ly, co):
    """the coefficients rounded to whole numbers at the scale 2^SC, packed (real part, imaginary part)"""
    P = tuple(ly.pack({a: int(round(float(f(c)) * ly.ONE)) for a, c in co.items()}) for f in (np.real, np.imag))
    assert M.data(ly, *P)[1], 'a coefficient does not fit into its slot'
    return P
