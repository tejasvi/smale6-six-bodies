"""The two inner loops in C (engine.c), and the exact arithmetic with polynomials that Lean repeats.

A model is a polynomial of degree <= 6 in three variables z_1, z_2, z_3 with complex coefficients in units of 2^-60, together with
L >= the sum of all |real| and |imaginary| parts and a bound e of what is left out, for |z_k| <= 1.  An array of models is a numpy
array of 64-bit words, 170 numbers of 128 bits each: 84 real parts, 84 imaginary parts, L, e."""
import ctypes
import itertools
import os

import numpy as np

SCALE = 60
ONE = 1 << SCALE
DEGREE = 6
MONOMIALS = sorted((a for a in itertools.product(range(DEGREE + 1), repeat=3) if sum(a) <= DEGREE), key=lambda a: (sum(a), tuple(-x for x in a)))
NK = len(MONOMIALS)
WORDS = 2 * NK + 2
READS = {'add': lambda t: t[1:], 'sub': lambda t: t[1:], 'mul': lambda t: t[1:], 'neg': lambda t: t[1:], 'smul': lambda t: t[2:]}
OPS = {'fv': 0, 'pv': 1, 'cst': 2, 'add': 3, 'sub': 4, 'neg': 5, 'mul': 6, 'smul': 7}



class _Program(ctypes.Structure):
    _fields_ = [('nodes', ctypes.c_int), ('places', ctypes.c_int)] + [(k, ctypes.c_void_p) for k in ('op', 'a', 'b', 'to', 'out', 'cr', 'ci', 'cst')]


_lib = ctypes.CDLL(os.environ['ENGINE'])
_big = sorted((a for a in itertools.product(range(2 * DEGREE + 1), repeat=3) if sum(a) <= 2 * DEGREE), key=lambda a: (sum(a), tuple(-x for x in a)))
_place = {a: k for k, a in enumerate(_big)}
assert _big[:NK] == MONOMIALS
_slot = np.array([[_place[tuple(x + y for x, y in zip(a, b))] for b in MONOMIALS] for a in MONOMIALS], np.int16)
_lib.monomials(_slot.ctypes.data_as(ctypes.c_void_p))


class TooLarge(ArithmeticError):
    pass


def _p(a):
    return a.ctypes.data_as(ctypes.c_void_p)


def _words(numbers):
    return b''.join(int(v).to_bytes(16, 'little', signed=True) for v in numbers)


def model(re, im=(), e=0):
    """one model from the lists of its coefficients (missing ones are zero)"""
    re, im = [int(v) for v in re], [int(v) for v in im]
    big = sum(abs(v) for v in re) + sum(abs(v) for v in im)
    return np.frombuffer(_words(re + [0] * (NK - len(re)) + im + [0] * (NK - len(im)) + [big, int(e)]), np.uint64).reshape(WORDS, 2)


def stack(models):
    return np.ascontiguousarray(np.stack(models)) if len(models) else np.zeros((1, WORDS, 2), np.uint64)


def wider(m, r):
    """the model with r added to the bound of the rest"""
    out = np.array(m)
    out[WORDS - 1] = np.frombuffer(_words([number(m, WORDS - 1) + int(r)]), np.uint64)
    return out


def number(m, k):
    return int.from_bytes(m[k].tobytes(), 'little', signed=True)


def coefficients(m):
    b = m.tobytes()
    v = [int.from_bytes(b[16 * k:16 * k + 16], 'little', signed=True) for k in range(2 * NK)]
    return v[:NK], v[NK:]


class Program:
    """a list of nodes ('fv', j) ('pv', k) ('cst', a, b) ('add', x, y) ('sub', x, y) ('neg', x) ('mul', x, y) ('smul', k, x), where
    x and y count backwards (1 = the node before), with the numbers of its outputs"""

    def __init__(self, nodes, outputs):
        n = len(nodes)
        self.op, self.a, self.b, self.to = (np.zeros(n, np.int32) for _ in range(4))
        self.cr, self.ci = np.zeros(n), np.zeros(n)
        reads = [[i - v for v in READS.get(t[0], lambda t: ())(t)] for i, t in enumerate(nodes)]
        last = list(range(n))
        for i, r in enumerate(reads):
            for v in r:
                last[v] = i
        for v in outputs:
            last[v] = n
        place, free, places = [0] * n, [], 0
        for i, r in enumerate(reads):
            if free:
                place[i] = free.pop()
            else:
                place[i] = places
                places += 1
            free += [place[v] for v in set(r) if last[v] == i]
            if last[i] == i:
                free.append(place[i])
        self.to[:] = place
        self.out = np.array([place[v] for v in outputs], np.int32)
        cst = [0] * (2 * n)
        for i, (t, r) in enumerate(zip(nodes, reads)):
            o = t[0]
            self.op[i] = OPS[o]
            if o in ('fv', 'pv'):
                self.a[i] = t[1]
            elif o == 'cst':
                self.cr[i], self.ci[i] = t[1] / ONE, t[2] / ONE
                cst[2 * i], cst[2 * i + 1] = t[1], t[2]
            else:
                self.a[i], self.b[i] = place[r[0]], place[r[-1]]
                if o == 'smul':
                    self.cr[i] = float(t[1])
                    cst[2 * i] = t[1]
        self.cst = np.frombuffer(_words(cst), np.uint64)
        self.c = _Program(n, places, *(v.ctypes.data for v in (self.op, self.a, self.b, self.to, self.out, self.cr, self.ci, self.cst)))

    def values(self, unknowns, pins):
        """the outputs in exact arithmetic, and whether all guards hold"""
        res = np.zeros((len(self.out), WORDS, 2), np.uint64)
        code = _lib.values(ctypes.byref(self.c), _p(unknowns), _p(pins), len(res), _p(res))
        if code > 1:
            raise TooLarge(code)
        return list(res), code == 0


def product(x, y):
    res = np.zeros((WORDS, 2), np.uint64)
    x, y = np.ascontiguousarray(x), np.ascontiguousarray(y)
    code = _lib.product(_p(res), _p(x), _p(y))
    if code > 1:
        raise TooLarge(code)
    return res, code == 0


def track(program, n, start, moving, fixed, iters=4):
    """Newton's method along a path: `moving` (steps x k x points) parameters that change with the point, `fixed` the others.
    program: outputs = n rows, then their n x n derivatives.  All points at the end, and after every step."""
    steps, k, points = moving.shape
    z = np.empty((n, points), np.complex128)
    z[:] = np.array(start, np.complex128)[:, None]
    path = np.empty((steps, n, points), np.complex128)
    fixed = np.array(list(fixed) + [0], np.complex128)
    moving = np.ascontiguousarray(moving, np.complex128)
    code = _lib.track(ctypes.byref(program.c), n, points, k, steps, _p(moving), _p(fixed), _p(z), iters, _p(path))
    if code:
        raise np.linalg.LinAlgError('zero pivot')
    return z, path


def tube(equations, derivatives, centre, inverse, pins, tries=12):
    """radii such that every point of the box has exactly one root within them round the centre, or None (see engine.c)"""
    rad = np.zeros((len(centre), 2), np.uint64)
    code = _lib.tube(len(centre), ctypes.byref(equations.c), ctypes.byref(derivatives.c), _p(centre), _p(inverse), _p(pins), tries, _p(rad))
    return None if code else [int.from_bytes(v.tobytes(), 'little') for v in rad]


def holds(equations, derivatives, centre, inverse, pins, radii):
    """the same test for given radii"""
    rad = np.frombuffer(_words(radii), np.uint64).copy()
    return _lib.tube(len(centre), ctypes.byref(equations.c), ctypes.byref(derivatives.c), _p(centre), _p(inverse), _p(pins), 0, _p(rad)) == 0


def inverse(a):
    """inverses of a stack of complex matrices (see inverse.c)"""
    a = np.ascontiguousarray(a, complex)
    out = np.empty_like(a)
    n = a.shape[-1]
    if _lib.inverse(a.size // (n * n), n, _p(a), _p(out), 1):
        raise ValueError(n)
    return out
