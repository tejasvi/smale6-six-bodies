"""Tubes: for a root of n equations that hangs on three real parameters in a box, a polynomial in the parameters and radii such that
exactly one root lies within the radii of the polynomial, for every point of the box.

The box is |z_1|, |z_2|, |z_3| <= 1 (also for complex z).  Newton's method follows the root from the centre to a grid of 16^3
points on |z_k| = 1; a Fourier transform gives the polynomial of degree 6, and another one the inverse of the Jacobian.  All
numbers are then rounded to whole multiples of 2^-60, and the radii come from the exact check."""
import numpy as np

import engine as E
from nodes import Builder, with_derivatives

N = 16
STEPS = np.linspace(0, 1, 33)
# exp(2 pi i k / 16) as the C library of the first run gave them
_W = np.array([complex(float.fromhex(a), float.fromhex(b)) for a, b in (
    line.split() for line in open(__file__.replace('tubes.py', '../data/roots_of_unity.txt')))])
T = [t.ravel() for t in np.meshgrid(_W, _W, _W, indexing='ij')]
_POWER = [[None] + [t ** k for k in range(1, E.DEGREE + 1)] for t in T]
_GRID = [(a, b, c) for a in range(N // 2) for b in range(N // 2) for c in range(N // 2) if a + b + c <= E.DEGREE]
_AT = tuple(np.array(v) for v in zip(*E.MONOMIALS))
_SUM = np.array([sum(a) for a in E.MONOMIALS])


def box_models(centres, halves):
    """the three parameters c_k + r_k z_k, exactly"""
    out = []
    for k, (c, r) in enumerate(zip(centres, halves)):
        c, r = c * E.ONE, r * E.ONE
        assert c.denominator == 1 and r.denominator == 1
        out.append(E.model([int(c)] + [int(r) if j == k else 0 for j in range(3)]))
    return out


def constant(v):
    return E.model([v])


def box_path(centres, halves):
    """the three parameters at all grid points for every place of the path (steps x 3 x points)"""
    return np.stack([np.stack([np.asarray(float(c) + float(r) * (s * t), dtype=complex) for c, r, t in zip(centres, halves, T)]) for s in STEPS])


def _transform(values):
    return np.fft.fftn(values.reshape(N, N, N), axes=(-3, -2, -1)) / N ** 3


def _whole(c, degree):
    c = c[_AT]
    keep = _SUM <= degree
    return E.model(*([int(v) for v in np.where(keep, np.rint(p * float(E.ONE)), 0.0).tolist()] for p in (c.real, c.imag)))


class Equations:
    """n equations as a program, in the three forms that are needed"""

    def __init__(self, rows, n):
        """rows: a function that writes the n equations with a Builder"""
        self.n = n
        self.b = Builder(n)
        self.f = rows(self.b)
        prog, outs = self.b.emit(self.f)
        own = len(self.b.nodes)
        zero = self.b.cst(0, 0)
        self.j = [zero if self.b.d(f, k) is None else self.b.d(f, k) for f in self.f for k in range(n)]
        self.track = E.Program(*self.b.emit(self.f + self.j, own))
        self.exact = E.Program(prog, outs)
        self.exact_derivative = E.Program(*with_derivatives(prog, outs, n))


class Tube:
    """centre: n models, inverse: n x n models, radii: n whole numbers"""

    def __init__(self, centre, inverse, radii):
        self.centre, self.inverse, self.radii = centre, inverse, radii

    def models(self):
        return [E.wider(c, r) for c, r in zip(self.centre, self.radii)]


def tube(eq, start, moving, fixed, pins):
    """the tube of the root that starts at `start` in the centre of the box, with the path of the root.
    moving, fixed: the parameters in floating point, pins: the same as models"""
    n = eq.n
    z, path = E.track(eq.track, n, start, moving, fixed)
    series = [_transform(v) for v in z]
    centre = [_whole(c, E.DEGREE) for c in series]
    at = []
    for c in series:
        s = 0
        for a in _GRID:
            v = c[(Ellipsis,) + a]
            for p, k in zip(_POWER, a):
                if k:
                    v = v * p[k]
            s = s + v
        at.append(s)
    points = T[0].shape
    pv = list(moving[-1]) + [np.full(points, complex(v)) for v in fixed]
    jac = eq.b.evaluate(eq.j, at, pv)
    jac = np.stack([np.stack([np.broadcast_to(np.asarray(jac[i * n + j], dtype=complex), points) for j in range(n)], -1) for i in range(n)], -2)
    inverse = E.inverse(jac)
    for degree in (2, E.DEGREE):
        y = [_whole(_transform(inverse[..., i, j]), degree) for i in range(n) for j in range(n)]
        rad = E.tube(eq.exact, eq.exact_derivative, E.stack(centre), E.stack(y), E.stack(pins))
        if rad:
            return Tube(centre, y, rad), path
    raise ArithmeticError('no tube')
