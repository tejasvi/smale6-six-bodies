"""Tubes over a box |s - sc| <= rs, |A - Ac| <= rA, |Tau - Tc| <= rT: one around a root (u2, u3), and one around a solution above it.

A tube has centres (polynomials of degree 6 in the three box coordinates z), radii, and an approximate inverse of the matrix of derivatives (degree 2).
Centres and inverse are found with double numbers: Newton steps from the middle of the box out to 16 x 16 x 16 points with |z| = 1, a discrete Fourier
transform, coefficients rounded to multiples of 2^-60. The radii are found in whole numbers (exact.py)."""
import ctypes
from fractions import Fraction as Fr

import numpy as np

import equations as eq
import exact
from exact import ONE

N = 16
K = exact.monomials(6)
PLACE = [K.index(a) for a in sorted(K, key=lambda a: (sum(a), a[2], a[1], a[0]))]      # the order in a packed number
STEPS = np.arange(33) / 32
# exp(2 pi i k / 16) as double numbers, written down so that no library decides about the last digit
CIRCLE = np.array([complex(*map(float.fromhex, w.split(','))) for w in """
    0x1.0000000000000p+0,0 0x1.d906bcf328d46p-1,0x1.87de2a6aea963p-2 0x1.6a09e667f3bcdp-1,0x1.6a09e667f3bccp-1
    0x1.87de2a6aea964p-2,0x1.d906bcf328d46p-1 0x1.1a62633145c07p-54,0x1.0000000000000p+0 -0x1.87de2a6aea962p-2,0x1.d906bcf328d46p-1
    -0x1.6a09e667f3bccp-1,0x1.6a09e667f3bcdp-1 -0x1.d906bcf328d46p-1,0x1.87de2a6aea965p-2 -0x1.0000000000000p+0,0x1.1a62633145c07p-53
    -0x1.d906bcf328d47p-1,-0x1.87de2a6aea961p-2 -0x1.6a09e667f3bcep-1,-0x1.6a09e667f3bccp-1 -0x1.87de2a6aea96dp-2,-0x1.d906bcf328d44p-1
    -0x1.a79394c9e8a0ap-53,-0x1.0000000000000p+0 0x1.87de2a6aea967p-2,-0x1.d906bcf328d45p-1 0x1.6a09e667f3bcbp-1,-0x1.6a09e667f3bcep-1
    0x1.d906bcf328d44p-1,-0x1.87de2a6aea96ep-2""".split()])
TORUS = [t.ravel() for t in np.meshgrid(CIRCLE, CIRCLE, CIRCLE, indexing='ij')]
POWERS = [[t ** a for a in range(7)] for t in TORUS]
BINOMIAL = [[1]]
for _n in range(1, 7):
    BINOMIAL.append([1] + [BINOMIAL[-1][_i] + BINOMIAL[-1][_i + 1] for _i in range(_n - 1)] + [1])
LIB, SYSTEMS, TESTS = [], {}, {}


def load(newton, whole_numbers):
    f = ctypes.CDLL(newton).newton_steps
    vp, ci = ctypes.c_void_p, ctypes.c_int
    f.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, vp, vp, ci, vp]
    LIB[:] = [f, ctypes.CDLL(whole_numbers)]


def system(kind, r=None, c=None):
    """the equations for double numbers; kind: root or a chart"""
    if (kind, r, c) not in SYSTEMS:
        if len(SYSTEMS) > 400:
            SYSTEMS.clear()
        SYSTEMS[kind, r, c] = eq.System(2, eq.root(eq.ROOT)) if kind == 'root' else eq.System(5, eq.CHARTS[kind], r, c)
    return SYSTEMS[kind, r, c]


def test(kind, r=None, c=None):
    """the same equations for the exact test"""
    if (kind, r, c) not in TESTS:
        if len(TESTS) > 400:
            TESTS.clear()
        TESTS[kind, r, c] = exact.Test(2 if kind == 'root' else 5, *eq.program(eq.root(eq.ROOT) if kind == 'root' else eq.CHARTS[kind], r, c), LIB[1])
    return TESTS[kind, r, c]


def newton(system, z, pv, steps):
    """steps Newton steps at many points; z: unknowns x points (changed in place), pv: parameters x points"""
    ar = [a.ctypes.data_as(ctypes.c_void_p) for a in system.arrays]
    work = np.empty(64 * len(system.arrays[0]))
    if LIB[0](len(system.arrays[0]), *ar[:5], system.n, *ar[5:], z.shape[1], pv.ctypes.data, z.ctypes.data, steps, work.ctypes.data):
        raise ArithmeticError('zero pivot')


class Box:
    """middle and half width of s, A, Tau"""

    def __init__(self, par):
        self.par, self.path = par, None
        self.centre = tuple(float(c) for c, _ in par)
        self.six = [int(v * ONE) for p in par for v in p]

    def points(self):
        """the parameters at the points of every step"""
        return [np.array([np.asarray(float(c) + float(r) * (sv * t), dtype=complex) for (c, r), t in zip(self.par, TORUS)]) for sv in STEPS]

    def pins(self):
        """the parameters as polynomials"""
        out = []
        for i in range(3):
            co = [0] * 84
            co[0], co[K.index(tuple(int(j == i) for j in range(3)))] = self.six[2 * i:2 * i + 2]
            out.append(exact.model((co, [0] * 84)))
        return out


def move(state, a, b, steps):
    """Newton steps for (u2, u3) and for all solutions in chart h along the segment from the parameters a to b"""
    u, z = np.array([[state[0]], [state[1]]]), state[2].T.copy()
    for k in range(1, steps + 1):
        f = k / steps
        p = [a[i] + (b[i] - a[i]) * f for i in range(3)]
        newton(system('root'), u, np.array([[complex(v)] for v in p]), 5)
        newton(system('h', (0,) * 5, (0,) * 5), z, np.array([np.full(z.shape[1], complex(v)) for v in p + [u[0, 0], u[1, 0]]]), 5)
    return complex(u[0, 0]), complex(u[1, 0]), z.T.copy()


def path_of_root(box, u):
    """parameters and (u2, u3) at the points of every step, once for a box"""
    if box.path is None:
        z, box.path = np.array([np.full(N ** 3, v, dtype=complex) for v in u]), []
        for pv in box.points():
            newton(system('root'), z, pv, 4)
            box.path.append(np.vstack([pv, z]))
    return box.path


def coefficients(vals, deg):
    C = np.fft.fftn(np.asarray(vals).reshape(N, N, N), axes=(-3, -2, -1)) / N ** 3
    return {(i, j, k): C[i, j, k] for i in range(deg + 1) for j in range(deg + 1 - i) for k in range(deg + 1 - i - j)}


def whole(co):
    return tuple([int(round(float(part(co[a])) * ONE)) if a in co else 0 for a in K] for part in (np.real, np.imag))


def fit(equations, z, pv):
    """centres (n pairs of 84 whole numbers) and inverse of the matrix of derivatives (n x n pairs)"""
    n = equations.n
    cos = [coefficients(v, 6) for v in z]
    c = [sum(v * POWERS[0][a[0]] * POWERS[1][a[1]] * POWERS[2][a[2]] for a, v in co.items()) for co in cos]
    J = equations.matrix(c, list(pv))
    J = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), (N ** 3,)) for j in range(n)], -1) for i in range(n)], -2)
    Yv = np.linalg.inv(J)
    return [whole(co) for co in cos], [[whole(coefficients(Yv[..., i, j], 2)) for j in range(n)] for i in range(n)]


def root_tube(box, u):
    """centres and radii of the tube around the root over a box"""
    path = path_of_root(box, u)
    cen, Y = fit(system('root'), path[-1][3:], path[-1][:3])
    return cen, test('root').radii(cen, Y, box.pins())


def carried(tube, cn, hn, k):
    """the tube over the part z -> (cn + hn z) / 2^k of its box: coefficients rounded to the nearest whole number, the sum of the errors goes into the radius"""
    rows, Q, cens, rads = [[[BINOMIAL[a][j] * cn[i] ** (a - j) * hn[i] ** j for j in range(a + 1)] for a in range(7)] for i in range(3)], 1 << 18 * k, [], []
    for c, rad in zip(*tube):
        new, error = [], 0
        for part in c:
            out = {}
            for a, x in zip(K, part):
                if x:
                    f = x << k * (18 - sum(a))
                    for j0, v0 in enumerate(rows[0][a[0]]):
                        for j1, v1 in enumerate(rows[1][a[1]]):
                            for j2, v2 in enumerate(rows[2][a[2]]):
                                out[j0, j1, j2] = out.get((j0, j1, j2), 0) + f * v0 * v1 * v2
            new.append([(2 * out.get(a, 0) + Q) // (2 * Q) for a in K])
            error += sum(abs(out.get(a, 0) - Q * v) for a, v in zip(K, new[-1]))
        cens.append(new)
        rads.append(rad + (error + Q - 1) // Q)
    return cens, rads


def in_chart(kind, z, u2, u3):
    """a solution (x, y, h12, h13, h23) in chart x or v"""
    x, y, h12, h13, h23 = (complex(v) for v in z)
    c12, c13, c23 = h12 * x, h13 * y, h23 * x * y
    return [u2 * x if kind == 'x' else 1 / (u2 * x), y / x, c12 / u2, c13 / u2, c23 / x]


def exponents(kind, z, u2, u3, centre):
    """the powers of two for equations and unknowns, from the matrix of derivatives at a solution"""
    J = system(kind, (0,) * 5, (0,) * 5).matrix([np.array([v]) for v in in_chart(kind, z, u2, u3)], [np.array([complex(v)]) for v in centre + (u2, u3)])
    return eq.balance(np.array([[complex(np.ravel(J[i][j])[0]) for j in range(5)] for i in range(5)]))


def tube(box, kind, u, z, r, c, root):
    """the tube around the solution z (chart h, middle of the box) over the root u; root: the tube around the root over this box"""
    path, equations = path_of_root(box, u), system(kind, r, c)
    w = np.array([np.full(N ** 3, v / 2.0 ** e, dtype=complex) for v, e in zip(in_chart(kind, z, *u), c)])
    for pv in path:
        newton(equations, w, pv, 4)
    cen, Y = fit(equations, w, path[-1])
    rad = test(kind, r, c).radii(cen, Y, box.pins() + [exact.model(q, v) for q, v in zip(*root)])
    if rad is None:
        raise SystemExit('no tube')
    return cen, rad, Y


def packed(coefs):
    """one number: power of two (8 bits), width (8), count (10), then sign and size of each coefficient"""
    v = [coefs[p] for p in PLACE]
    while v and v[-1] == 0:
        v.pop()
    e = min([min((x & -x).bit_length() - 1 for x in v if x)] + [255]) if v else 0
    w = max([(abs(x) >> e).bit_length() for x in v] + [0]) + 1
    return e | w << 8 | len(v) << 16 | sum((abs(x) >> e << 1 | (x < 0)) << w * k for k, x in enumerate(v)) << 26
