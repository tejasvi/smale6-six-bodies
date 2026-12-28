"""cells.py: one cell of a lattice: over the slab |m2 - s0| <= hs and the disc |e - t0| <= rt six polynomials C[i](a, b), a = (m2 - s0) / hs, b = (e - t0) / rt, for the six
unknowns, an approximate inverse Y of the matrix of derivatives with polynomials as entries, scales K[i] and radii r, rs.

The test (Krawczyk, with C and Y moving over the cell): with
    E = bound of Y F(C) and Q = bound of 1 - Y F'(z) K over all z within K[i] r of C[i]
one asks E + 2 Q r <= r and E + 2 Q rs <= rs.  Then the system has exactly one solution within K[i] r of C(a, b) for all a, b, and it lies within K[i] rs."""
import ctypes
import math
import os
from fractions import Fraction as Fr

from series import ONE, Series, Values, UNIT, NOTHING, cut, linear, minus, plus, scaled, size, times
from system import derivative, equations

DEGREES = ((6, 3, 7, 3), (7, 3, 8, 4), (8, 3, 10, 6))    # of C, of Y, of the series in F(C), of those in Y F'
ROOT2 = Fr(99, 70)                                       # above the square root of 2


class Complex(ctypes.Structure):
    _fields_ = [('r', ctypes.c_double), ('i', ctypes.c_double)]


def vector(v):
    return (Complex * len(v))(*[Complex(z.real, z.imag) for z in v])


class Curve:
    """the solutions along the complex parameter e, followed from one of them: chart coordinates y (the parameter first) at the masses m2, m3"""
    def __init__(self, chart, form, cap, tol, m2, m3, y):
        self.lib = ctypes.CDLL(os.path.abspath(os.environ['NUMBERS']))
        self.chart, self.form, self.cap, self.tol = chart, form, cap, ctypes.c_double(tol)
        self.equations = equations(chart)
        self.derivatives = [[derivative(j, P) for j in range(6)] for P in self.equations]
        self.top = [max(k[i] for P in self.equations for k, _ in P) for i in range(8)]
        self.lib.newton.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_void_p, Complex, ctypes.c_int, Complex]
        u = vector(y[1:] + [complex(m3)])
        if not self.lib.newton(chart, form, tol, u, Complex(m2, 0), 0, Complex(y[0].real, y[0].imag)):
            raise ArithmeticError('no solution near the start value')
        self.start = u, complex(m2), y[0]

    def at(self, s, t, start=None):
        """the solution at (m2, e) = (s, t)"""
        u, s0, t0 = start or self.start
        v = (Complex * 6)(*u)
        step = min(0.004, self.cap) if self.cap > 0 else 0.004
        if not self.lib.follow(self.chart, self.form, self.tol, 0, v, vector([s0]), vector([t0]), vector([complex(s)]), vector([t]), ctypes.c_double(step), int(start is not None)):
            raise ArithmeticError('the solution is lost on the way')
        return v, complex(s), t

    def coefficients(self, u, s0, t0, rs, rt):
        """Taylor coefficients of the unknowns and of the inverse matrix, from 16 x 16 points around (s0, t0)"""
        cy, cj = (Complex * (256 * 6))(), (Complex * (256 * 36))()
        d = ctypes.c_double
        if not self.lib.taylor(self.chart, self.form, self.tol, d(self.cap), u, d(s0), vector([t0]), d(rs), d(rt), cy, cj):
            raise ArithmeticError('the solution is lost near a cell')
        return cy, cj


def rounded(c, first, step, degree, factor=1.0):
    """coefficients [a][b] up to total degree, for half the radii of the sample, in units of 2^-60"""
    f = lambda a, b: c[first + step * (16 * a + b)]
    return [[tuple(int(round(v * factor * 0.5 ** a * 0.5 ** b * ONE)) for v in (f(a, b).r, f(a, b).i)) for b in range(degree + 1 - a)] for a in range(degree + 1)]


def bounds(curve, d):
    """F: bounds of the six equations at C;  B: bounds of the entries of 1 - Y F'(C) K"""
    x = [Series(p) for p in d['C']] + [linear((d['s0'], 0), (d['hs'], 0), (0, 0)), linear(d['t0'], (0, 0), (d['rt'], 0))]
    v = Values(d['NV'], x, curve.top)
    F = [v(P).bound() for P in curve.equations]
    w = Values(d['NJ'], [cut(d['NJ'], y) for y in x], curve.top)
    G = [[w(P) for P in row] for row in curve.derivatives]
    B = []
    for i in range(6):
        B.append([])
        for j in range(6):
            s = NOTHING
            for l in range(6):
                s = plus(s, times(d['NJ'], Series(d['Y'][i][l]), G[l][j]))
            s = minus(scaled(d['K'][j], s))
            B[i].append((plus(UNIT, s) if i == j else s).bound())
    d['F'], d['B'] = F, B


class Test:
    """the two inequalities as functions of the radius"""
    def __init__(self, curve, d):
        self.curve, self.K, self.B = curve, d['K'], d['B']
        self.Y = [[Series(p).bound() for p in row] for row in d['Y']]
        self.E = [Fr(sum(self.Y[i][l] * d['F'][l] for l in range(6)), ONE * ONE) for i in range(6)]
        self.A = [Series(p).bound() for p in d['C']] + [abs(d['s0']) + d['hs'], size(d['t0']) + d['rt']]
        self.degree = max(sum(k) for row in curve.derivatives for P in row for k, _ in P)

    def factors(self, r):
        """twice the row sums of Q for the radius r"""
        unit = ONE * 70 * r.denominator
        a = [x * 70 * r.denominator for x in self.A]
        b = [x + k * 99 * r.numerator for x, k in zip(a, self.K)] + a[6:]
        pa, pb = [[[x ** n for n in range(self.degree + 1)] for x in v] for v in (a, b)]
        pu = [unit ** n for n in range(self.degree + 1)]
        D = []
        for row in self.curve.derivatives:
            D.append([])
            for P in row:
                s = 0
                for k, c in P:
                    u = v = 1
                    for i, n in enumerate(k):
                        if n:
                            u *= pa[i][n]
                            v *= pb[i][n]
                    s += abs(c) * (v - u) * pu[self.degree - sum(k)]
                D[-1].append(s)
        whole = ONE * ONE * pu[self.degree]
        return [Fr(2 * sum(self.B[i][j] * ONE * pu[self.degree] + self.K[j] * sum(self.Y[i][l] * D[l][j] for l in range(6)) for j in range(6)), whole) for i in range(6)]

    def far(self, r):
        """the radius r is far from passing the test: an estimate in floating point, with a margin; near the bound the answer is no, and the exact numbers decide"""
        a = [x / ONE for x in self.A]
        b = [x + k / ONE * 99 / 70 * float(r) for x, k in zip(a, self.K)] + a[6:]
        pa, pb = [[[x ** n for n in range(self.degree + 1)] for x in v] for v in (a, b)]
        D = []
        for row in self.curve.derivatives:
            D.append([])
            for P in row:
                s = 0.0
                for k, c in P:
                    u = v = 1.0
                    for i, n in enumerate(k):
                        if n:
                            u *= pa[i][n]
                            v *= pb[i][n]
                    s += abs(c) * (v - u)
                D[-1].append(s)
        q = [2 * sum(self.B[i][j] / ONE + self.K[j] / ONE * sum(self.Y[i][l] / ONE * D[l][j] for l in range(6)) for j in range(6)) for i in range(6)]
        if max(q) > 0.6 + 1e-6:
            return True
        return max(q) < 0.6 - 1e-6 and 2 * max(float(e) / (1 - x) for e, x in zip(self.E, q)) > float(r) * (1 + 1e-6)

    def radii(self, r, q):
        """the bound of the factors and the smaller radius, None if the test fails"""
        if max(q) >= 1:
            return None
        need = max(e / (1 - x) for e, x in zip(self.E, q))
        top = Fr(math.ceil(max(q) * 2 ** 20), 2 ** 20)
        rs = Fr(math.ceil(need * Fr(11, 10) * 2 ** 64), 2 ** 64)
        good = 0 < rs < r and ROOT2 * rs < r and top < 1 and all(e + x * r <= r and e + x * rs <= rs for e, x in zip(self.E, q))
        return (top, rs) if good else None


def finish(curve, d):
    """bounds, factor and smaller radius for the numbers as they stand"""
    bounds(curve, d)
    t = Test(curve, d)
    f = t.radii(d['r'], t.factors(d['r']))
    if f is None:
        raise ArithmeticError('the test of a cell fails')
    d['q'], d['rs'] = f
    return d


def cell(curve, s0, hs, t0, rt, start, floor=0.0):
    """the cell with middle (s0, t0) (whole numbers in units of 2^-60), its solution followed from start; floor: no scale K is taken smaller"""
    s, t, h = s0 / ONE, complex(t0[0] / ONE, t0[1] / ONE), rt / ONE
    u, _, _ = curve.at(s, t, start)
    cy, cj = curve.coefficients(u, s, t, 2 * (hs / ONE), 2 * h)
    curve.lib.length_of.restype = ctypes.c_double
    curve.lib.length_of.argtypes = [Complex]
    K = [max(1, int(round(max(curve.lib.length_of(z), floor) * ONE))) for z in u]
    for NC, NP, NV, NJ in DEGREES:
        d = dict(s0=s0, hs=hs, t0=t0, rt=rt, K=K, NV=NV, NJ=NJ, C=[rounded(cy, i, 6, NC) for i in range(6)],
                 Y=[[rounded(cj, 6 * i + j, 36, NP, 1.0 / (K[i] / ONE)) for j in range(6)] for i in range(6)])
        bounds(curve, d)
        test = Test(curve, d)
        for n in range(8, 70):                           # 1/16, 3/64, 1/32, 3/128 ..: the first radius that leaves a factor two
            r = Fr(1, 2 ** (n // 2)) * (Fr(3, 4) if n % 2 else 1)
            if test.far(r):
                continue
            q = test.factors(r)
            if max(q) <= Fr(3, 5) and 2 * max(e / (1 - x) for e, x in zip(test.E, q)) <= r:
                break
        else:
            continue
        f = test.radii(r, q)
        if f is not None:
            d['r'], (d['q'], d['rs']) = r, f
            return d
    raise ArithmeticError('no radius for a cell')


def packed(d):
    """all numbers of a cell in one: each field as its length (7 bits) and its value with the sign in the last bit, the first field lowest"""
    v = [1, d['NV'], d['NJ'], d['s0'], d['hs'], *d['t0'], d['rt'], *d['K']]
    v += [n for x in (d['r'], d['rs'], d['q']) for n in (x.numerator, x.denominator)] + d['top'] + d['F'] + [b for row in d['B'] for b in row]
    for p in d['C'] + [p for row in d['Y'] for p in row]:
        v.append(len(p))
        for row in p:
            v.append(len(row))
            v += [n for c in row for n in c]
    bits = []
    for n in v:
        z = 2 * n if n >= 0 else -2 * n - 1
        L = z.bit_length()
        assert L < 128
        bits.append((format(z, 'b') if L else '') + format(L, '07b'))
    return int(''.join(reversed(bits)), 2)
