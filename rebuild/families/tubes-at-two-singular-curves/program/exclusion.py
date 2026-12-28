"""For the tube of one solution: an inequality that keeps it away from the sought configurations.  For two tubes: a coordinate that
separates them.  Everything here is decided in the exact arithmetic of engine.py."""
import math
from fractions import Fraction

import numpy as np

import engine as E
from nodes import replay

HALF = 1 << 183


class Value:
    """a model read out: constant term, size of the other terms, bound of the rest"""

    def __init__(self, m):
        re, im = E.coefficients(m)
        self.re, self.im, self.e = re[0], im[0], E.number(m, E.WORDS - 1)
        self.im_rest = sum(abs(v) for v in im[1:])
        self.rest = sum(abs(v) for v in re[1:]) + self.im_rest
        self.clean = E.number(m, E.WORDS - 2) < HALF

    def upper(self):
        return abs(self.re) + abs(self.im) + self.rest + self.e

    def lower(self):
        return max(0, math.isqrt(self.re ** 2 + self.im ** 2) - self.rest - self.e) if self.clean else 0

    def at_least(self, low):
        return self.clean and (low + self.rest + self.e) ** 2 <= self.re ** 2 + self.im ** 2


def conjugate(m):
    re, im = E.coefficients(m)
    return np.concatenate([E.model(re, [-v for v in im])[:2 * E.NK], m[2 * E.NK:]])


def not_real(x, y):
    """the imaginary part of x conj(y) has no zero"""
    m, ok = E.product(x, conjugate(y))
    v = Value(m)
    return ok and v.clean and v.im_rest + v.e < abs(v.im)


def numbers(prog, outs, z, pins):
    b, o = replay(prog, outs, 5)
    return [complex(np.ravel(v)[0]) for v in b.evaluate(o, z, pins)]


def scale(v):
    return max(-60, min(60, -int(math.floor(math.log2(max(v, 1e-300))))))


def exclude(curve, chart, cl, pins, at, sigma, weighted):
    """an inequality for the class cl (number, type, scales, centre, tube); pins, at: the parameters as models and at the centre;
    sigma: the largest sigma of the box; weighted: types that may use the weighted test.  Sets cl.kill, cl.data, cl.kre, cl.eps"""
    vn, cexp = cl.type, cl.cexp
    z = [np.array([cl.z[j] / 2.0 ** cexp[j]]) for j in range(5)]
    v = numbers(*curve.quotient(chart, vn, cexp, 1, 0), z, at)
    ratio = v[0] / v[1] if v[1] != 0 else complex(9e9)
    cl.ratio = complex(round(ratio.real, 5), round(ratio.imag, 5))
    cl.eps = 1 if ratio.real >= 0 else -1
    cl.kre = scale(max(abs(v[1]), abs(v[0]) / 64))
    out, ok = E.Program(*curve.quotient(chart, vn, cexp, cl.eps, cl.kre, scale(abs(v[5])), scale(abs(v[6])))).values(cl.box, pins)
    if not ok:
        raise ArithmeticError('exclusion: numbers too large')
    w = [Value(m) for m in out]
    l0, l1 = w[0].lower(), w[1].lower()

    def holds(test):
        if test == 'T3re':
            return not_real(out[0], out[1])
        if test == 'T2':
            return not_real(out[5], out[6])
        x, y, p, q, low = {'T3m': (0, 1, 9, 1, l1), 'KD8x': (2, 1, 1, 1, l1), 'Khigh20': (1, 0, 1, 20, l0), 'Khigh10': (1, 0, 1, 10, l0)}[test]
        cl.data = low
        return low >= 1 and w[x].clean and w[y].at_least(low) and q * w[x].upper() < p * low

    low_first = ('Khigh20', 'Khigh10', 'T3m', 'T3re', 'T2', 'KD8x')
    cl.kill = next((t for t in (low_first if vn in curve.FIRST_QUOTIENT else ('T3m', 'KD8x', 'T3re', 'T2', 'Khigh20', 'Khigh10')) if curve.allowed(vn, t) and holds(t)), None)
    if cl.kill is None and vn in weighted and _weighted(curve, chart, cl, z, pins, at, sigma):
        cl.kill = 'H'
    if cl.kill is None or min(w[3].lower(), w[4].lower()) < 1:
        raise ArithmeticError('class %d is not excluded' % cl.number)


def _weighted(curve, chart, cl, z, pins, at, sigma):
    v = numbers(*curve.weighted(chart, cl.type, cl.cexp, [0] * 7), z, at)
    ks = [scale(abs(x)) for x in v]
    out, ok = E.Program(*curve.weighted(chart, cl.type, cl.cexp, ks)).values(cl.box, pins)
    w = [Value(m) for m in out]
    lo, hi, k = [x.lower() for x in w], [x.upper() for x in w], curve.WEIGHTED[cl.type]
    if not ok or not all(x.clean for x in w) or min(lo[:5]) < 1:
        return False
    f = [Fraction(1, E.ONE) / Fraction(2) ** e for e in ks]
    low, up = [a * q for a, q in zip(lo, f)], [a * q for a, q in zip(hi, f)]
    cl.data = (ks, lo, hi, k)
    return weighted_test(low, up, sigma, k)


def weighted_test(lo, up, sigma, k):
    m = lo[4] / (up[0] ** 2 * up[1] ** 2 * up[2])
    q = (up[5] * up[2] * up[0] ** 2 * up[1] ** 2 + up[6] * up[4]) ** 3 / (lo[0] ** 4 * lo[1] ** 6 * lo[2] ** 2 * lo[3])
    return (9 * m * sigma ** (3 * k) + sigma ** (4 * k)) * q < 13824 * m ** 6


def separate(curve, classes, pins_of):
    """for every pair of classes a coordinate j in which their tubes are apart, and one in which the first and minus the second are apart
    (the last three unknowns change their sign together); [j, -1] for the coordinate as it stands (same type), else [j, m]: times sigma^m"""
    own = []
    for c in classes:
        d = [E.coefficients(m) for m in c.tube.centre]
        own.append([(re[0], im[0], sum(abs(v) for v in re[1:]) + sum(abs(v) for v in im[1:]) + r) for (re, im), r in zip(d, c.tube.radii)])
    known = {}

    def disc(a, j, m, s2):
        if (a, j, m, s2) not in known:
            c = classes[a]
            out, ok = E.Program(*curve.coordinate(c.type, j, m, c.cexp, s2)).values(c.box, pins_of(c.type))
            v = Value(out[0])
            known[a, j, m, s2] = (v.re, v.im, v.rest + v.e) if ok and v.clean else None
        return known[a, j, m, s2]

    def exponent(t, j):
        return 0 if t in curve.SHIFT and j == curve.SHIFTED else curve.EXPONENTS[curve.MAIN_ESCAPE if t in curve.ESCAPE else t][j]

    def apart(x, y, sign):
        return (x[0] - sign * y[0]) ** 2 + (x[1] - sign * y[1]) ** 2 > (x[2] + y[2]) ** 2

    rows = {}
    for a, ca in enumerate(classes):
        for b in range(a + 1, len(classes)):
            cb, got = classes[b], [None, None]
            for j in range(5):
                if ca.type == cb.type:
                    ea, eb, m = ca.cexp[j], cb.cexp[j], -1
                    e = min(ea, eb)
                    x, y = [v << (ea - e) for v in own[a][j]], [v << (eb - e) for v in own[b][j]]
                else:
                    s2 = ca.type in curve.ESCAPE or cb.type in curve.ESCAPE
                    m = max(0, -min(exponent(ca.type, j), exponent(cb.type, j)))
                    x, y = disc(a, j, m, s2), disc(b, j, m, s2)
                    if x is None or y is None:
                        continue
                for other in (0, 1):
                    if other and m == -1 and j == 4 and ca.type in curve.ESCAPE:
                        continue
                    if got[other] is None and apart(x, y, -1 if other and j >= 2 else 1):
                        got[other] = (j, m)
                if got[0] and got[1]:
                    break
            if not got[0] or not got[1]:
                raise ArithmeticError('classes %d and %d are not separated' % (ca.number, cb.number))
            rows[ca.number, cb.number] = got
    return rows
