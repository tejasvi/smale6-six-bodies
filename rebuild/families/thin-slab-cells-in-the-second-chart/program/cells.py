"""cells.py: the numbers of a cell of the thin slab in the second chart: its box, the two stages of the formula over it, and the rectangles that the texts state (all in whole numbers over 2^64)."""
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from math import isqrt, floor, ceil
from taylor import ONE, LIMIT, BAD, ZERO, run, cut, interval, good, variable
OFFSET = 1 << 512; WIDTH = Fr(67, 5000); S3 = Fr(1950115842888490, 2 ** 50)          # S3: sqrt(3) to 50 binary places
STEP1 = (0, 1, 2, 3, 4, 14, 15, 5, 6, 7, 8, 9, 10, 11, 12, 13)                          # order of the coordinates in the first stage


def third_power(x):
    """x^(1/3) as a double: the power with the double nearest to 1/3 as exponent, correctly rounded"""
    with localcontext() as c: c.prec = 60; return float((Decimal(float(x)).ln() * Decimal(1 / 3)).exp())


def cube_roots(a, b):
    """bounds for the cube roots of all numbers from a to b, with 50 binary places"""
    lo, hi = Fr(floor(third_power(a) * 2 ** 50) - 2, 2 ** 50), Fr(ceil(third_power(b) * 2 ** 50) + 2, 2 ** 50); assert 0 < lo and lo ** 3 <= a and b <= hi ** 3; return lo, hi


def around(m, r): c = round(m * ONE); return c, ceil((r + abs(m - Fr(c, ONE))) * ONE) + 1      # centre and half width of [m - r, m + r]
def hull(e): (a, b, c, d) = e; x, y = (a + b) // 2, (c + d) // 2; return [(x, max(b - x, x - a) + 1), (y, max(d - y, y - c) + 1)]
def far(e): a, b, c, d = e; return max(0, a - ONE, ONE - b), max(0, c, -d)                      # distance of a rectangle from 1, in both directions


def fourth_root(n):
    r = isqrt(isqrt(n)); return r if r ** 4 == n else r + 1


class Piece:
    """one of the 4,400 pieces of the slab: signs in its name, range [a, b] of r13, and numbers of the first chart that hold on all of it"""
    def __init__(s, name, a, b, c0, c1, p0, rt, x3, d35, x2, y2):
        s.name, s.a, s.b, s.first, s.rt = name, a, b, (c0, c1), rt; s.sign = 1 if name[1] == 'P' else -1; s.second = name[3] == '1'; s.corner = tuple(Fr(1 if q == 'P' else -1, 64) for q in name[4:6]); s.x3, s.d35, s.x2, s.y2 = x3, d35, x2, y2
        w = Fr(-1, 2); s.tau = [p0] + [(w * p0[0] - q * p0[1], w * p0[1] + q * p0[0]) for q in (S3 / 2, -S3 / 2)]
        s.del1 = max(abs(x3[0] - ONE), abs(x3[1] - ONE)), max(abs(x3[2]), abs(x3[3])); s.fx, s.fy = far(x2), far(y2)
        P = (s.fx[0] ** 2 + s.fx[1] ** 2) * (s.fy[0] ** 2 + s.fy[1] ** 2); s.d12 = fourth_root(-(-ONE ** 16 // P ** 3)) + 1

    def box(s, k, cr, ci, h, n, j):
        """centres and half widths of the 16 coordinates, and the five constants, for the square cr + i ci with half side h, the disc number k of tau and part j of n of the range of r13"""
        d = (s.b - s.a) / n; s.lo, s.hi = lo, hi = cube_roots(s.a + d * j, s.a + d * (j + 1)); t, r = s.tau[k], s.rt; u, v = s.del1
        B = [around((lo + hi) / 2, (hi - lo) / 2), (0, ONE + 1), (0, ONE + 1), (0, ONE + 1), (0, 2 * ONE + 1), (0, -(-(u + v) ** 2 // ONE) + 1), *hull(s.x3), around(0, WIDTH), around(s.sign, WIDTH), *hull(s.d35),
             *hull((floor((t[0] - r) * ONE), ceil((t[0] + r) * ONE), floor((t[1] - r) * ONE), ceil((t[1] + r) * ONE))), (0, s.d12), (0, s.d12)]
        return B, [*s.first, ('cst', round(t[0] * ONE), round(t[1] * ONE), -64), ('cst', int(cr * ONE), int(ci * ONE), -64), ('cst', int(h * ONE), 0, -64)]


def rectangle(R, i):
    """register i as (i, real part from, to, imaginary part from, to), or None if it says nothing"""
    x, y = interval(R[i][0]), interval(R[i][1]); return (i, x[0], x[1], y[0], y[1]) if x[2] <= LIMIT and y[2] <= LIMIT else None


def first_stage(P, piece, *cell):
    """the first 432 steps over the box: the box, the constants, the registers, the rectangles of all numbers that are divided by"""
    B, pre = piece.box(*cell); R = run(pre + P['ops1'], [variable(i, *B[k]) for i, k in enumerate(STEP1)]); return B, pre, R, [rectangle(R, i) for i in dict.fromkeys(P['den1'])]


def kept(P, R, n): return [(cut(R[i][0], n), cut(R[i][1], n)) for i in P['outs1']]             # what goes over into the second stage, with n noise symbols


def second_stage(q, L):
    """the second part of the formula for one choice of the signs: the 101 rectangles of the test, then the others"""
    R = run(q['ops2'], L); return [rectangle(R, i) for i in q['fidx']], [e for e in (rectangle(R, i) for i in q['extra']) if e]


def excluded(X, L): R = run(X['ops2X'], L); p = rectangle(R, X['iP']); return [p] + [rectangle(R, i) for i in X['den2X'] if i != X['iP']]
