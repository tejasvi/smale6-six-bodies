"""The energy test of the older files (forms 1 and 2), in exact fractions, step by step as Lean's kernel repeats it.

A box of the parameters (e, s, r) is enclosed as a box of (e, s, V), V = r / (e^2 s).  Every unknown is a disc: the value of its centre polynomial at the middle of the box, and a
radius that takes in the polynomial over the whole box and the radii of the tube.  A straight-line program (data/energy.json) gives three discs D0, D1, D2 out of them.  The numbers
l1, ll, fa, fb, kk, bf, fr show that D0 / D1 is close to fa + i fb and that the energy bound of the strip holds; where they do not suffice the box is cut into halves along the axis
where the worse half is best.  All roundings go outward."""
import json
import math
import os
from fractions import Fraction as F

E = json.load(open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'energy.json')))
S = 64
MOST = 64                                   # parts of a box at most
C3 = F(1732051, 2000000)
NUMS = ('l1', 'll', 'fa', 'fb', 'kk', 'bf', 'fr')


# ---------------------------------------------------------------- discs ((re, im), radius)
def down60(x): return F(math.floor(x * 2 ** 60), 2 ** 60)
def up64(x): return F(math.ceil(x * 2 ** 64), 2 ** 64)
def one(z): return abs(z[0]) + abs(z[1])


def cut(d):
    (x, y), r = d
    a, b = down60(x), down60(y)
    return (a, b), r + (abs(x - a) + abs(y - b))


def tidy(d):
    e = cut(d)
    return e[0], up64(e[1])


def plus(d, e): return (d[0][0] + e[0][0], d[0][1] + e[0][1]), d[1] + e[1]
def times_number(s, d): return (s * d[0][0], s * d[0][1]), abs(s) * d[1]


def times(d, e):
    (a, b), r = d
    (c, f), s = e
    return cut(((a * c - b * f, a * f + b * c), one(d[0]) * s + r * one(e[0]) + r * s))


def point(a, b): return (F(a), F(b)), F(0)


def program(env):
    g = list(env)
    for t in E['body']:
        o = t[0]
        if o == 'cst': v = point(t[1], t[2])
        elif o == 'add': v = tidy(plus(g[t[1]], g[t[2]]))
        elif o == 'sub': v = tidy(plus(g[t[1]], times_number(F(-1), g[t[2]])))
        elif o == 'mul': v = tidy(times(g[t[1]], g[t[2]]))
        elif o == 'neg': v = times_number(F(-1), g[t[1]])
        elif o == 'kmul': v = tidy(times(point(t[2], t[3]), g[t[1]]))
        elif o == 'pow':
            v = point(1, 0)
            for _ in range(t[2]): v = tidy(times(v, g[t[1]]))
        elif o == 'cstD': v = point(F(t[1], 2 ** t[3]), F(t[2], 2 ** t[3]))
        g.append(v)
    out = []
    for i in E['out']:
        (a, b), r = cut(g[i])
        out.append((F(math.floor(a * 2 ** 60), 2 ** 60), F(math.floor(b * 2 ** 60), 2 ** 60), F(max(0, math.ceil(r * 2 ** 64)), 2 ** 64)))
    return out


# ---------------------------------------------------------------- roundings to 24 bits, square roots
def short(x, up):
    if x == 0: return F(0)
    s = F(2) ** (24 - math.frexp(float(x))[1])
    n = x * s
    return F(math.ceil(n) if up else math.floor(n)) / s


def root(q, up):
    if q <= 0: return F(0)
    s = 2 ** (48 - math.frexp(float(q))[1] // 2)
    return F(math.isqrt(q.numerator * s * s // q.denominator) + (1 if up else 0), s)


def below(d, m): return 0 <= m + d[2] and (m + d[2]) ** 2 <= d[0] * d[0] + d[1] * d[1]


def least(d):
    """a lower bound for the absolute values on the disc"""
    m = short(root(d[0] * d[0] + d[1] * d[1], False) - d[2], False)
    while m > 0 and not below(d, m): m -= F(1, 2 ** 40)
    return m


class Kill:
    """c, h: middle and half width of the box, rad: radii of the tube, cen: centre polynomials (real, imaginary part), all in units of 2^-64; ts: the monomials"""

    def __init__(k, c, h, rad, cen, ts):
        k.c, k.h, k.rad, k.cen, k.ts = c, h, rad, cen, ts
        k.parts = 1
        k.tree = k.build([F(x, 2 ** S) for x in c], [F(x, 2 ** S) for x in h], 0)

    def value(k, cs, a): return sum((F(v) * a[0] ** t[0] * a[1] ** t[1] * a[2] ** t[2] for t, v in zip(k.ts, cs)), F(0))

    def spread(k, cs, a, d):
        p, q = [[abs(a[b]) + d[b] for b in range(3)], [abs(a[b]) for b in range(3)]]
        return sum((abs(F(v)) * (p[0] ** t[0] * p[1] ** t[1] * p[2] ** t[2] - q[0] ** t[0] * q[1] ** t[1] * q[2] ** t[2]) for t, v in zip(k.ts, cs)), F(0))

    def place(k, c, h):
        """a part of the box in the coordinates -1 .. 1 of the whole box"""
        return [(c[b] * 2 ** S - k.c[b]) / F(k.h[b]) for b in range(3)], [h[b] * 2 ** S / F(k.h[b]) for b in range(3)]

    @staticmethod
    def with_v(c, h):
        hi = up64((c[2] + h[2]) / ((c[0] - h[0]) ** 2 * (c[1] - h[1])))
        lo = -up64(-((c[2] - h[2]) / ((c[0] + h[0]) ** 2 * (c[1] + h[1]))))
        return [c[0], c[1], (hi + lo) / 2], [h[0], h[1], (hi - lo) / 2]

    def discs(k, c, h):
        a, d = k.place(c, h)
        out = []
        for l in range(13):
            m, r = [], F(0)
            for p in (0, 1):
                v = k.value(k.cen[l][p], a) / 2 ** S
                m.append(down60(v))
                r += abs(v - m[p]) + k.spread(k.cen[l][p], a, d) / 2 ** S + F(k.rad[13 * p + l], 2 ** S)
            out.append(tidy(((m[0], m[1]), r)))
        v, w = k.with_v(c, h)
        return out + [((v[j], F(0)), w[j]) for j in range(3)]

    def test(k, c, h):
        """the seven numbers for one part, or None; and a measure of how close it is"""
        D = program(k.discs(c, h))
        c, h = k.with_v(c, h)
        l1, ll = least(D[1]), least(D[2])
        if l1 <= 0 or ll <= 0: return None, 9.0
        (a0, b0, r0), (a1, b1, r1) = D[0], D[1]
        den = a1 * a1 + b1 * b1
        fa, fb = short((a0 * a1 + b0 * b1) / den, False), short((b0 * a1 - a0 * b1) / den, False)
        er, ei = a0 - (fa * a1 - fb * b1), b0 - (fa * b1 + fb * a1)
        kk, bf = short(root(er * er + ei * ei, True), True), short(root(fa * fa + fb * fb, True), True)
        fr = short((r0 + kk + bf * r1) / l1, True)
        u, s, a = (c[0] + h[0]) ** 3, c[1] + h[1], (c[0] + h[0]) ** 16 * (c[1] + h[1]) ** 2 * (c[2] + h[2]) ** 2
        sp = 1 - u ** 4 - u ** 6 * s ** 2 - a
        X = fa + fr, -fa / 2 + C3 * abs(fb) + fr
        near = 9.0 if sp <= 0 else max(float(s) ** (4 / 3) * float(x) / float(sp) for x in X)
        ok = (below(D[1], l1) and below(D[2], ll) and 0 <= kk and 0 <= bf and er * er + ei * ei <= kk * kk and fa * fa + fb * fb <= bf * bf
              and r0 + kk + bf * r1 <= fr * l1 and 0 <= sp and all(x <= 0 or s ** 4 * x ** 3 <= sp ** 3 for x in X))
        return (dict(l1=l1, ll=ll, fa=fa, fb=fb, kk=kk, bf=bf, fr=fr) if ok else None), near

    def build(k, c, h, depth):
        n, _ = k.test(c, h)
        if n: return ('leaf', n) + k.place(c, h)
        if k.parts + 1 > MOST or depth > 12: raise ValueError('the energy test does not close the box')
        half = lambda j, g: ([c[b] + g * h[b] / 2 if b == j else c[b] for b in range(3)], [h[b] / 2 if b == j else h[b] for b in range(3)])
        j = min((max(k.test(*half(j, -1))[1], k.test(*half(j, 1))[1]), -float(h[j]), j) for j in range(3) if h[j] > 0)[2]
        k.parts += 1
        a = k.build(*half(j, -1), depth + 1)
        return 'split', j, a, k.build(*half(j, 1), depth + 1)


def numbers(n): return ', '.join('(%d / %d : ℚ)' % (n[k].numerator, n[k].denominator) for k in NUMS)


def tree_short(t, ind):
    """form 1: the numbers alone"""
    if t[0] == 'leaf': return '.leaf ⟨' + numbers(t[1]) + '⟩'
    return '.split %d\n%s(%s)\n%s(%s)' % (t[1], ' ' * ind, tree_short(t[2], ind + 2), ' ' * ind, tree_short(t[3], ind + 2))


def tree_text(t, ind):
    """a leaf carries its place (n +- w) / M in the whole box"""
    if t[0] == 'leaf':
        M = [math.lcm(t[2][b].denominator, t[3][b].denominator) for b in range(3)]
        tr = lambda v: '(' + ', '.join(str(x) if x >= 0 else '(%d)' % x for x in v) + ')'
        return '.leaf ⟨' + numbers(t[1]) + '⟩ %s %s %s' % (tr([int(t[2][b] * M[b]) for b in range(3)]), tr([int(t[3][b] * M[b]) for b in range(3)]), tr(M))
    return '.split %d\n%s(%s)\n%s(%s)' % (t[1], ' ' * ind, tree_text(t[2], ind + 2), ' ' * ind, tree_text(t[3], ind + 2))
