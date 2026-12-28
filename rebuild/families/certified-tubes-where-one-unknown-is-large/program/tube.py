# NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
# (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
# Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""The certificate of one tube: a branch of zeros of the seven equations of a chart, over a rectangle of the complex unknown h and an
interval of the real parameter x2.

The equations belong to kites of four bodies: two real parameters x2, x3 and seven complex unknowns, the first of which is called W2.
In this chart W2 = 1/h^2 (rotated: W2 = -1/h^2), so h is small where W2 is large.  Here x2 and h are taken as given, and the unknowns are
x3, u, a, b, c, d, e.  A tube consists of
  y0    six polynomials in h and x2, the centre of the tube for u, .., e, written as expressions (their coefficients are given),
  rad   six radii around them,
and, over every small box of a grid (interior boxes, and boxes along the four sides of the rectangle), of
  cT    polynomials of second order in the box variables, close to the zero there,
  Y     an approximate inverse of the matrix of derivatives,
  rho, rhoS   two sets of radii, for which a contraction test in whole numbers holds.
All numbers are whole numbers over 2^80.  The zeros, their polynomials and the inverse are found in double precision; the radii come
from exact whole-number arithmetic, the same that Lean repeats, so nothing here has to be trusted.

fixed_order.py keeps the order in which the library of the first run added up, so every processor gives the same last digits.
"""
import json
import math
import os
from fractions import Fraction

from fixed_order import LeastSquares, fma, inverse, solve

ONE = 1 << 80
CZ = (0, 0)
ZERO = ([CZ] * 6, 0)


# ---- models of second order: six complex whole numbers (1, u, v, uu, uv, vv) and a bound for the rest
def cadd(a, b): return (a[0] + b[0], a[1] + b[1])
def csub(a, b): return (a[0] - b[0], a[1] - b[1])
def n1(a): return abs(a[0]) + abs(a[1])
def up(a, b): return -((-a) // b)
def rad1(p): return n1(p[0][1]) + n1(p[0][2])
def rad2(p): return n1(p[0][3]) + n1(p[0][4]) + n1(p[0][5])
def size(p): return n1(p[0][0]) + rad1(p) + rad2(p) + p[1]
def madd(p, q): return ([cadd(x, y) for x, y in zip(p[0], q[0])], p[1] + q[1])
def msub(p, q): return ([csub(x, y) for x, y in zip(p[0], q[0])], p[1] + q[1])
def shift(p, c): return ([cadd(p[0][0], c)] + p[0][1:], p[1])


def products(pairs):
    """the sum of complex products, divided by 2^80 and rounded down"""
    return (sum(x[0] * y[0] - x[1] * y[1] for x, y in pairs) >> 80, sum(x[0] * y[1] + x[1] * y[0] for x, y in pairs) >> 80)


def mmul(p, q):
    a, e = p
    b, f = q
    c = [products([(a[0], b[0])]), products([(a[0], b[1]), (a[1], b[0])]), products([(a[0], b[2]), (a[2], b[0])]),
         products([(a[0], b[3]), (a[3], b[0]), (a[1], b[1])]),
         products([(a[0], b[4]), (a[4], b[0]), (a[1], b[2]), (a[2], b[1])]),
         products([(a[0], b[5]), (a[5], b[0]), (a[2], b[2])])]
    r1p, r2p, r1q, r2q = rad1(p), rad2(p), rad1(q), rad2(q)
    err = r1p * r2q + r2p * (r1q + r2q) + (n1(a[0]) + r1p + r2p) * f + (n1(b[0]) + r1q + r2q) * e + e * f
    return (c, up(err, ONE) + 12)


def cmul(k, q):
    """a constant times a model"""
    b, f = q
    return ([products([(k, x)]) for x in b], up(n1(k) * f, ONE) + 12)


# ---- the equations as expressions; ('var', 0) is x3, ('var', 1) .. ('var', 6) are u, a, b, c, d, e
def const(c): return ('cst', c)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)
def sq(a): return ('sq', a)
def cb(a): return ('cb', a)
def half(a): return ('half', a)
def mulI(a): return ('mulI', a)
def neg(a): return ('neg', a)


def equations(rotated):
    """the seven equations; rotated: h, a, b, e are replaced by i h, -i a, -i b, -i e"""
    cI, cNI, c4, c1 = const((0, ONE)), const((0, -ONE)), const((4 * ONE, 0)), const((ONE, 0))
    x2, h = ('px',), ('pt',)
    x3, u, a, b, c, d, e = (('var', i) for i in range(7))
    if rotated:
        h, a, b, e = mulI(h), neg(mulI(a)), neg(mulI(b)), neg(mulI(e))
    h2, h3 = sq(h), cb(h)
    g0 = add(mul(mul(sq(a), sub(cI, x2)), sub(mul(cI, h2), c1)), c4)
    g1 = add(mul(mul(sq(b), sub(cNI, x2)), sub(mul(cNI, h2), c1)), c4)
    g2 = add(mul(mul(sq(c), sub(cI, x3)), sub(cI, u)), c4)
    g3 = add(mul(mul(sq(d), sub(cNI, x3)), sub(cNI, u)), c4)
    g4 = add(mul(mul(sq(e), sub(x2, x3)), sub(c1, mul(u, h2))), c4)
    im = mulI(sub(x3, mul(h2, mul(x2, u))))
    base = add(c1, mul(h2, sub(sub(x3, x2), u)))
    f1, f0 = half(add(base, im)), half(sub(base, im))
    a3, b3, c3, d3, e3 = cb(a), cb(b), cb(c), cb(d), cb(e)
    g5 = sub(mul(f1, sub(mul(h3, a3), c3)), mul(f0, sub(mul(h3, b3), d3)))
    g6 = sub(mul(im, sub(mul(a3, d3), e3)),
             mul(sub(mul(f1, a3), mul(f0, b3)), add(sub(d3, c1), mul(h3, sub(a3, e3)))))
    return [g0, g1, g2, g3, g4, g5, g6]


NIL, UNIT = const(CZ), const((ONE, 0))


def derivative(j, e):
    """the derivative of an expression by the unknown j, with zeros left out"""
    nil = lambda x: x[0] == 'cst' and x[1] == CZ
    op = e[0]
    if op == 'var':
        return UNIT if e[1] == j else NIL
    if op in ('px', 'pt', 'cst'):
        return NIL
    if op in ('add', 'sub'):
        x, y = derivative(j, e[1]), derivative(j, e[2])
        if op == 'add':
            return y if nil(x) else x if nil(y) else add(x, y)
        return x if nil(y) else neg(y) if nil(x) else sub(x, y)
    if op == 'mul':
        x, y = derivative(j, e[1]), derivative(j, e[2])
        x = NIL if nil(x) or nil(e[2]) else mul(x, e[2])
        y = NIL if nil(e[1]) or nil(y) else mul(e[1], y)
        return y if nil(x) else x if nil(y) else add(x, y)
    x = derivative(j, e[1])
    if nil(x):
        return NIL
    if op == 'sq':
        return mul(('sci', 2, e[1]), x)
    if op == 'cb':
        return mul(('sci', 3, sq(e[1])), x)
    return (op, x)


class Chart:
    """the equations, and the form of the linear algebra (wide: see fixed_order.py)"""

    def __init__(self, rotated, wide):
        self.wide = wide
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'nine_points.json')) as f:
            self.fit = LeastSquares(json.load(f)['a' if wide else 'c'], wide)
        self.rows = equations(rotated)
        self.slopes = [[derivative(j, g) for j in range(7)] for g in self.rows]
        self.point = program(self.rows + [g for row in self.slopes for g in row])


CHARTS = {}


def chart(rotated, wide):
    if (rotated, wide) not in CHARTS:
        CHARTS[rotated, wide] = Chart(rotated, wide)
    return CHARTS[rotated, wide]


def model(e, u, x, h, memo):
    """the value of an expression on models"""
    k = id(e)
    if k in memo:
        return memo[k]
    op = e[0]
    if op == 'var':
        r = u[e[1]]
    elif op == 'px':
        r = x
    elif op == 'pt':
        r = h
    elif op == 'cst':
        r = shift(ZERO, e[1])
    elif op == 'sci':
        p = model(e[2], u, x, h, memo)
        r = ([(e[1] * c[0], e[1] * c[1]) for c in p[0]], abs(e[1]) * p[1])
    else:
        p = model(e[1], u, x, h, memo)
        if op == 'add':
            r = madd(p, model(e[2], u, x, h, memo))
        elif op == 'sub':
            r = msub(p, model(e[2], u, x, h, memo))
        elif op == 'mul':
            r = mmul(p, model(e[2], u, x, h, memo))
        elif op == 'sq':
            r = mmul(p, p)
        elif op == 'cb':
            r = mmul(mmul(p, p), p)
        elif op == 'neg':
            r = ([(-c[0], -c[1]) for c in p[0]], p[1])
        elif op == 'half':
            r = ([(c[0] // 2, c[1] // 2) for c in p[0]], up(p[1], 2) + 6)
        else:
            r = ([(-c[1], c[0]) for c in p[0]], p[1])
    memo[k] = r
    return r


def cube(x):
    """a complex number by two products; a real one with one rounding"""
    return x * (x * x) if isinstance(x, complex) else float(Fraction(x) ** 3)


def program(rows):
    """a function (z, x, h) -> values of all expressions in double precision, as one Python function without branches"""
    lines, names, constants = [], {}, {'cube': cube}
    count = iter(range(10 ** 6))

    def visit(e):
        k = id(e)
        if k in names:
            return names[k]
        op = e[0]
        if op == 'var':
            r = 'z%d' % e[1]
        elif op == 'px':
            r = 'x'
        elif op == 'pt':
            r = 'h'
        else:
            r = 't%d' % next(count)
            if op == 'cst':
                r = 'c' + r
                constants[r] = complex(e[1][0] / ONE, e[1][1] / ONE)
            elif op == 'sci':
                lines.append('%s = %d * %s' % (r, e[1], visit(e[2])))
            elif op in ('add', 'sub', 'mul'):
                p, q = visit(e[1]), visit(e[2])
                lines.append('%s = %s %s %s' % (r, p, {'add': '+', 'sub': '-', 'mul': '*'}[op], q))
            else:
                lines.append('%s = %s' % (r, {'sq': '{0} * {0}', 'cb': 'cube({0})', 'neg': '-{0}', 'half': '{0} / 2', 'mulI': '1j * {0}'}[op].format(visit(e[1]))))
        names[k] = r
        return r
    out = [visit(e) for e in rows]
    code = 'def f(z, x, h):\n    z0, z1, z2, z3, z4, z5, z6 = z\n    ' + '\n    '.join(lines) + '\n    return [' + ', '.join(out) + ']\n'
    exec(code, constants)
    return constants['f']


# ---- zeros in double precision
def pair(z): return (z.real, z.imag)


def matrix(values):
    """the 7 x 7 derivatives behind the seven values"""
    p = [pair(v) for v in values[7:]]
    return [p[i:i + 7] for i in range(0, 49, 7)]


def length(p):
    """the absolute value of a complex number, as the first run took it"""
    a, b = abs(p[0]), abs(p[1])
    if a < b:
        a, b = b, a
    return a * math.sqrt(fma(b / a, b / a, 1.0)) if a else 0.0


def newton(C, x, h, z):
    """sixty steps, or fewer when a step is below 1e-15; when a state comes back the rest is known"""
    z = tuple(z)
    states, seen = [], {}
    for k in range(60):
        if z in seen:
            first = seen[z]
            return states[first + (60 - first) % (k - first)]
        seen[z] = k
        states.append(z)
        v = C.point(z, x, h)
        d = solve(matrix(v), [pair(w) for w in v[:7]], C.wide)
        z = tuple(a - complex(*b) for a, b in zip(z, d))
        if max(length(b) for b in d) < 1e-15:
            break
    return z


def follow(C, xa, ha, z, xb, hb, steps):
    """the zero at (xb, hb) from that at (xa, ha), in equal steps"""
    for k in range(1, steps + 1):
        t = k / steps
        z = newton(C, xa + t * (xb - xa), ha + t * (hb - ha), z)
    return z


def whole(p): return (int(round(p[0] * ONE)), int(round(p[1] * ONE)))


GRID = [(-1, -1), (0, -1), (1, -1), (-1, 0), (0, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]


def second_order(C, samples):
    """for each unknown the polynomial of second order through nine samples, by least squares"""
    return C.fit([[pair(samples[g][j]) for g in GRID] for j in range(7)])


def corrected(numbers, shifts):
    """whole numbers plus stored differences; a difference counts units of the last place of the outcome (see README.md)"""
    if shifts is None:
        return numbers
    out = []
    for v, d in zip(numbers, shifts, strict=True):
        if isinstance(d, list):
            v = d[0]
        elif d:
            unit = 1 << max(0, abs(v).bit_length() - 53)
            v = v + d * unit
        out.append(v)
    return out


def pairs(v): return list(zip(v[::2], v[1::2]))
def flat(c): return [x for p in c for x in p]


def certificate(box, grid, centre, start, rotated, edition, wide, shifts=None):
    """box: x2, x3, Re h, Im h from .. to, over 2^80; grid: interior boxes in Re h, Im h, x2, and side boxes in h, x2; centre: for each of
    the six y0 the coefficients of 1, H, H^2, .., X with H = h - middle, X = x2 - middle; start: x2, h, zero there, and whether h goes
    straight to the middle; shifts: stored differences, where the start is lost"""
    C = chart(rotated, wide)
    fx = lambda k: k / ONE
    xLo, xHi, yLo, yHi, aLo, aHi, bLo, bHi = box
    NA, NB, NX, NE, NXE = grid
    x2m = (fx(xLo) + fx(xHi)) / 2
    hm = complex((fx(aLo) + fx(aHi)) / 2, (fx(bLo) + fx(bHi)) / 2)
    xs, hs, z, straight = start
    z = newton(C, xs, hs, z)
    z = follow(C, xs, hs, z, x2m, hs, 8)
    if straight:
        zc = follow(C, x2m, hs, z, x2m, hm, 60)
    else:
        zc = follow(C, x2m, hs, z, x2m, complex(hm.real, 0.0), 60)
        zc = follow(C, x2m, complex(hm.real, 0.0), zc, x2m, hm, 8)
    # the zero at the points of a grid of h, for the middle of x2
    sA, sB = (aHi - aLo) // (2 * NA), (bHi - bLo) // (2 * NB)
    at, last = {}, None
    for j in range(2 * NB + 1):
        im = fx(bLo + j * sB)
        mid = fx(aLo + NA * sA)
        row = (follow(C, x2m, hm, zc, x2m, complex(hm.real, im), 6) if last is None else
               follow(C, x2m, complex(mid, fx(bLo + (j - 1) * sB)), last, x2m, complex(mid, im), 3))
        last = row
        at[(NA, j)] = row
        for way in (1, -1):
            z = row
            for i in range(NA + way, 2 * NA + 1 if way > 0 else -1, way):
                z = follow(C, x2m, complex(fx(aLo + (i - way) * sA), im), z, x2m, complex(fx(aLo + i * sA), im), 2)
                at[(i, j)] = z

    def zero_at(x, h):
        i = min(max(int(round((h.real - fx(aLo)) / fx(sA))), 0), 2 * NA)
        j = min(max(int(round((h.imag - fx(bLo)) / fx(sB))), 0), 2 * NB)
        return follow(C, x2m, complex(fx(aLo + i * sA), fx(bLo + j * sB)), at[(i, j)], x, h, 3)

    # the centre y0 as expressions
    dh, dx = sub(('pt',), const(whole(pair(hm)))), sub(('px',), const((int(round(x2m * ONE)), 0)))
    y0 = []
    for c in centre:
        c = [whole(p) for p in c]
        terms, power = [const(c[0])], dh
        for p in c[1:-1]:
            terms.append(mul(const(p), power))
            power = mul(power, dh)
        t = mul(const(c[-1]), dx)
        for x in reversed(terms):
            t = add(x, t)
        y0.append(t)
    # the small boxes
    S = []
    hx = lambda lo, hi, n: (hi - lo) // (2 * n)
    gA, gB, gX = hx(aLo, aHi, NA), hx(bLo, bHi, NB), hx(xLo, xHi, NX)
    for i in range(NA):
        for j in range(NB):
            for k in range(NX):
                hT = ([(aLo + (2 * i + 1) * gA, bLo + (2 * j + 1) * gB), (gA, 0), (0, gB), CZ, CZ, CZ], 0)
                xT = ([(xLo + (2 * k + 1) * gX, 0), CZ, CZ, CZ, CZ, CZ], gX)
                hc, xc = complex(hT[0][0][0], hT[0][0][1]) / ONE, xT[0][0][0] / ONE
                p = {(u, v): zero_at(xc, hc + fx(sA) * u + 1j * fx(sB) * v) for u, v in GRID}
                S.append(dict(side=False, xT=xT, hT=hT, xc=xc, hc=hc, points=p))
    eA, eB, eX = hx(aLo, aHi, NE), hx(bLo, bHi, NE), hx(xLo, xHi, NXE)
    for side in range(4):
        for m in range(NE):
            for k in range(NXE):
                if side < 2:
                    hT = ([(aLo + (2 * m + 1) * eA, (bLo, bHi)[side]), (eA, 0), CZ, CZ, CZ, CZ], 0)
                else:
                    hT = ([((aLo, aHi)[side - 2], bLo + (2 * m + 1) * eB), (0, eB), CZ, CZ, CZ, CZ], 0)
                xT = ([(xLo + (2 * k + 1) * eX, 0), CZ, (eX, 0), CZ, CZ, CZ], 0)
                hc, xc = complex(hT[0][0][0], hT[0][0][1]) / ONE, xT[0][0][0] / ONE
                way = complex(hT[0][1][0], hT[0][1][1]) / ONE
                p = {(u, v): zero_at(xc + eX / ONE * v, hc + way * u) for u, v in GRID}
                S.append(dict(side=True, xT=xT, hT=hT, xc=xc, hc=hc, points=p))
    for n, s in enumerate(S):
        d = shifts and shifts[n]
        c = pairs(corrected(flat(whole(p) for q in second_order(C, s['points']) for p in q), d and d[0]))
        s['cT'] = [(c[6 * j:6 * j + 6], 0) for j in range(7)]
        Y = inverse(matrix(C.point(s['points'][(0, 0)], s['xc'], s['hc'])), wide)
        s['Y'] = pairs(corrected(flat(whole(p) for row in Y for p in row), d and d[1]))
        # exact: how far the centre is from a zero, and from y0
        memo = {}
        R = [model(r, s['cT'], s['xT'], s['hT'], memo) for r in C.rows]
        s['yf'] = []
        for i in range(7):
            t = cmul(s['Y'][7 * i + 6], R[6])
            for m in range(5, -1, -1):
                t = madd(cmul(s['Y'][7 * i + m], R[m]), t)
            s['yf'].append(size(t))
        s['d'] = [size(msub(model(y0[j], [ZERO] * 7, s['xT'], s['hT'], {}), s['cT'][j + 1])) for j in range(6)]
        s['rhoS'] = [max(4 * v, 1) for v in s['yf']]

    def contraction(s):
        memo = {}
        u = [(s['cT'][j][0], s['rho'][j]) for j in range(7)]
        J = [[model(g, u, s['xT'], s['hT'], memo) for g in row] for row in C.slopes]
        out = []
        for i in range(7):
            line = []
            for j in range(7):
                t = cmul(s['Y'][7 * i + 6], J[6][j])
                for m in range(5, -1, -1):
                    t = madd(cmul(s['Y'][7 * i + m], J[m][j]), t)
                if i == j:
                    t = ([csub((ONE, 0), t[0][0])] + [(-c[0], -c[1]) for c in t[0][1:]], t[1])
                line.append(size(t))
            out.append(line)
        return out

    rad = None
    for _ in range(4):
        rad = [int(1.25 * max(s['d'][j] + s['rhoS'][j + 1] for s in S)) + 1 for j in range(6)]
        for s in S:
            r0 = int(max(size(shift(s['cT'][0], (-yLo, 0))), size(shift(s['cT'][0], (-yHi, 0)))) * 1.02) + 1
            if edition > 2:
                r0 = max(r0, int(4 * s['yf'][0]) + 4)
            s['rho'] = [r0] + [s['d'][j] + rad[j] for j in range(6)]
            M = contraction(s)
            r = [float(v) for v in s['yf']]
            for _ in range(60):
                r = [s['yf'][i] + sum(M[i][j] * r[j] for j in range(7)) / ONE for i in range(7)]
            s['rhoS'] = [min(int(1.3 * r[i]) + 2, s['rho'][i]) for i in range(7)]
    return dict(y0=y0, rad=rad, boxes=S)


# ---- the text
def number(v): return '%d' % v if v >= 0 else '(%d)' % v


def expression(t):
    op = t[0]
    if op in ('px', 'pt'):
        return 'CE.' + op
    if op == 'cst':
        return '(CE.cst { re := %d, im := %d })' % t[1]
    return '(CE.%s %s %s)' % (op, expression(t[1]), expression(t[2]))


def text(name, head, box, grid, rotated, c):
    """the Lean text of the file with the numbers of one tube"""
    L = ['import E3CF.FlatV1', 'import CTK.E1V1', '', head, '', 'set_option Elab.async false', 'set_option maxRecDepth 100000', '',
         'namespace ' + name, '', 'open HpureTM3ProtoV3 CTK.ExprV1 CTK.CheckV1 E3CF.CheckV1', '',
         'noncomputable def F : E3CF.TubeV1.FoldRect where']
    L += ['  %s := %d' % (k, v) for k, v in zip(('xLo', 'xHi', 'yLo', 'yHi', 'aLo', 'aHi', 'bLo', 'bHi'), box)]
    L += ['  y0 := [%s]' % ',\n    '.join(expression(t) for t in c['y0']), '  rad := [%s]' % ', '.join('(%d)' % v for v in c['rad']), '']
    S = c['boxes']
    for n, s in enumerate(S):
        L.append('noncomputable def y%d : List Lin2 := E3CF.FlatV1.mkY [%s]' % (
            n, ', '.join(number(v) for p in s['Y'] for v in (p[0], p[1], 0, 0, 0, 0))))
    L += ['noncomputable def Ys : List (List Lin2) := [%s]' % ', '.join('y%d' % n for n in range(len(S))), '']
    k = 0
    for word, part in (('i', [s for s in S if not s['side']]), ('e', [s for s in S if s['side']])):
        for n, s in enumerate(part):
            v = []
            for a, e in s['cT']:
                v += flat(a) + [e]
            L.append('noncomputable def s%s%d : SubCert := E3CF.FlatV1.mkSub [%s]' % (
                word, n, ', '.join(number(x) for x in v + [k] + s['rho'] + s['rhoS'])))
            k += 1
        L += ['noncomputable def %s : List SubCert := [%s]' % ({'i': 'inter', 'e': 'edges'}[word],
                                                                ', '.join('s%s%d' % (word, n) for n in range(len(part)))), '']
    L += ['noncomputable def T : TubeCert where', '  R := CTK.E1V1.R1' + 'N' * rotated, '  F := F']
    L += ['  %s := %d' % (n, v) for n, v in zip(('NA', 'NB', 'NX', 'NE', 'NXE'), grid)]
    L += ['  Ys := Ys', '  inter := inter', '  edges := edges', '', 'theorem chkG : geomOk T = true := by decide +kernel', '',
          'end ' + name, '']
    return '\n'.join(L) + '\n'
