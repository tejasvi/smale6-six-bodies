# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""records.py: the numbers of one record out of its box alone (for a tube: out of the box, the signs of its sheet and the middle of its square).

CIRCLE: a small box in (u, xi, w2, omega), u and xi real, w2 and omega complex, w2 from an arc of the circle of radius Rp; unknowns m, dv, n03, n13.
TUBE: a small box in (u, xi, omega); unknowns w2, m, dv, n03, n13; w2 starts at the middle of the square of the sheet.
A record holds the box, the zero of the equations at its middle, the derivative of the zero in the real parameters, the inverse of the
matrix of derivatives, the inverse of that, and radii in which an interval test succeeds. All numbers are whole numbers in units of 2^-80.
At its end stand numbers from the tables in data/: for a piece of a circle the eight rows K, for a tube its last test and the square, in which w2 lies.

The zero and the matrices are computed with ordinary double numbers, so the last digits have to be those of the first run. Two things
are written out for that: the square root of a complex number takes the length of a number as older C libraries (glibc up to 2.41) compute it (length_after_glibc.py),
and a sum of complex numbers is a plain sum (Python 3.14 adds a correction). Nothing depends on the processor or on a library.
The function root is written after the function cmath.sqrt of CPython (file Modules/cmathmodule.c), Copyright (c) Python Software Foundation, All Rights Reserved,
licence: Python Software Foundation License Version 2 (https://docs.python.org/3/license.html). Changed: written in Python, finite numbers of ordinary size only."""
import math
from fractions import Fraction as Fr
from length_after_glibc import length

SC = 2 ** 80
SCF = float(SC)
KQ = 13
IC = ('cst', 0, SC)


def root(z):
    """the steps of cmath.sqrt (CPython, Modules/cmathmodule.c, Copyright (c) Python Software Foundation, PSF License Version 2) with this length"""
    z = complex(z)
    if z.real == 0 and z.imag == 0:
        return complex(0, z.imag)
    ax, ay = abs(z.real) / 8.0, abs(z.imag)
    s = 2.0 * math.sqrt(ax + length(ax, ay / 8.0))
    d = ay / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))


def size(z):
    return length(z.real, z.imag)


def total(v):
    s = 0
    for x in v:
        s = s + x
    return s


def V(i):
    return ('var', i)


def C(re, im=0):
    re, im = (Fr(re) * SC, Fr(im) * SC)
    assert re.denominator == 1 and im.denominator == 1
    return ('cst', int(re), int(im))


def add(a, b):
    return ('add', a, b)


def sub(a, b):
    return ('sub', a, b)


def mul(a, b):
    return ('mul', a, b)


def cplx(i, j):
    return ('add', V(i), ('mul', IC, V(j)))


def product_terms(u, xi, w2, w3, m, dv, n03, n13):
    """the four equations that both systems have, and the parts that the fifth one needs"""
    u2 = mul(u, u)
    u3 = mul(u2, u)
    u2w3 = mul(u2, w3)
    i, one = C(0, 1), C(1)
    hdv = mul(mul(u3, C(Fr(1, 2))), dv)
    v02, v12 = add(m, hdv), sub(m, hdv)
    l02 = mul(sub(i, u3), sub(i, mul(u3, w2)))
    four = [add(mul(mul(v02, v02), l02), C(4)),
            sub(mul(mul(C(0, 2), mul(v12, v12)), add(w2, one)), mul(mul(mul(C(2), m), dv), l02)),
            add(mul(mul(mul(n03, n03), sub(mul(i, u2), xi)), sub(i, u2w3)), C(4)),
            add(mul(mul(mul(n13, n13), sub(mul(C(0, -1), u2), xi)), sub(C(0, -1), u2w3)), C(4))]
    return four, u2, u3, u2w3


def circle_equations():
    """variables 0 u, 1 xi, 2 and 3 w2, 4 and 5 omega, 6 m, 7 dv, 8 n03, 9 n13"""
    w2 = cplx(2, 3)
    return product_terms(V(0), V(1), w2, sub(mul(V(0), w2), cplx(4, 5)), V(6), V(7), V(8), V(9))[0]


def tube_equations(signs):
    """variables 0 u, 1 xi, 2 and 3 omega, 4 w2, 5 m, 6 dv, 7 n03, 8 n13; the signs of the sheet stand before (m, dv), n03, n13"""
    s = lambda k, x: x if signs[k] == 1 else ('neg', x)
    u, xi, w2, m, dv, n03, n13 = V(0), V(1), V(4), s(0, V(5)), s(0, V(6)), s(1, V(7)), s(2, V(8))
    four, u2, u3, u2w3 = product_terms(u, xi, w2, sub(mul(u, w2), cplx(2, 3)), m, dv, n03, n13)
    u5, u6, dv2, m2 = mul(u3, u2), mul(u3, u3), mul(dv, dv), mul(m, m)
    a = sub(sub(add(xi, mul(u5, w2)), mul(u2, u2w3)), u5)
    b = mul(C(0, 1), sub(mul(xi, w2), mul(u2, u2w3)))
    p = mul(dv, add(mul(C(3), m2), mul(mul(u6, C(Fr(1, 4))), dv2)))
    q = add(mul(C(2), mul(m2, m)), mul(mul(mul(u6, C(Fr(3, 2))), m), dv2))
    c3, d3 = mul(mul(n03, n03), n03), mul(mul(n13, n13), n13)
    return four + [add(mul(a, add(sub(p, c3), d3)), mul(b, sub(q, mul(u3, add(c3, d3)))))]


def shift(e, N):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return ('var', e[1] + N)
    if t in ('neg', 'conj'):
        return (t, shift(e[1], N))
    return (t, shift(e[1], N), shift(e[2], N))


def occ(j, e):
    t = e[0]
    if t == 'cst':
        return False
    if t == 'var':
        return e[1] == j
    if t in ('neg', 'conj'):
        return occ(j, e[1])
    return occ(j, e[1]) or occ(j, e[2])


def slope3(e, j, N):
    t = e[0]
    if t == 'cst':
        return ('cst', 0, 0)
    if t == 'var':
        return ('cst', SC, 0) if e[1] == j else ('cst', 0, 0)
    if t in ('add', 'sub'):
        if occ(j, e[1]) or occ(j, e[2]):
            return (t, slope3(e[1], j, N), slope3(e[2], j, N))
        return ('cst', 0, 0)
    if t == 'mul':
        a, b = (e[1], e[2])
        oa, ob = (occ(j, a), occ(j, b))
        if oa:
            if ob:
                return ('add', ('mul', slope3(a, j, N), b), ('mul', shift(a, N), slope3(b, j, N)))
            return ('mul', slope3(a, j, N), b)
        if ob:
            return ('mul', shift(a, N), slope3(b, j, N))
        return ('cst', 0, 0)
    if t == 'neg':
        return ('neg', slope3(e[1], j, N)) if occ(j, e[1]) else ('cst', 0, 0)
    if t == 'conj':
        return ('cst', 0, 0)
    raise ValueError(t)


def slopes_of(F, k, n):
    N = k + n
    return [[slope3(F[i], k + j, N) for j in range(n)] for i in range(n)]


# ---- the interval test. A quantity is a form: middle, six slopes in the parameters of the box (two of them 0 for a tube), error; two forms make a complex number.
class System:
    """n equations in k real parameters and n complex unknowns. All terms of the equations and of their n x n slopes stand in one list of steps, every different term once."""

    def __init__(self, rows, k, n):
        self.rows, self.k, self.n, self.steps, self.known = rows, k, n, [], {}
        self.at_middle = [self.number(e, False) for e in rows]
        self.slope_at = [[self.number(e, True) for e in row] for row in slopes_of(rows, k, n)]
        moves = []
        for s in self.steps:
            moves.append(s[0] == 'box' or s[0] in ('add', 'sub', 'mul') and (moves[s[1]] or moves[s[2]]) or s[0] == 'neg' and moves[s[1]])
        self.fixed = [i for i, m in enumerate(moves) if not m]
        self.moving = [i for i, m in enumerate(moves) if m]

    def step(self, *s):
        if s not in self.known:
            self.known[s] = len(self.steps)
            self.steps.append(s)
        return self.known[s]

    def number(self, e, box):
        """the place of the term e in the list; box: the unknowns run over their boxes, otherwise they stand at their middle"""
        if e[0] == 'cst':
            return self.step('cst', e[1], e[2])
        if e[0] == 'var':
            v = e[1] % (self.k + self.n)
            return self.step('par', v) if v < self.k else self.step('box' if box else 'mid', v - self.k)
        return self.step(e[0], *[self.number(x, box) for x in e[1:]])

    def forms(self, D, val, only):
        """fills val with the forms of the steps in the list only"""
        extra = 1 + sum([-(-x >> 80) + 1 for x in D['h']])
        pad = (0,) * (6 - self.k)
        h0, h1, h2, h3, h4, h5 = *D['h'], *pad
        zero = (0,) * 8

        def rad(a):
            return -(-(abs(a[1]) * h0 + abs(a[2]) * h1 + abs(a[3]) * h2 + abs(a[4]) * h3 + abs(a[5]) * h4 + abs(a[6]) * h5) >> 80) + a[7]

        def mul_(a, b, ra, rb):
            x, y = a[0], b[0]
            return ((x * y) >> 80, (x * b[1] + y * a[1]) >> 80, (x * b[2] + y * a[2]) >> 80, (x * b[3] + y * a[3]) >> 80, (x * b[4] + y * a[4]) >> 80,
                    (x * b[5] + y * a[5]) >> 80, (x * b[6] + y * a[6]) >> 80, -(-(abs(x) * b[7] + abs(y) * a[7] + ra * rb) >> 80) + extra)

        for k in only:
            s = self.steps[k]
            o = s[0]
            if o == 'mul':
                (a, b), (c, d) = val[s[1]], val[s[2]]
                ra, rb, rc, rd = rad(a), rad(b), rad(c), rad(d)
                p, q, r, w = mul_(a, c, ra, rc), mul_(b, d, rb, rd), mul_(a, d, ra, rd), mul_(b, c, rb, rc)
                val[k] = ((p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3], p[4] - q[4], p[5] - q[5], p[6] - q[6], p[7] + q[7]),
                          (r[0] + w[0], r[1] + w[1], r[2] + w[2], r[3] + w[3], r[4] + w[4], r[5] + w[5], r[6] + w[6], r[7] + w[7]))
            elif o == 'add':
                (a, b), (c, d) = val[s[1]], val[s[2]]
                val[k] = tuple([x + y for x, y in zip(a, c)]), tuple([x + y for x, y in zip(b, d)])
            elif o == 'sub':
                (a, b), (c, d) = val[s[1]], val[s[2]]
                val[k] = ((a[0] - c[0], a[1] - c[1], a[2] - c[2], a[3] - c[3], a[4] - c[4], a[5] - c[5], a[6] - c[6], a[7] + c[7]),
                          (b[0] - d[0], b[1] - d[1], b[2] - d[2], b[3] - d[3], b[4] - d[4], b[5] - d[5], b[6] - d[6], b[7] + d[7]))
            elif o == 'neg':
                a, b = val[s[1]]
                val[k] = tuple([-x for x in a[:7]]) + a[7:], tuple([-x for x in b[:7]]) + b[7:]
            elif o == 'cst':
                val[k] = (s[1],) + (0,) * 7, (s[2],) + (0,) * 7
            elif o == 'par':
                val[k] = (D['pc'][s[1]],) + tuple(SC if i == s[1] else 0 for i in range(6)) + (0,), zero
            else:
                j = s[1]
                r, i = (D['rR'][j], D['rI'][j]) if o == 'box' else (0, 0)
                val[k] = (D['cR'][j], *D['V'][j], *pad, r), (D['cI'][j], *D['V'][self.n + j], *pad, i)
        return extra

    def radii(self, D):
        """radii in which the test succeeds: grown by three tenths beyond what the test asks for until it holds"""
        n, h, Y = self.n, D['h'], D['Y']
        m = range(2 * n)
        val = [None] * len(self.steps)
        r = [1] * (2 * n)
        D['rR'], D['rI'] = r[:n], r[n:]
        extra = self.forms(D, val, self.fixed)
        column = list(zip(*[val[k][0] for k in self.at_middle], *[val[k][1] for k in self.at_middle]))
        first = []
        for row in Y:
            c, e = times_y(row, column, extra)
            first.append(magnitude(c[0], c[1:], e, h))
        for _ in range(24):
            D['rR'], D['rI'] = r[:n], r[n:]
            self.forms(D, val, self.moving)
            need = [f * SC for f in first]
            for b in m:
                at = [val[row[b % n]] for row in self.slope_at]
                if b < n:
                    entries = [f[0] for f in at] + [f[1] for f in at]
                else:
                    entries = [tuple([-x for x in f[1][:7]]) + f[1][7:] for f in at] + [f[0] for f in at]
                column = list(zip(*entries))
                for a in m:
                    c, e = times_y(Y[a], column, extra)
                    need[a] += magnitude((SC if a == b else 0) - c[0], c[1:], e, h) * r[b]
            if all([need[a] < r[a] * SC for a in m]):
                return
            r = [max(r[a], 1300 * need[a] // (1000 * SC) + 1) for a in m]
            if max(r) > 64 * SC:
                break
        raise ValueError('no radii')

    def numbers(self, box, start):
        """box: middle and half width of every parameter; everything of a record between the box and the codes"""
        z = newton(self.rows, self.k, self.n, [float(c) for c, _ in box], start)
        if z is None:
            raise ValueError('no zero')
        cR, cI, V_, Y, _ = data_at(self.rows, self.k, self.n, [c for c, _ in box], z)
        D = dict(pc=[int(c * SC) for c, _ in box], h=[int(r * SC) for _, r in box], cR=cR, cI=cI, V=V_, Y=Y)
        self.radii(D)
        return D['pc'] + D['h'] + cR + cI + D['rR'] + D['rI'] + [v for M in (V_, Y, zinv_float(Y)) for r in M for v in r]


def magnitude(c, slopes, e, h):
    return abs(c) - (-sum([abs(x) * y for x, y in zip(slopes, h)]) >> 80) + e


def times_y(Y, column, extra):
    """a row of Y times a column of forms, every product rounded by itself"""
    return [sum([(y * v) >> 80 for y, v in zip(Y, c)]) for c in column[:7]], sum([-(-(abs(y) * v) >> 80) for y, v in zip(Y, column[7])]) + len(Y) * extra


def ad_eval(e, x, N, memo):
    key = id(e)
    hit = memo.get(key)
    if hit is not None:
        return hit[1]
    t = e[0]
    if t == 'cst':
        r = (complex(e[1], e[2]) / SCF, None)
    elif t == 'var':
        g = [0j] * N
        g[e[1]] = 1 + 0j
        r = (x[e[1]], g)
    elif t in ('add', 'sub'):
        a, ga = ad_eval(e[1], x, N, memo)
        b, gb = ad_eval(e[2], x, N, memo)
        if t == 'sub':
            v = a - b
            if gb is None:
                g = ga
            elif ga is None:
                g = [-y for y in gb]
            else:
                g = [p - q for p, q in zip(ga, gb)]
        else:
            v = a + b
            if gb is None:
                g = ga
            elif ga is None:
                g = gb
            else:
                g = [p + q for p, q in zip(ga, gb)]
        r = (v, g)
    elif t == 'mul':
        a, ga = ad_eval(e[1], x, N, memo)
        b, gb = ad_eval(e[2], x, N, memo)
        if ga is None and gb is None:
            g = None
        elif ga is None:
            g = [a * q for q in gb]
        elif gb is None:
            g = [b * p for p in ga]
        else:
            g = [b * p + a * q for p, q in zip(ga, gb)]
        r = (a * b, g)
    elif t == 'neg':
        a, ga = ad_eval(e[1], x, N, memo)
        r = (-a, None if ga is None else [-p for p in ga])
    elif t == 'conj':
        a, ga = ad_eval(e[1], x, N, memo)
        r = (a.conjugate(), None)
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def csolve(A, b):
    n = len(b)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: size(M[i][c]))
        if size(M[piv][c]) == 0:
            raise ZeroDivisionError('singular')
        M[c], M[piv] = (M[piv], M[c])
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f != 0:
                for j in range(c, n + 1):
                    M[i][j] -= f * M[c][j]
    x = [0j] * n
    for i in range(n - 1, -1, -1):
        s = M[i][n] - total((M[i][j] * x[j] for j in range(i + 1, n)))
        x[i] = s / M[i][i]
    return x


def rinv(A):
    n = len(A)
    M = [list(map(float, A[i])) + [1.0 if j == i else 0.0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: abs(M[i][c]))
        if M[piv][c] == 0:
            raise ZeroDivisionError('singular')
        M[c], M[piv] = (M[piv], M[c])
        p = M[c][c]
        M[c] = [v / p for v in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [vi - f * vc for vi, vc in zip(M[i], M[c])]
    return [row[n:] for row in M]


def realify(J):
    n = len(J)
    R = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            a, b = (J[i][j].real, J[i][j].imag)
            R[i][j] = a
            R[i][n + j] = -b
            R[n + i][j] = b
            R[n + i][n + j] = a
    return R


def rows_jac(F, x, k, n):
    N = k + n
    memo = {}
    vals, J, P = ([], [], [])
    for f in F:
        v, g = ad_eval(f, x, N, memo)
        if g is None:
            g = [0j] * N
        vals.append(v)
        J.append(g[k:k + n])
        P.append(g[:k])
    return (vals, J, P)


def newton(F, k, n, p, z0, iters=40, tol=1e-14):
    z = list(z0)
    for it in range(iters):
        x = [complex(t) for t in p] + z
        vals, J, _ = rows_jac(F, x, k, n)
        try:
            dz = csolve(J, vals)
        except ZeroDivisionError:
            return None
        if not all((math.isfinite(size(t)) for t in dz)):
            return None
        z = [z[i] - dz[i] for i in range(n)]
        if max((size(t) for t in dz)) < tol * (1 + max((size(t) for t in z))):
            x = [complex(t) for t in p] + z
            vals, _, _ = rows_jac(F, x, k, n)
            if max((size(v) for v in vals)) < 1e-09:
                return z
            return None
    return None


def iround(x):
    return int(round(x * SCF))


def data_at(F, k, n, pc_frac, z):
    p = [float(t) for t in pc_frac]
    x = [complex(t) for t in p] + list(z)
    vals, J, P = rows_jac(F, x, k, n)
    Vm = [[0] * k for _ in range(2 * n)]
    for t in range(k):
        dz = csolve(J, [-P[i][t] for i in range(n)])
        for j in range(n):
            Vm[j][t] = iround(dz[j].real)
            Vm[n + j][t] = iround(dz[j].imag)
    Yr = rinv(realify(J))
    Y = [[iround(Yr[a][c]) for c in range(2 * n)] for a in range(2 * n)]
    cR = [iround(t.real) for t in z]
    cI = [iround(t.imag) for t in z]
    return (cR, cI, Vm, Y, J)


def zinv_float(Y):
    m2 = len(Y)
    Ym = [[Y[a][c] / SCF for c in range(m2)] for a in range(m2)]
    Zm = rinv(Ym)
    return [[iround(Zm[a][c]) for c in range(m2)] for a in range(m2)]


def principal(u, xi, w2, w3):
    I = 1j
    Q02 = (I - u ** 3) * (I - u ** 3 * w2)
    Q12 = (-I - u ** 3) * (-I - u ** 3 * w2)
    Q03 = (I * u ** 2 - xi) * (I - u ** 2 * w3)
    Q13 = (-I * u ** 2 - xi) * (-I - u ** 2 * w3)
    v02 = root(-4 / Q02)
    v12 = root(-4 / Q12)
    return [(v02 + v12) / 2, -8 * I * (1 + w2) / (Q02 * Q12 * (v02 + v12)), root(-4 / Q03), root(-4 / Q13)]


def r_prime(xlo):
    R = Fr(math.ceil(KQ / float(xlo) ** 1.5 * 2 ** 20) + 1, 2 ** 20)
    while R * R * xlo ** 3 < KQ * KQ:
        R += Fr(1, 2 ** 20)
    return R


def ptq(R, q, t):
    d = 1 + t * t
    x, y = (R * (1 - t * t) / d, R * 2 * t / d)
    for _ in range(q):
        x, y = (-y, x)
    return (x, y)


def arc_box_exact(R, q, t1, t2):
    x1, y1 = ptq(R, q, t1)
    x2, y2 = ptq(R, q, t2)
    out = []
    for a, b in ((x1, x2), (y1, y2)):
        lo_, hi_ = (min(a, b), max(a, b))
        c = Fr(round((lo_ + hi_) / 2 * 2 ** 30), 2 ** 30)
        h = max(c - lo_, hi_ - c)
        h = Fr(math.ceil(h * 2 ** 30) + 1, 2 ** 30)
        out.append((c, h))
    return out


SYSTEMS = {}


def system(signs=None):
    """the circle (no signs) or the tube of a sheet"""
    if signs not in SYSTEMS:
        SYSTEMS[signs] = System(circle_equations(), 6, 4) if signs is None else System(tube_equations(signs), 4, 5)
    return SYSTEMS[signs]


def base_box(row, cell, i, j):
    """middle and half widths of a base: u, xi, half width, omega (two parts), half width"""
    kk = 4 if cell == 0 else 3
    return Fr(2 * row + 1, 32), Fr(47 + 2 * cell, 32), Fr(1, 32), Fr(2 * i + 1 - 2 * kk, 2), Fr(2 * j + 1 - 2 * kk, 2), Fr(1, 2)


def leaf_box(b, path):
    """the box after the splits of the path, P (u and xi) or O (omega) with the number of the child, or W (halves of the arc, last two numbers)"""
    u, x, h, o, p, g, s, t = b
    for k in range(0, len(path), 2):
        c = int(path[k + 1])
        if path[k] == 'W':
            m = (s + t) / 2
            s, t = (s, m) if c == 0 else (m, t)
        elif path[k] == 'P':
            h = h / 2
            u += (2 * (c // 2) - 1) * h
            x += (2 * (c % 2) - 1) * h
        else:
            g = g / 2
            o += (2 * (c // 2) - 1) * g
            p += (2 * (c % 2) - 1) * g
    return u, x, h, o, p, g, s, t


def radius(cell):
    return r_prime(Fr(46 + 2 * cell, 32))


def circle(row, cell, i, j, path, sheets, rp):
    """the 248 numbers of a piece; path: A<quarter><part>, then the splits; sheets: the 40 numbers that all pieces of the base have at the end"""
    q, k = int(path[1]), int(path[2])
    u, x, h, o, p, g, a, b = leaf_box(base_box(row, cell, i, j) + (Fr(k, 4), Fr(k + 1, 4)), path[3:])
    w = arc_box_exact(rp, q, a, b)
    f = [float(c) for c in (u, x, w[0][0], w[1][0], o, p)]
    w2 = complex(f[2], f[3])
    start = principal(f[0], f[1], w2, f[0] * w2 - complex(f[4], f[5]))
    return [5, q, int(a * SC), int(b * SC)] + system().numbers([(u, h), (x, h), w[0], w[1], (o, g), (p, g)], start) + list(sheets)


def tube(row, cell, i, j, signs, path, square, code):
    """the 279 numbers of a tube; square: middle and half side of the square of the sheet; code: the test that excludes the box, with its numbers"""
    u, x, h, o, p, g, _, _ = leaf_box(base_box(row, cell, i, j) + (0, 0), path)
    w2 = complex(square[0] / SC, square[1] / SC)
    start = [w2] + principal(float(u), float(x), w2, float(u) * w2 - complex(float(o), float(p)))
    return [4] + list(signs) + system(tuple(signs)).numbers([(u, h), (x, h), (o, g), (p, g)], start) + list(code) + list(square)


def packed(numbers):
    """width and one whole number, each entry shifted to be positive"""
    w = max(abs(v).bit_length() for v in numbers) + 2
    s = 1 << (w - 1)
    n = 0
    for v in reversed(numbers):
        n = (n << w) | (v + s)
    return w, n
