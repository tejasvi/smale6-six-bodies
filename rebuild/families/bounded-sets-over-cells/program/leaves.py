"""leaves.py: the numbers that close one box [a, b] x [c, d] of a cover (bounds in units of 2^-80), out of the box alone.

Over a point (x2, x3) the limit system has the unknowns ka, kb, lam, w, a3, g, Y2, Y3, Y4, Y5 and is solved in closed form once two signs are
chosen: ka^2 P^3 = R^3, kb^2 Q^3 = S^3 with P = i - x2, Q = i + x2, R = i - x3, S = i + x3.
A choice of signs is excluded over the box when a remainder is not zero there (excl), when its w lies outside the square W3sq of the piece
(outW), or when w is too large for that square (outP). The ways to close a box:
  excl     all four choices of signs are excluded by a remainder
  excl3    one choice is enclosed by a box (class Enclosure), its remainder g is not zero there; the three others are excluded
  out4     the same, but the enclosed w lies outside the square of the piece
  none5    all four choices are excluded in one of the three ways, with the roots of one enclosure
  wall3    one choice is enclosed, g may be zero; a contraction for the double root follows (strip)
  wallS    the same with the contraction in the coordinates scaled by x3 - x2 (strip_scaled)
  trip     the same with a contraction round a triple root (triple)"""
import json
import os
from doubles import add, cube, length, mul, neg, quot, root, scale, sub, whole
from exact import (SC, S36, Affine, aadd, aneg, asub, badd, bmul, bsub, cadd, cmul, csub, disc, imul, point, real, root_up, run, size, up)
from exact import cube as box_cube
import linear

UNIT = float(SC)
SIGNS = ((1, 1), (1, -1), (-1, 1), (-1, -1))
ONE, I, C16, C2 = point(SC, 0), point(0, SC), point(16 * SC, 0), point(2 * SC, 0)
with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'steps.json'), encoding='utf-8') as f:
    STEPS = json.load(f)


class Over:
    """the box, its middle, and the powers that all choices of signs share"""
    def __init__(self, a, b, c, d):
        self.bounds = a, b, c, d
        self.m2, self.m3 = float(a + b) / 2 / UNIT, float(c + d) / 2 / UNIT
        self.R3, self.S3 = cube(sub((0.0, 1.0), (self.m3, 0.0))), cube(add((0.0, 1.0), (self.m3, 0.0)))
        x2, x3 = real(a, b), real(c, d)
        self.P3, self.Q3 = box_cube(csub(I, x2)), box_cube(cadd(I, x2))
        self.r3, self.s3 = box_cube(csub(I, x3)), box_cube(cadd(I, x3))


def radius(den, rest):
    """a bound of the distance to the quotient: |rest| / |den| rounded up, or None when den may be zero"""
    lo = size(den)[0]
    return up(size(rest)[1] * SC, lo) + 1 if lo > 0 else None


def excluded(o, ka, kb, zka, zkb, square=None, large=False):
    """one choice of signs with the boxes ka, kb of the two roots and their middles zka, zkb: (way, lam, w, a3 with radii), or None.
    square = W3sq of the piece (centre, radius) allows the way outW, large also the way outP"""
    lam = quot(sub(zka, (1.0, 0.0)), sub(zkb, (1.0, 0.0)))
    lr, li = whole(lam, UNIT)
    den = csub(kb, ONE)
    rl = radius(den, csub(csub(ka, ONE), cmul(den, point(lr, li))))
    if rl is None:
        return None
    blam = disc(lr, li, rl)
    l2s = mul(mul(lam, lam), o.S3)
    w = quot(mul((0.0, 1.0), sub(o.R3, l2s)), add(l2s, o.R3))
    wr, wi = whole(w, UNIT)
    b2s, cw = cmul(cmul(blam, blam), o.s3), point(wr, wi)
    below = cadd(b2s, o.r3)
    rw = radius(below, csub(cmul(o.r3, csub(I, cw)), cmul(b2s, cadd(I, cw))))
    if rw is not None:
        bw = disc(wr, wi, rw)
        a3 = quot(w, sub((1.0, 0.0), lam))
        cr, ci = whole(a3, UNIT)
        den = csub(ONE, blam)
        r3 = radius(den, csub(bw, cmul(den, point(cr, ci))))
        if r3 is not None:
            ba = disc(cr, ci, r3)
            if size(cadd(cmul(cmul(cmul(ba, ba), o.r3), csub(I, bw)), C16))[0] > 0:
                return 'excl', lr, li, rl, wr, wi, rw, cr, ci, r3
        if square and apart(wr, wi, rw, square):
            return 'outW', lr, li, rl, wr, wi, rw, 0, 0, 0
    if square and large:
        top = size(cmul(I, csub(o.r3, b2s)))[0]
        if (abs(square[0]) + abs(square[1]) + 2 * square[2]) * size(below)[1] < top * SC:
            return 'outP', lr, li, rl, 0, 0, 0, 0, 0, 0
    return None


def apart(cr, ci, r, square):
    a, b, s = square
    return cr + r < a - s or a + s < cr - r or ci + r < b - s or b + s < ci - r


def turned(s, box):
    return box if s > 0 else ((-box[0][1], -box[0][0]), (-box[1][1], -box[1][0]))


def limit_certificate(o):
    """leaf excl: the two roots with their radii and the numbers of all four choices of signs, or None"""
    P3, Q3 = cube(sub((0.0, 1.0), (o.m2, 0.0))), cube(add((0.0, 1.0), (o.m2, 0.0)))
    out, boxes, mids = [], [], []
    for z, a, b in ((root(quot(o.R3, P3)), o.P3, o.r3), (root(quot(o.S3, Q3)), o.Q3, o.s3)):
        c = whole(z, UNIT)
        cc = point(*c)
        lo, g = size(a)[0], size(cc)[0]
        if lo <= 0 or g <= 0:
            return None
        r = up(size(csub(b, cmul(a, cmul(cc, cc))))[1] * SC * SC, lo * g) + 1
        out += [c[0], c[1], r]
        boxes.append(disc(c[0], c[1], r))
        mids.append(z)
    signs = []
    for sa, sb in SIGNS:
        e = excluded(o, turned(sa, boxes[0]), turned(sb, boxes[1]), scale(mids[0], float(sa)), scale(mids[1], float(sb)))
        if e is None:
            return None
        signs.append(e)
    return out, signs


# ---- the box around the solution for one choice of signs
def closed(x2, x3, sa, sb):
    P, Q, R, S = sub((0.0, 1.0), (x2, 0.0)), add((0.0, 1.0), (x2, 0.0)), sub((0.0, 1.0), (x3, 0.0)), add((0.0, 1.0), (x3, 0.0))
    R3, S3 = cube(R), cube(S)
    ka, kb = scale(root(quot(R3, cube(P))), float(sa)), scale(root(quot(S3, cube(Q))), float(sb))
    lam = quot(sub(ka, (1.0, 0.0)), sub(kb, (1.0, 0.0)))
    l2s = mul(mul(lam, lam), S3)
    w = quot(mul((0.0, 1.0), sub(R3, l2s)), add(l2s, R3))
    a3 = quot(w, sub((1.0, 0.0), lam))
    g = add(mul(mul(mul(a3, a3), R3), sub((0.0, 1.0), w)), (16.0, 0.0))
    return [ka, kb, lam, w, a3, g, scale(mul(mul(P, ka), a3), .5), scale(mul(mul(mul(Q, kb), lam), a3), .5), scale(mul(R, a3), .5),
            scale(mul(mul(S, lam), a3), .5)]


def system(z, x2, x3):
    ka, kb, lam, w, a3, g, y2, y3, y4, y5 = z
    i, one = (0.0, 1.0), (1.0, 0.0)
    P, Q, R, S = sub(i, (x2, 0.0)), add(i, (x2, 0.0)), sub(i, (x3, 0.0)), add(i, (x3, 0.0))
    R3, S3 = cube(R), cube(S)
    l2s = mul(mul(lam, lam), S3)
    return [sub(mul(mul(ka, ka), cube(P)), R3), sub(mul(mul(kb, kb), cube(Q)), S3), sub(mul(lam, sub(kb, one)), sub(ka, one)),
            sub(mul(w, add(l2s, R3)), mul(i, sub(R3, l2s))), sub(mul(a3, sub(one, lam)), w),
            sub(g, add(mul(mul(mul(a3, a3), R3), sub(i, w)), (16.0, 0.0))), sub(scale(y2, 2.0), mul(mul(P, ka), a3)),
            sub(scale(y3, 2.0), mul(mul(mul(Q, kb), lam), a3)), sub(scale(y4, 2.0), mul(R, a3)), sub(scale(y5, 2.0), mul(mul(S, lam), a3))]


def derivative(z, x2, x3):
    ka, kb, lam, w, a3 = z[:5]
    i, one = (0.0, 1.0), (1.0, 0.0)
    P, Q, R, S = sub(i, (x2, 0.0)), add(i, (x2, 0.0)), sub(i, (x3, 0.0)), add(i, (x3, 0.0))
    P3, Q3, R3, S3 = cube(P), cube(Q), cube(R), cube(S)
    J = [[(0.0, 0.0)] * 10 for _ in range(10)]
    J[0][0] = mul(scale(ka, 2.0), P3)
    J[1][1] = mul(scale(kb, 2.0), Q3)
    J[2][0], J[2][1], J[2][2] = (-1.0, 0.0), lam, sub(kb, one)
    J[3][2] = add(mul(mul(scale(w, 2.0), lam), S3), mul(mul((0.0, 2.0), lam), S3))
    J[3][3] = add(mul(mul(lam, lam), S3), R3)
    J[4][2], J[4][3], J[4][4] = neg(a3), (-1.0, 0.0), sub(one, lam)
    J[5][3], J[5][4], J[5][5] = mul(mul(a3, a3), R3), mul(mul(scale(a3, -2.0), R3), sub(i, w)), one
    J[6][0], J[6][4], J[6][6] = mul(neg(P), a3), mul(neg(P), ka), (2.0, 0.0)
    J[7][1], J[7][2], J[7][4], J[7][7] = mul(mul(neg(Q), lam), a3), mul(mul(neg(Q), kb), a3), mul(mul(neg(Q), kb), lam), (2.0, 0.0)
    J[8][4], J[8][8] = neg(R), (2.0, 0.0)
    J[9][2], J[9][4], J[9][9] = mul(neg(S), a3), mul(neg(S), lam), (2.0, 0.0)
    return J


def rows():
    """the ten equations as trees over the entries 0 x2, 1 x3, 2 .. 11 the unknowns; whole numbers are constants (re, im)"""
    v = [('v', k) for k in range(12)]
    ka, kb, lam, w, a3, g, y2, y3, y4, y5 = v[2:]
    c = lambda re, im=0: ('c', re, im)  # noqa: E731
    m = lambda *a: a[0] if len(a) == 1 else ('*', m(*a[:-1]), a[-1])  # noqa: E731
    plus, minus = (lambda a, b: ('+', a, b)), (lambda a, b: ('-', a, b))
    third = lambda e: ('*', e, ('*', e, e))  # noqa: E731
    P, Q, R, S = minus(c(0, 1), v[0]), plus(c(0, 1), v[0]), minus(c(0, 1), v[1]), plus(c(0, 1), v[1])
    l2s = m(lam, lam, third(S))
    return [minus(m(ka, ka, third(P)), third(R)), minus(m(kb, kb, third(Q)), third(S)),
            minus(m(lam, minus(kb, c(1))), minus(ka, c(1))), minus(m(w, plus(l2s, third(R))), m(c(0, 1), minus(third(R), l2s))),
            minus(m(a3, minus(c(1), lam)), w), minus(g, plus(m(m(a3, a3, third(R)), minus(c(0, 1), w)), c(16))),
            minus(m(c(2), y2), m(P, ka, a3)), minus(m(c(2), y3), m(Q, kb, lam, a3)), minus(m(c(2), y4), m(R, a3)),
            minus(m(c(2), y5), m(S, lam, a3))]


def slope(e, j):
    """the derivative by entry j, by the product rule, nothing shortened"""
    if e[0] == 'c':
        return 'c', 0, 0
    if e[0] == 'v':
        return 'c', int(e[1] == j), 0
    if e[0] == '*':
        return '+', ('*', slope(e[1], j), e[2]), ('*', e[1], slope(e[2], j))
    return e[0], slope(e[1], j), slope(e[2], j)


def in_steps(trees, entries):
    """the trees as one list of steps, equal parts once"""
    place, steps = {('v', k): k for k in range(entries)}, []

    def put(e):
        if e not in place:
            s = e if e[0] == 'c' else (e[0], put(e[1]), put(e[2]))
            steps.append(s)
            place[e] = entries - 1 + len(steps)
        return place[e]
    ends = [put(e) for e in trees]
    return steps, ends


class System:
    """n equations in n unknowns and the two parameters, with their slopes"""
    def __init__(self, equations):
        self.n = len(equations)
        self.steps, self.ends = in_steps(equations, 2 + self.n)
        self.slope_steps, self.slope_ends = in_steps([slope(e, 2 + j) for e in equations for j in range(self.n)], 2 + self.n)


TEN = System(rows())


def evaluate(steps, start, A):
    v = list(start)
    for s in steps:
        v.append(((int(s[1] * SC), 0, 0, 0), (s[2] * SC, 0, 0, 0)) if s[0] == 'c' else aadd(v[s[1]], v[s[2]]) if s[0] == '+' else
                 asub(v[s[1]], v[s[2]]) if s[0] == '-' else A.cmul(v[s[1]], v[s[2]]))
    return v


class Box:
    """a box around the solution of a system over the parameters: centre c (2 n whole numbers, real parts first), slopes V by the two parameters,
    radii r, the approximate inverse Y of the derivative, its inverse Z, and radii f of a box without slopes around it"""
    def __init__(self, o, system):
        a, b, c, d = o.bounds
        self.pc, self.h = ((a + b) // 2, (c + d) // 2), ((b - a) // 2, (d - c) // 2)
        self.system, self.n = system, system.n

    def set(self, z, J, V):
        """centre z, derivative J, slopes V as doubles"""
        n = range(self.n)
        self.V = [[round(V[t][j][k] * UNIT) for t in (0, 1)] for k in (0, 1) for j in n]
        real_form = [[p[0] for p in r] + [-p[1] for p in r] for r in J] + [[p[1] for p in r] + [p[0] for p in r] for r in J]
        self.Y = [[round(y * UNIT) for y in r] for r in linear.inverse(real_form)]
        self.c = [round(p[0] * UNIT) for p in z] + [round(p[1] * UNIT) for p in z]

    def entries(self, r):
        v, n, zero = self.V, self.n, (0, 0, 0, 0)
        return [((self.pc[0], SC, 0, 0), zero), ((self.pc[1], 0, SC, 0), zero)] + [
            ((self.c[j], v[j][0], v[j][1], r[j]), (self.c[n + j], v[n + j][0], v[n + j][1], r[n + j])) for j in range(n)]

    def tune(self, tries=30, given=None):
        """radii: grown until the image of the box lies inside the box; with given radii only that check"""
        A = Affine(self.h)
        n, (h0, h1), T_ = self.n, self.h, self.system
        used = [[(c, y) for c, y in enumerate(r) if y] for r in self.Y]
        F = evaluate(T_.steps, self.entries([0] * (2 * n)), A)
        F = [F[k][p] for p in (0, 1) for k in T_.ends]

        def times(row, col):
            s0 = s1 = s2 = 0
            s3 = 2 * n * A.step
            for c, y in row:
                q = col[c]
                s0 += y * q[0] // SC
                s1 += y * q[1] // SC
                s2 += y * q[2] // SC
                s3 += up(abs(y) * q[3])
            return s0, up(abs(s1) * h0 + abs(s2) * h1) + s3
        shift = [abs(s) + t for s, t in (times(row, F) for row in used)]
        r = given or [1] * (2 * n)
        for it in range(tries):
            v = evaluate(T_.slope_steps, self.entries(r), A)
            D = [[v[T_.slope_ends[n * i + j]] for j in range(n)] for i in range(n)]
            cols = [[D[i][j][0] for i in range(n)] + [D[i][j][1] for i in range(n)] for j in range(n)]
            cols += [[aneg(D[i][j][1]) for i in range(n)] + [D[i][j][0] for i in range(n)] for j in range(n)]
            T = []
            for a, row in enumerate(used):
                s = shift[a] * SC
                for b in range(2 * n):
                    p, q = times(row, cols[b])
                    s += (abs((SC if a == b else 0) - p) + q) * r[b]
                T.append(s)
            if all(t < x * SC for t, x in zip(T, r)):
                self.r = r
                return True
            if given or it >= 8 and any(t > 1000000 * x * SC for t, x in zip(T, r)):
                return False
            r = [max(x, 1250 * t // (1000 * SC) + 1) for t, x in zip(T, r)]
        return False

    def finish(self):
        """the inverse Z of Y and the radii f"""
        n = self.n
        self.Z = inverse_of(self.Y)
        s = [sum(abs(v) * h for v, h in zip(self.V[j], self.h)) // SC + self.r[j] for j in range(2 * n)]
        self.f = [max(s[j], s[n + j]) + 2 for j in range(n)]

    def inverse_holds(self):
        """|SC^2 - Z Y| against the radii, as Lean checks it"""
        k = range(2 * self.n)
        for a in k:
            s = 0
            for b in k:
                s += abs((SC * SC if a == b else 0) - sum(self.Z[a][c] * self.Y[c][b] for c in k)) * self.r[b]
            if s >= SC * SC * self.r[a]:
                return False
        return True

    def box(self, j):
        return disc(self.c[j], self.c[self.n + j], self.f[j])

    def middle(self, j):
        return self.c[j] / UNIT, self.c[self.n + j] / UNIT

    def misses(self, j, value):
        """the box of unknown j does not hold the real number value"""
        (a, b), (c, d) = self.box(j)
        return value < a or b < value or 0 < c or d < 0


class Enclosure(Box):
    """the box around the solution of the limit system for the signs (sa, sb)"""
    def __init__(self, o, sa, sb):
        Box.__init__(self, o, TEN)
        x2, x3 = o.m2, o.m3
        z = closed(x2, x3, sa, sb)
        for _ in range(3):
            z = [sub(p, q) for p, q in zip(z, linear.solve(derivative(z, x2, x3), system(z, x2, x3)))]
        self.ok = max(abs(complex(*p)) for p in system(z, x2, x3)) <= 1e-9 * (1 + max(abs(complex(*p)) for p in z))
        if not self.ok:
            return
        J, e = derivative(z, x2, x3), 1e-7
        V = []
        for p, q in ((system(z, x2 + e, x3), system(z, x2 - e, x3)), (system(z, x2, x3 + e), system(z, x2, x3 - e))):
            V.append([neg(s) for s in linear.solve(J, [scale(sub(s, t), 1.0 / (2 * e)) for s, t in zip(p, q)])])
        self.set(z, J, V)
        self.ok = self.tune()


def inverse_of(Y, more=240):
    """SC^2 / Y rounded to whole numbers: elimination in whole numbers with 240 bits more"""
    n = len(Y)
    M = [[y << more for y in r] + [(1 << more) if i == j else 0 for j in range(n)] for i, r in enumerate(Y)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(M[i][k]))
        M[k], M[p] = M[p], M[k]
        t = M[k][k]
        top = [(m << more) // t for m in M[k][k:]]
        M[k][k:] = top
        for i in range(n):
            if i != k and M[i][k]:
                q = M[i][k]
                M[i][k:] = [x - (q * y >> more) for x, y in zip(M[i][k:], top)]
    half = 1 << (more - 161)
    return [[(x + half) >> (more - 160) for x in r[n:]] for r in M]


def choices(o, E, signs, square=None, large=False):
    """the numbers of some choices of signs with the roots of the enclosure E, or None when one of them is not excluded"""
    out = []
    for s, t in signs:
        e = excluded(o, turned(s, E.box(0)), turned(t, E.box(1)), scale(E.middle(0), float(s)), scale(E.middle(1), float(t)), square, large)
        if e is None:
            return None
        out.append(e)
    return out


LOW = 80 - 36


def outward(lo, hi):
    return lo >> LOW, up(hi, 1 << LOW)


def widened(E, j):
    (p, q), (r, s) = E.box(j)
    p, q = outward(p, q)
    r, s = outward(r, s)
    return p - 1, q + 1, r - 1, s + 1


def contraction(steps, x2, x3, hb, u, ks):
    """the box for the double root (unit 2^-36): the ranges, the approximate inverse R of the slope matrix, weights d, the bound qn / 2^30 and
    the sizes n of the remainders"""
    v = run(steps['steps'], [x2, x3, hb, u] + ks + [u] + ks)
    A = [[v[k] for k in r] for r in steps['matrix']]
    mid = lambda p, q: float(p + q) / 2 / float(S36)  # noqa: E731
    Q = linear.inverse_complex([[(mid(z[0], z[1]), mid(z[2], z[3])) for z in r] for r in A])
    R = [[whole(z, float(S36)) for z in r] for r in Q]
    n = remainders(R, A)
    w = linear.direction(n)
    qd = 1 << 30
    qn = max(up(sum(p * q for p, q in zip(n[i], w)) * qd, w[i] * S36) for i in range(7))
    return dict(x2=x2, x3=x3, hb=hb, u=u, ks=ks, R=R, d=w, qn=qn, qd=qd, n=n)


def times(R, column):
    s = (0, 0, 0, 0)
    for (re, im), c in zip(R, column):
        s = badd(s, bmul((re, re, im, im), c))
    return s


def norm_up(s):
    return root_up(max(s[0] * s[0], s[1] * s[1]) + max(s[2] * s[2], s[3] * s[3]))


def remainders(R, A):
    """bounds of the entries of 1 - R A"""
    k = len(R)
    return [[norm_up(bsub((S36 * (i == j),) * 2 + (0, 0), times(R[i], [A[t][j] for t in range(k)]))) for j in range(k)] for i in range(k)]


def strip(o, E, hbits=24, room=64):
    a, b, c, d = o.bounds
    t = 1 << (36 - hbits)
    return contraction(STEPS['strip'], outward(a, b) + (0, 0), outward(c, d) + (0, 0), (-t, t, -t, t), widened(E, 3),
                       [(-room, room, -room, room)] + [widened(E, j) for j in (6, 7, 8, 9)])


def strip_scaled(o, E, room=64):
    """the same in the coordinates (v03 - v02) / t, (v13 - v12) / t with t = x3 - x2; None when they do not fit"""
    a, b, c, d = o.bounds
    lo, hi = c - b, d - a
    if lo <= 0:
        return None
    t = up(4096 * SC, lo) + 1

    def ratio(i, j):
        out = []
        for k in (0, 10):
            p, r = E.c[i + k] - E.c[j + k], E.f[i] + E.f[j]
            out += [min((p - r) * S36 // lo, (p - r) * S36 // hi) - 1, max(up((p + r) * S36, lo), up((p + r) * S36, hi)) + 1]
        return tuple(out)
    S = contraction(STEPS['scaled'], outward(a, b) + (0, 0), outward(c, d) + (0, 0), (-t, t, -t, t), widened(E, 3),
                    [(-room, room, -room, room), widened(E, 6), widened(E, 7), ratio(8, 6), ratio(9, 7)])
    return S


def scaled_fits(o, E, S):
    """the boxes of the scaled strip hold the boxes of the enclosure, as Lean checks it"""
    a, b, c, d = o.bounds
    lo, hi = c - b, d - a

    def holds(box, j):
        (p, q), (r, s) = E.box(j)
        return box[0] << LOW < p and q < box[1] << LOW and box[2] << LOW < r and s < box[3] << LOW

    def ratio(box, i, j):
        for k, m in ((0, 0), (10, 2)):
            p, r = E.c[i + k] - E.c[j + k], E.f[i] + E.f[j]
            if not all(box[m] * t < S36 * (p - r) and S36 * (p + r) < box[m + 1] * t for t in (lo, hi)):
                return False
        return True
    return (0 < lo and S['hb'][0] * lo <= -4096 * SC and 4096 * SC <= S['hb'][1] * lo and holds(S['u'], 3) and holds(S['ks'][1], 6)
            and holds(S['ks'][2], 7) and ratio(S['ks'][3], 8, 6) and ratio(S['ks'][4], 9, 7))


# ---- the triple root: six equations in W3, h, v02, v12, v03, v13 (unit 2^-36)
def evaluate_doubles(steps, start):
    v = list(start)
    for op, *a in steps:
        v.append(add(v[a[0]], v[a[1]]) if op == '+' else mul(v[a[0]], v[a[1]]) if op == '*' else sub(v[a[0]], v[a[1]]) if op == '-' else
                 scale(v[a[0]], .5) if op == 'h' else (float(a[0]), float(a[1])))
    return v


def eliminate(M, v):
    """M x = v for complex numbers by full elimination, largest pivot first"""
    n = len(M)
    A = [list(r) + [z] for r, z in zip(M, v)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: (length(abs(A[r][c][0]), abs(A[r][c][1])), -r))
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c:
                f = quot(A[r][c], A[c][c])
                for k in range(c, n + 1):
                    A[r][k] = sub(A[r][k], mul(f, A[c][k]))
    return [quot(A[i][n], A[i][i]) for i in range(n)]


def triple(o, E, r0=16384, half=4096):
    """the box round a triple root of the first six equations: centre, common radius, approximate inverse and remainders, or None"""
    T = STEPS['triple']
    a, b, c, d = o.bounds
    x2, x3 = outward(a, b) + (0, 0), outward(c, d) + (0, 0)
    m2, m3 = float(x2[0] + x2[1]) / 2 / float(S36), float(x3[0] + x3[1]) / 2 / float(S36)
    Y = [E.middle(3), (0.0, 0.0)] + [E.middle(j) for j in (6, 7, 8, 9)]

    def at(Y):
        return evaluate_doubles(T['steps'], [(m2, 0.0), (m3, 0.0), (0.0, 0.0)] + Y + Y)
    try:
        for _ in range(60):
            v = at(Y)
            dY = eliminate([[v[k] for k in r] for r in T['matrix']], [neg(v[k]) for k in T['rows']])
            Y = [add(p, q) for p, q in zip(Y, dY)]
            if max(length(abs(p[0]), abs(p[1])) for p in dY) < 1e-15:
                break
        v = at(Y)
        if max(length(abs(v[k][0]), abs(v[k][1])) for k in T['rows']) > 1e-9:
            return None
        J = [[v[k] for k in r] for r in T['matrix']]
        inv = [eliminate(J, [(1.0 if i == j else 0.0, 0.0) for i in range(6)]) for j in range(6)]
    except (ZeroDivisionError, OverflowError, ValueError):
        return None
    ctr = [whole(z, float(S36)) for z in Y]
    R = [[whole(inv[j][i], float(S36)) for j in range(6)] for i in range(6)]
    rho = (-r0, r0, -r0, r0)
    points = [(p, p, q, q) for p, q in ctr]
    v = run(T['steps'], [x2, x3, rho] + points + points)
    rest = [norm_up(times(r, [v[k] for k in T['rows']])) for r in R]
    qd = 1 << 20
    for e in range(40, 10, -1):
        w = 1 << e
        balls = [(p - w, p + w, q - w, q + w) for p, q in ctr]
        v = run(T['steps'], [x2, x3, rho] + balls + balls)
        n = remainders(R, [[v[k] for k in r] for r in T['matrix']])
        qn = max(up(sum(r) * w * qd, w * S36) for r in n)
        if not 0 <= qn < qd or any(t * qd >= (qd - qn) * w for t in rest):
            continue
        v = run(T['steps'], [x2, x3, (0, 0, 0, 0)] + balls + balls)
        k = v[T['odd']]
        if (k[0] <= 0 <= k[1]) and (k[2] <= 0 <= k[3]) or not 2 * half * half < r0 * r0:
            continue
        t = dict(x2=x2, x3=x3, r0=r0, c=ctr, d=[w] * 6, R=R, qn=qn, qd=qd, w=n, wr=rest)
        return t if triple_fits(o, E, t) else None
    return None


def triple_fits(o, E, t):
    """the squares of the enclosure lie in the discs of the certificate"""
    for j, i in ((3, 0), (6, 2), (7, 3), (8, 4), (9, 5)):
        r = E.f[j]
        p, q = abs(E.c[j] - (t['c'][i][0] << LOW)) + r, abs(E.c[10 + j] - (t['c'][i][1] << LOW)) + r
        if p * p + q * q >= (t['d'][i] << LOW) ** 2:
            return False
    return t['c'][1][0] ** 2 + t['c'][1][1] ** 2 < t['d'][1] ** 2


# ---- leaf wall: an inner box K for the limit solutions (certificate with an inner box), then the limit system in W, v02, v12, v03, v13 over it
def half(z):
    return cmul(z, point(SC // 2, 0))


def turned_i(z):
    """the conjugate box"""
    return z[0], (-z[1][1], -z[1][0])


def inner_certificate(o, K=None):
    """the two roots and for every choice of signs either excl or the enclosure of a3 by a square root (way inK); with K also inside K"""
    P3, Q3 = cube(sub((0.0, 1.0), (o.m2, 0.0))), cube(add((0.0, 1.0), (o.m2, 0.0)))
    a, b, c, d = o.bounds
    x2, x3 = real(a, b), real(c, d)
    out, boxes, mids = [], [], []
    for z, p, q in ((root(quot(o.R3, P3)), o.P3, o.r3), (root(quot(o.S3, Q3)), o.Q3, o.s3)):
        m = whole(z, UNIT)
        r = square_root_radius(p, q, m)
        if r is None:
            return None
        out += [m[0], m[1], r + 1]
        boxes.append(disc(m[0], m[1], r + 1))
        mids.append(z)
    signs, inner = [], []
    for sa, sb in SIGNS:
        ka, kb, zka, zkb = turned(sa, boxes[0]), turned(sb, boxes[1]), scale(mids[0], float(sa)), scale(mids[1], float(sb))
        e = excluded(o, ka, kb, zka, zkb)
        if e is None:
            lam = quot(sub(zka, (1.0, 0.0)), sub(zkb, (1.0, 0.0)))
            lr, li = whole(lam, UNIT)
            den = csub(kb, ONE)
            rl = radius(den, csub(csub(ka, ONE), cmul(den, point(lr, li))))
            if rl is None:
                return None
            blam = disc(lr, li, rl)
            l2s = mul(mul(lam, lam), o.S3)
            w = quot(mul((0.0, 1.0), sub(o.R3, l2s)), add(l2s, o.R3))
            wr, wi = whole(w, UNIT)
            b2s, cw = cmul(cmul(blam, blam), o.s3), point(wr, wi)
            rw = radius(cadd(b2s, o.r3), csub(cmul(o.r3, csub(I, cw)), cmul(b2s, cadd(I, cw))))
            if rw is None:
                return None
            bw = disc(wr, wi, rw)
            a3 = quot(w, sub((1.0, 0.0), lam))
            c3 = root(quot((-16.0, 0.0), mul(o.R3, sub((0.0, 1.0), w))))
            p, q = sub(neg(c3), a3), sub(c3, a3)
            if length(abs(p[0]), abs(p[1])) < length(abs(q[0]), abs(q[1])):
                c3 = neg(c3)
            cr, ci = whole(c3, UNIT)
            r3 = square_root_radius(cmul(o.r3, csub(I, bw)), point(-16 * SC, 0), (cr, ci))
            if r3 is None:
                return None
            r3 += 1
            if size(csub(bw, cmul(csub(ONE, blam), disc(-cr, -ci, r3))))[0] <= 0:
                return None
            ba = disc(cr, ci, r3)
            two = half(cmul(cmul(csub(I, x2), ka), ba)), half(cmul(cmul(cmul(cadd(I, x2), kb), blam), ba))
            three = half(cmul(csub(I, x3), ba)), half(cmul(cmul(cadd(I, x3), blam), ba))
            if K and not (inside(bw, K[0], K[1], K[8]) and inside(bw, K[2], K[3], K[9]) and inside(two[0], K[4], K[5], K[10])
                          and inside(two[1], K[4], -K[5], K[10]) and inside(three[0], K[6], K[7], K[11]) and inside(three[1], K[6], -K[7], K[11])):
                return None
            inner.append((bw, two, three))
            e = 'inK', lr, li, rl, wr, wi, rw, cr, ci, r3
        signs.append(e)
    return out, signs, inner


def square_root_radius(a, b, c):
    """a bound of the distance of a root of a x^2 = b to c, or None"""
    cc = point(*c)
    lo, g = size(a)[0], size(cc)[0]
    return up(size(csub(b, cmul(a, cmul(cc, cc))))[1] * SC * SC, lo * g) if lo > 0 and g > 0 else None


def inside(z, cr, ci, r):
    return cr - r < z[0][0] and z[0][1] < cr + r and ci - r < z[1][0] and z[1][1] < ci + r


def inner_box(inner):
    """squares around the enclosures, half as large again: W2, W3, v02, v03 with their radii (12 whole numbers), or None"""
    if not inner:
        return None

    def around(zs):
        a, b = min(z[0][0] for z in zs), max(z[0][1] for z in zs)
        c, d = min(z[1][0] for z in zs), max(z[1][1] for z in zs)
        p, q = (a + b) // 2, (c + d) // 2
        r = max(p - a, b - p, q - c, d - q) + 1
        return p, q, r + int(r * .5) + 2
    w = around([z[0] for z in inner])
    u = around([z for _, t, _ in inner for z in (t[0], turned_i(t[1]))])
    v = around([z for _, _, t in inner for z in (t[0], turned_i(t[1]))])
    return w[0], w[1], w[0], w[1], u[0], u[1], v[0], v[1], w[2], w[2], u[2], v[2]


def five_rows():
    """the limit system in W, v02, v12, v03, v13"""
    v = [('v', k) for k in range(7)]
    x2, x3, w, u2, u3, u4, u5 = v
    c = lambda re, im=0: ('c', re, im)  # noqa: E731
    halved = lambda e: ('*', e, ('c', .5, 0))  # noqa: E731
    third = lambda e: ('*', e, ('*', e, e))  # noqa: E731
    i, mi = c(0, 1), c(0, -1)
    A, B = ('-', x3, x2), ('*', ('-', x3, x2), w)
    minus_half, plus_half = halved(('-', A, ('*', i, B))), halved(('+', A, ('*', i, B)))
    cn = ('-', ('*', plus_half, third(u2)), ('*', minus_half, third(u3)))
    row = lambda u, j, x: ('+', ('*', ('*', u, u), ('*', ('-', j, x), ('-', j, w))), c(4))  # noqa: E731
    return [row(u2, i, x2), row(u3, mi, x2), row(u4, i, x3), row(u5, mi, x3), ('-', cn, ('*', i, B))]


FIVE = System(five_rows())


def five(y, x2, x3):
    w, a2, a3, a4, a5 = y
    t = x3 - x2
    B = scale(w, t)
    iB = mul((0.0, 1.0), B)
    minus_half, plus_half = scale(sub((t, 0.0), iB), .5), scale(add((t, 0.0), iB), .5)
    cn = sub(mul(plus_half, cube(a2)), mul(minus_half, cube(a3)))
    row = lambda a, s, x: add(mul(mul(mul(a, a), (-x, s)), sub((0.0, s), w)), (4.0, 0.0))  # noqa: E731
    return [row(a2, 1.0, x2), row(a3, -1.0, x2), row(a4, 1.0, x3), row(a5, -1.0, x3), sub(cn, iB)]


def five_derivative(y, x2, x3):
    f = five(y, x2, x3)
    cols = []
    for j in range(5):
        h = 1e-9 * (1 + length(abs(y[j][0]), abs(y[j][1])))
        p = list(y)
        p[j] = (p[j][0] + h, p[j][1])
        cols.append([scale(sub(s, t), 1.0 / h) for s, t in zip(five(p, x2, x3), f)])
    return f, [[cols[j][i] for j in range(5)] for i in range(5)]


class Local(Box):
    """the box around the solution of the five equations inside the squares K"""
    def __init__(self, o, K):
        Box.__init__(self, o, FIVE)
        self.k = [K[2], K[4], K[4], K[6], K[6], K[3], K[5], -K[5], K[7], -K[7]]
        self.rk = [K[9], K[10], K[10], K[11], K[11]]
        y, x2, x3 = [(self.k[j] / UNIT, self.k[5 + j] / UNIT) for j in range(5)], o.m2, o.m3
        big = lambda v: max(length(abs(p[0]), abs(p[1])) for p in v)  # noqa: E731
        for _ in range(60):
            f, J = five_derivative(y, x2, x3)
            dy = linear.solve(J, [neg(p) for p in f])
            y = [add(p, q) for p, q in zip(y, dy)]
            if big(dy) < 1e-16 * (1 + big(y)):
                break
        self.ok = big(five(y, x2, x3)) <= 1e-12
        if not self.ok:
            return
        f, J = five_derivative(y, x2, x3)
        e = 1e-8
        V = [[neg(s) for s in linear.solve(J, [scale(sub(p, q), 1.0 / e) for p, q in zip(g, f)])] for g in (five(y, x2 + e, x3), five(y, x2, x3 + e))]
        self.set(y, J, V)
        self.ok = self.tune()

    def alone_in(self):
        """the squares K hold no second solution, and hold this box"""
        other = Box.__new__(Box)
        other.__dict__.update(self.__dict__)
        other.c, other.V = self.k, [[0, 0]] * 10
        if not other.tune(1, self.rk * 2):
            return False
        for j in range(10):
            s = sum(abs(v) * h for v, h in zip(self.V[j], self.h))
            if self.r[j] + abs(self.c[j] - self.k[j]) + up(s) > self.rk[j % 5]:
                return False
        return True


def strip_local(o, B, hbits=24, room=64):
    a, b, c, d = o.bounds
    t = 1 << (36 - hbits)
    return contraction(STEPS['strip'], outward(a, b) + (0, 0), outward(c, d) + (0, 0), (-t, t, -t, t), widened(B, 0),
                       [(-room, room, -room, room)] + [widened(B, j) for j in (1, 2, 3, 4)])
