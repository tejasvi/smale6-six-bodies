#!/usr/bin/env python3
# rows.py: files with rows of certified solutions (LK1EN, Z1KN) as short forms and back.
# A stored file is its text with the numbers cut out that follow from others.  A line that begins with one of these signs stands for them:
#   \x01 program chart sign   outsL: for every leaf of t1 the enclosures of 16 values of a fixed calculation of 70 steps (program/steps.json) over the leaf; chart + 2: the values 0, 1 are
#                             a - b and a + b of the parameters a, b
#   \x02 j                    L<j>: the numbers of the kept leaf j, made of these enclosures
#   \x03 j                    lo<j>: the theorem that they are right, with the help value g
#   \x04 j abc cells          c<j>_abc: one of eight cases, closed by cells of a table, each as level:number
#   \x05 j zeta               K<j>: the numbers of the second kind of leaf (Z1KN)
#   \x06 record               dP: the certified solution: middle | half widths | twelve polynomials | radii | radii ( | by degree: the other order of the terms)
# The enclosures come from program/taylor.c (whole numbers only); what follows from them is computed here, with whole numbers and fractions.
import json
import os
import re
import subprocess
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
S = 1 << 80
MONO = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]
DEGREE = [0, 3, 1, 5, 4, 2]
OUTS = 0, 1, 2, 3, 4, 5, 6, 7, 50, 51, 52, 54, 86, 91, 92, 93
STEPS = json.load(open(os.path.join(HERE, 'steps.json')))


# ---- text of numbers
def q(x):
    return '(%d)' % x if x < 0 else str(x)


def form(x):
    """a real Taylor form in two parameters: c, l0 l1, q00 q01 q11, e"""
    v = [q(y) for y in x]
    return '(⟨%s, fun t => if t = 0 then %s else if t = 1 then %s else 0, fun s t => if s = 0 ∧ t = 0 then %s else if s = 0 ∧ t = 1 then %s else if s = 1 ∧ t = 1 then %s else 0, %d⟩ : TM)' % (*v[:6], x[6])


def outs_lines(leaves):
    r = ['noncomputable def outsL : List (List (Nat × CTM)) := [']
    for i, l in enumerate(leaves):
        for k, (s, re_, im) in enumerate(l):
            r.append(('  [' if k == 0 else '   ') + '(%d, (%s,' % (s, form(re_)))
            r.append('     %s))' % form(im) + (',' if k < len(l) - 1 else ']' + (',' if i < len(leaves) - 1 else ']')))
    return r


def record_lines(r):
    pc, h, P, rR, rI, order = r
    order = DEGREE if order else range(6)
    row = lambda v: ' '.join('if j = %d then %s else' % (k, q(x)) for k, x in enumerate(v)) + ' 0'
    return ['noncomputable def dP : RG.Eng.PCert where',
            '  pc := fun t => if t = 0 then %s else %s' % (q(pc[0]), q(pc[1])),
            '  h := fun t => if t = 0 then %s else %s' % (q(h[0]), q(h[1])),
            '  P := fun a => ' + ' '.join('if a = %d then [%s] else' % (k, ', '.join('(%d, %d, %s)' % (*MONO[i], q(c[i])) for i in order if c[i] is not None)) for k, c in enumerate(P)) + ' []',
            '  rR := fun j => ' + row(rR), '  rI := fun j => ' + row(rI)]


def record_line(r):
    return '|'.join([' '.join(map(str, r[0])), ' '.join(map(str, r[1])), ','.join(' '.join('-' if x is None else str(x) for x in c) for c in r[2]), ' '.join(map(str, r[3])), ' '.join(map(str, r[4]))] + ['by degree'] * r[5])


def read_record(s):
    a = s.split('|')
    v = lambda x: [int(y) for y in x.split(' ')]
    return v(a[0]), v(a[1]), [[None if y == '-' else int(y) for y in c.split(' ')] for c in a[2].split(',')], v(a[3]), v(a[4]), len(a) > 5


# ---- trees and boxes
def tree(s):
    t = re.findall(r'\(|\)|[\w.]+', s)

    def at(i):
        if t[i] == '(':
            d = int(t[i + 2])
            a, i = at(i + 3)
            b, i = at(i)
            return (d, a, b), i + 1
        return None, i + 1
    return at(0)[0]


def leaves(t, box):
    if t is None:
        return [box]
    d, a, b = t
    c, h = box
    n = h[d] // 2
    put = lambda v, x: v[:d] + [x] + v[d + 1:]
    return leaves(a, (put(c, c[d] - h[d] + n), put(h, n))) + leaves(b, (put(c, c[d] + n), put(h, h[d] - n)))


# ---- the first calculation
def operations(steps):
    """the steps (expressions) as single operations: step with number k puts its value at the place k"""
    ops, free = [], [0]

    def ex(e, z=None):
        o = e[0]
        if o == 'var':
            return e[1]
        if z is None:
            free[0] += 1
            z = 2000 + free[0]
        if o == 'cst':
            ops.append('k %d 0 0 %d %d' % (z, int(e[1]) * S if len(e) == 2 else int(e[1]), int(e[2]) if len(e) > 2 else 0))
        elif o in ('neg', 'conj'):
            ops.append('%s %d %d 0' % ('n' if o == 'neg' else 'j', z, ex(e[1])))
        else:
            a = ex(e[1])
            b = ex(e[2])
            ops.append('%s %d %d %d' % ({'add': '+', 'sub': '-', 'mul': '*'}[o], z, a, b))
        return z
    for k, kind, x in steps:
        free[0] = 0
        if kind == 'ce':
            ex(x, k)
        else:
            ops.append('I %d %d 0' % (k, x))
    return ops


class Forms:
    """a running copy of taylor.c"""

    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.known = {}

    def ask(self, s):
        self.p.stdin.write(s.encode())
        self.p.stdin.flush()
        return self.p.stdout.readline().decode().strip()

    def program(self, name, chart):
        """in the second chart the unknowns 1, 2, 5 are 1 / z1, z2 / z1, z5 / z1"""
        k = name, chart
        if k not in self.known:
            ops = (['i 3 3 0', '* 4 4 3', '* 7 7 3'] if chart else []) + operations(STEPS[name])
            self.known[k] = len(self.known)
            if self.ask('PROG %d %d\n%s\n' % (self.known[k], len(ops), '\n'.join(ops))) != 'OK':
                raise ValueError('program')
        return self.known[k]

    def leaf(self, prog, rec, sc, box, turned):
        """[value, re, im] with re, im = c, l0 l1, q00 q01 q11, e for the 16 values over one leaf"""
        pc, h, P, rR, rI, _ = rec
        c, w = box
        o = c[0] - pc[0], c[1] - pc[1]
        slack = 2 + h[0] // S + 1 + h[1] // S + 1

        def moved(p, r):
            c0, l1, q11, l0, q01, q00 = [x or 0 for x in p]
            return (c0 + (l0 * o[0] + l1 * o[1]) // S + (q00 * o[0] * o[0] + q01 * o[0] * o[1] + q11 * o[1] * o[1]) // (S * S),
                    l0 + (2 * q00 * o[0] + q01 * o[1]) // S, l1 + (q01 * o[0] + 2 * q11 * o[1]) // S, 0, q00, q01, 0, q11, 0, 0, r + slack)
        z = (0,) * 11
        v = [(0, (c[0] - c[1], S, -S) + (0,) * 8, z), (1, (c[0] + c[1], S, S) + (0,) * 8, z)] if turned else [(0, (c[0], S) + (0,) * 9, z), (1, (c[1], 0, S) + (0,) * 8, z)]
        v += [(2 + j, moved(P[j], rR[j]), moved(P[6 + j], rI[j])) for j in range(6)]
        v += [(k, z, z) for k in range(8, 21)] + [(k, (x,) + (0,) * 10, z) for k, x in zip((21, 22, 23), sc)]
        if self.ask('RUN %d 2 %d %d 0 %d\n%s\n' % (prog, w[0], w[1], len(v), '\n'.join('%d %s %s' % (k, ' '.join(map(str, a)), ' '.join(map(str, b))) for k, a, b in v))) != 'OK':
            raise ValueError('no enclosure')
        x = [int(y) for y in self.ask('GET %d %s\n' % (len(OUTS), ' '.join(map(str, OUTS)))).split(' ')]
        cut = lambda a: [a[0], a[1], a[2], a[4], a[5], a[7], a[10] + 1024]
        return [(k, cut(x[22 * i:22 * i + 11]), cut(x[22 * i + 11:22 * i + 22])) for i, k in enumerate(OUTS)]


# ---- Taylor forms in three parameters, here in Python: c l0 l1 l2 q00 q01 q02 q11 q12 q22 e
def up(x, d):
    return -(-x // d)


ZERO = (0,) * 11
UNIT = ((S,) + (0,) * 10, ZERO)


class Box:
    """half widths of the parameters"""

    def __init__(self, a, b, c):
        self.h = h = (a, b, c)
        self.slack = 1 + sum(up(x, S) + 1 for x in h) + sum(up(h[i] * h[j], S * S) + 1 for i in range(3) for j in range(i + 1))

    def lin(self, a):
        h = self.h
        return up(abs(a[1]) * h[0] + abs(a[2]) * h[1] + abs(a[3]) * h[2], S)

    def quad(self, a):
        x, y, z = self.h
        return up(abs(a[4]) * x * x + (abs(a[5]) * x + abs(a[7]) * y) * y + (abs(a[6]) * x + abs(a[8]) * y + abs(a[9]) * z) * z, S * S)

    def dev(self, a):
        return self.lin(a) + self.quad(a) + a[10]

    def mag(self, a):
        return abs(a[0]) + self.dev(a)

    def cmag(self, z):
        return self.mag(z[0]) + self.mag(z[1])

    def tmul(self, a, b):
        A, a0, a1, a2, a3, a4, a5, a6, a7, a8, ae = a
        B, b0, b1, b2, b3, b4, b5, b6, b7, b8, be = b
        la, lb, qa, qb = self.lin(a), self.lin(b), self.quad(a), self.quad(b)
        return (A * B >> 80, A * b0 + B * a0 >> 80, A * b1 + B * a1 >> 80, A * b2 + B * a2 >> 80, A * b3 + B * a3 + a0 * b0 >> 80, A * b4 + B * a4 + a0 * b1 + a1 * b0 >> 80,
                A * b5 + B * a5 + a0 * b2 + a2 * b0 >> 80, A * b6 + B * a6 + a1 * b1 >> 80, A * b7 + B * a7 + a1 * b2 + a2 * b1 >> 80, A * b8 + B * a8 + a2 * b2 >> 80,
                up(abs(A) * be + abs(B) * ae + (la + qa + ae) * (lb + qb + be) - la * lb, S) + self.slack)

    def mul(self, z, w):
        return tsub(self.tmul(z[0], w[0]), self.tmul(z[1], w[1])), tadd(self.tmul(z[0], w[1]), self.tmul(z[1], w[0]))


def tadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def tsub(a, b):
    return tuple(x - y for x, y in zip(a[:10], b[:10])) + (a[10] + b[10],)


def csub(z, w):
    return tsub(z[0], w[0]), tsub(z[1], w[1])


def with_e(a, e):
    return a[:10] + (e,)


def quotient(p, N, M):
    """(K, g): K encloses N / M, g is near to 1 / M; or None"""
    cm = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    ad = lambda *v: (sum(x[0] for x in v), sum(x[1] for x in v))
    mu = lambda k, x: (k * x[0], k * x[1])
    part = lambda z: [(z[0][i], z[1][i]) for i in (0, 1, 2, 4, 5, 7)]
    m, n = part(M), part(N)
    d = m[0][0] ** 2 + m[0][1] ** 2
    if d == 0:
        return None
    b = m[0][0], -m[0][1]
    u = [cm(x, b) for x in m]                                   # over d
    v = [(d * d, 0), mu(-d, u[1]), mu(-d, u[2]), ad(cm(u[1], u[1]), mu(-d, u[3])), ad(mu(2, cm(u[1], u[2])), mu(-d, u[4])), ad(cm(u[2], u[2]), mu(-d, u[5]))]     # over d^2: 1 / (1 + u1 x + ..)
    w = [cm(n[0], v[0]), ad(cm(n[0], v[1]), cm(n[1], v[0])), ad(cm(n[0], v[2]), cm(n[2], v[0])), ad(cm(n[0], v[3]), cm(n[3], v[0]), cm(n[1], v[1])),
         ad(cm(n[0], v[4]), cm(n[4], v[0]), cm(n[1], v[2]), cm(n[2], v[1])), ad(cm(n[0], v[5]), cm(n[5], v[0]), cm(n[2], v[2]))]
    D = d ** 3
    near = lambda x: (2 * x + D) // (2 * D)
    six = lambda x, k, f: (near(f * x[0][k]), near(f * x[1][k]), near(f * x[2][k]), 0, near(f * x[3][k]), near(f * x[4][k]), 0, near(f * x[5][k]), 0, 0, 0)
    K = [cm(x, b) for x in w]
    g = [cm(x, b) for x in v]
    K0, gT = (six(K, 0, S), six(K, 1, S)), (six(g, 0, S * S), six(g, 1, S * S))
    e = p.cmag(csub(p.mul(gT, M), UNIT))
    if 2 * e > S:
        return None
    R = p.mul(csub(p.mul(K0, M), N), gT)
    f = up(2 * p.cmag(R) * e, S)
    return (with_e(K0[0], p.mag(R[0]) + f), with_e(K0[1], p.mag(R[1]) + f)), gT


def lift(leaf):
    """the enclosures of a leaf as forms in three parameters, by value"""
    f = lambda a: (a[0], a[1], a[2], 0, a[3], a[4], 0, a[5], 0, 0, a[6])
    return {k: (f(a), f(b)) for k, a, b in leaf}


def cube(p, z):
    return p.mul(z, p.mul(z, z))


def first(h, G):
    """the numbers of a kept leaf: (h0, h1, A, B, K), g"""
    p = Box(h[0], h[1], 0)
    t = csub(UNIT, cube(p, G[2]))
    m = p.mul(G[54], G[54])
    t = cube(p, t)
    r = quotient(p, cube(p, G[86]), p.mul(p.mul(m, m), p.mul(t, t)))
    if r is None:
        raise ValueError('no quotient')
    return (h[0], h[1], G[91], G[92], r[0]), r[1]


# ---- the second kind of leaf: exact fractions
def root(y, n):
    """the n-th root of the whole number y >= 0, rounded down"""
    if y < 2:
        return y
    x = 1 << (y.bit_length() + n - 1) // n
    while True:
        z = ((n - 1) * x + y // x ** (n - 1)) // n
        if z >= x:
            break
        x = z
    while x ** n > y:
        x -= 1
    while (x + 1) ** n <= y:
        x += 1
    return x


def place(x):
    """the whole number k with 2^k <= x < 2^(k + 1), x > 0"""
    k = x.numerator.bit_length() - x.denominator.bit_length()
    return k if x >= Fraction(2) ** k else k - 1


def root_up(x, n):
    """the n-th root of x, rounded up to 41 binary places from its first one"""
    if x <= 0:
        return Fraction(0)
    k = 40 - place(x) // n
    y = x * Fraction(2) ** (n * k)
    y = up(y.numerator, y.denominator)
    m = root(y, n)
    return Fraction(m + (m ** n < y)) / Fraction(2) ** k


def cell(kM, aM, bM, L, mI, a, b, zeta):
    """the numbers of both cases on [a, b], or None"""
    A, B = a * a, b * b

    def rest(ca, hb):
        W = kM * hb ** 3 * (aM * ca + bM) ** 3
        w = max(root_up(2 * ca, 1), root_up(2 * W * (1 + B) ** 3, 4))
        x = root_up(B ** 3 * (w + ca) * W / (1 + B) ** 3, 3)
        return (w, x), (L + 2 * x) ** 3 - (L + x) ** 3 < mI and 2 * ca <= w and 2 * W * (1 + B) ** 3 <= w ** 4 and B ** 3 * (w + ca) * W <= x ** 3 * (1 + B) ** 3
    ca = root_up((1 + B) ** 6 / A ** 3, 2)
    hb = root_up(max(Fraction(0), B * (1 - A ** 2), B * (B ** 2 - 1)) / ((1 + A ** 3) * (1 + A) ** 2), 1)
    r, ok = rest(ca, hb)
    c = (a, b, ca, hb) + r
    if zeta:
        return c + (Fraction(0),) * 4 if ok else None
    if not 0 < 1 - B + A ** 2:
        return None
    ca = root_up(((1 + B) ** 2 * (1 - A + B ** 2)) ** 3 / A ** 6, 4)
    hb = root_up(B ** 2 * (1 + B ** 2 + B ** 4) / ((1 + A ** 3) ** 2 * (1 + A) ** 2 * (1 - B + A ** 2)), 2)
    r, more = rest(ca, hb)
    return c + (ca, hb) + r if ok and more else None


def second(D, G, lo, hi, zeta):
    """the text of K<j>: the numbers of the second kind of leaf"""
    p = Box(D[0], D[1], 0)
    m2 = p.mul(G[54], G[54])
    r = quotient(p, cube(p, G[93]), p.mul(p.mul(m2, m2), G[54]))
    if r is None:
        raise ValueError('no quotient')
    U, g = r
    sg = U[1][0] > 0
    a = U[1] if sg else tuple(-x for x in U[1][:10]) + (U[1][10],)
    mI = a[0] - p.dev(a)
    L = root_up(Fraction(p.mag(U[0]) ** 2 + p.mag(U[1]) ** 2, S * S), 6)
    kM, aM, bM = (Fraction(p.cmag(z), S) for z in (D[4], D[2], D[3]))
    out, a, end = [], lo >> 56, up(hi, 1 << 56)                 # ends in units of 2^-24
    while True:
        b = end
        while True:
            c = cell(kM, aM, bM, L, Fraction(mI, S), Fraction(a, 1 << 24), Fraction(b, 1 << 24), zeta)
            if c is not None:
                break
            if b - a < 3:
                raise ValueError('no cells')
            b = a + (b - a + 1 >> 1)
        out.append(c)
        if b << 56 >= hi:
            break
        a = b
    f = lambda x: '(%d / %d : ℚ)' % (x.numerator, x.denominator)
    return '⟨%d, %s, %s, %s, %d, %s, [%s]⟩' % (p.slack, pair(U), pair(g), 'true' if sg else 'false', mI, f(L), ', '.join('⟨%s⟩' % ', '.join(map(f, c)) for c in out))


# ---- text of the leaves
def pair(z):
    s = lambda x: '⟨%d, 0⟩' % x if x > 0 else '⟨0, %d⟩' % -x if x < 0 else 'zz'
    return '(%s, %s)' % tuple('⟨%s, %d⟩' % (', '.join(map(s, a[:10])), a[10]) for a in z)


TRUE = 'false', 'true'


class Row:
    """what is known of the row that is being read or written"""

    def __init__(self):
        self.rec = self.sc = self.box = self.t1 = self.keep = self.ns = None
        self.outs, self.made = [], {}

    def see(self, l):
        """takes the small definitions out of a line of text"""
        if l.startswith('noncomputable def sc : '):
            self.sc = [int(x) for x in re.search(r':= \((.*)\)$', l).group(1).split(', ')]
        elif l.startswith('noncomputable def B0 : BoxL := (['):
            a = re.findall(r'\[([^\]]*)\]', l)
            self.box = tuple([int(x) for x in v.replace('(', '').replace(')', '').split(', ')] for v in a)
        elif l.startswith('noncomputable def t1 : Tr := '):
            self.t1 = l.split(' := ', 1)[1]
        elif l.startswith('def keep : List Nat := ['):
            self.keep = [int(x) for x in l.split('[', 1)[1][:-1].split(', ')] if l[-2] != '[' else []
            self.made = {}
        elif l.startswith('namespace ') and l.endswith('K'):
            self.ns = l[10:]

    def outs_text(self, program, chart, sign, forms):
        pc, h, P, rR, rI, _ = self.rec
        rec = pc, h, [[x if x is None or not sign or k % 6 < 3 else -x for x in c] for k, c in enumerate(P)], rR, rI, 0
        self.boxes = leaves(tree(self.t1), self.box)
        n = forms.program(program, chart & 1)
        self.outs = [forms.leaf(n, rec, self.sc, b, chart & 2) for b in self.boxes]
        self.made = {}
        return outs_lines(self.outs)

    def numbers(self, j):
        if j not in self.made:
            i = self.keep[j]
            G = lift(self.outs[i])
            self.made[j] = first(self.boxes[i][1], G) + (G,)
        return self.made[j]

    def slab(self):
        return self.box[0][2] - self.box[1][2], self.box[0][2] + self.box[1][2]

    def leaf_text(self, j):
        D = self.numbers(j)[0]
        return 'noncomputable def L%d : LD := ⟨%d, %d, %s, %s, %s⟩' % (j, D[0], D[1], pair(D[2]), pair(D[3]), pair(D[4]))

    def right_text(self, j):
        D, g, _ = self.numbers(j)
        return 'theorem lo%d : LeafOK (%s.b1 %d) (%s.outs %d) L%d := chkLeaf_sound (hq := %d) (g := %s) (by decide +kernel)' % (j, self.ns, j, self.ns, j, j, Box(D[0], D[1], 0).slack, pair(g))

    def case_text(self, j, abc, cells):
        D = self.numbers(j)[0]
        c = [tuple(map(int, x.split(':'))) for x in cells]
        pr = 'List.forall_mem_nil _'
        for l, m in reversed(c):
            pr = 'List.forall_mem_cons.2 ⟨LK1EF.Tab.ok%d_%d, %s⟩' % (l, m, pr)
        return 'theorem c%d_%s : CaseOK L%d %s %s %s %d %d := caseOK_of _ _ _ _ _ _ [%s] (by decide +kernel) (%s)' % (
            j, abc, j, *(TRUE[int(x)] for x in abc), *self.slab(), ', '.join('(LK1EF.Tab.e%d_%d, %d)' % (l, m, Box(D[0], D[1], 1 << 79 - l).slack) for l, m in c), pr)

    def second_text(self, j, zeta):
        D, _, G = self.numbers(j)
        return 'noncomputable def K%d : Z1KL.KP := %s' % (j, second(D, G, *self.slab(), zeta))


def decode(stored, forms):
    out, r = [], Row()
    for l in stored.split('\n'):
        z = l[:1]
        if z == '\x06':
            r = Row()
            r.rec = read_record(l[1:])
            out += record_lines(r.rec)
        elif z == '\x01':
            p, chart, sign = l[1:].split(' ')
            out += r.outs_text(p, int(chart), int(sign), forms)
        elif z == '\x02':
            out.append(r.leaf_text(int(l[1:])))
        elif z == '\x03':
            out.append(r.right_text(int(l[1:])))
        elif z == '\x04':
            j, abc, *cells = l[1:].split(' ')
            out.append(r.case_text(int(j), abc, cells))
        elif z == '\x05':
            j, zeta = l[1:].split(' ')
            out.append(r.second_text(int(j), int(zeta)))
        else:
            r.see(l)
            out.append(l)
    return '\n'.join(out)


# ---- the way back: how the tables were made from the texts
def encode(text, forms):
    """(short form, what stays as it is and why)"""
    L, out, stay, r, k = text.split('\n'), [], [], Row(), 0
    while k < len(L):
        l = L[k]
        try:
            if l == 'noncomputable def dP : RG.Eng.PCert where':
                n = lambda x: [int(y) for y in re.findall(r'(?:then|else) \(?(-?\d+)', x)]
                P = [{(int(a), int(b)): int(x) for a, b, x in re.findall(r'\((\d+), (\d+), \(?(-?\d+)\)?\)', c)} for c in re.findall(r'then \[(.*?)\]', L[k + 3])]
                rec = n(L[k + 1]), n(L[k + 2]), [[m.get(x) for x in MONO] for m in P], n(L[k + 4])[:6], n(L[k + 5])[:6], '(1, 0, ' in L[k + 3] and L[k + 3].index('(1, 0, ') < L[k + 3].index('(0, 1, ')
                r = Row()
                r.rec = rec
                if record_lines(rec) != L[k:k + 6]:
                    raise ValueError('record')
                out.append('\x06' + record_line(rec))
                k += 6
                continue
            if l == 'noncomputable def outsL : List (List (Nat × CTM)) := [':
                n = next(i for i in range(k, len(L)) if L[i].startswith('theorem s1_0 : '))
                m = re.match(r'theorem s1_0 : (Rcp2\.stage1P2|MPBR\.StageR\.stage1P2R) (true|false) \(RCF2\.EP\.dS dP (true|false)\) 2 ', L[n])
                a = L[n + 1].split('.ps ')[0].strip(), TRUE.index(m.group(2)) + 2 * m.group(1).endswith('R'), TRUE.index(m.group(3))
                new = r.outs_text(*a, forms)
                if new != L[k:k + len(new)]:
                    x = next((i for i, (p, q_) in enumerate(zip(new, L[k:])) if p != q_), -1)
                    raise ValueError('outsL at line %d: %s <> %s' % (x, new[x][:160], L[k + x][:160]))
                out.append('\x01%s %d %d' % a)
                k += len(new)
                continue
            m = re.match(r'noncomputable def (L|K)(\d+) : (LD|Z1KL\.KP) := |theorem lo(\d+) : LeafOK |theorem c(\d+)_([01]{3}) : CaseOK ', l)
            if m:
                g = m.groups()
                if g[0] == 'L':
                    new, mark = r.leaf_text(int(g[1])), '\x02' + g[1]
                elif g[0] == 'K':
                    zeta = int(' true = true := by decide +kernel' in L[k + 1])
                    new, mark = r.second_text(int(g[1]), zeta), '\x05%s %d' % (g[1], zeta)
                elif g[3]:
                    new, mark = r.right_text(int(g[3])), '\x03' + g[3]
                else:
                    c = ['%s:%s' % x for x in re.findall(r'\(LK1EF\.Tab\.e(\d+)_(\d+), \d+\)', l)]
                    new, mark = r.case_text(int(g[4]), g[5], c), ' '.join(['\x04' + g[4], g[5]] + c)
                if new != l:
                    raise ValueError('%s <> %s' % (new[:200], l[:200]))
                out.append(mark)
                k += 1
                continue
        except (ValueError, IndexError, KeyError, TypeError, AttributeError, ZeroDivisionError) as e:
            stay.append('%s: %r' % (l[:40], str(e)[:360]))
        r.see(l)
        out.append(l)
        k += 1
    return '\n'.join(out), stay
