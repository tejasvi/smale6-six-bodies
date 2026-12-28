#!/usr/bin/env python3
"""records.py: a stored solution (RG.Eng.PCert) without its twelve polynomials, and back.
In a stored text  \\x04 K T S W seed | differences \\x04  stands for the twelve lists of terms.  K = 0 or 1: plain or huge form of the equations; T = 1: the parameters are half
the sum and half the difference of r2 and r3; S: which terms in which order (SHAPES); W: how the numbers are written (WAYS); seed: twelve short decimal numbers near the solution,
or -1: the solution before this one in the same text, taken at the new middle.  Lists of three terms were made with derivatives in double precision: the differences are
the last places of these, in units of the last of 53 binary digits.  The middle of the box is the last  pc := ..  before the mark (in a line that begins with \\x01 the first
two numbers of the line).  roots.cpp computes the polynomials.
\x06 W A R =  \x06  stands for a matrix: W = Y: the inverse of the matrix of derivatives at the middle of a record, D: its derivatives along the two parameters, as 12 x 12 whole
numbers ((Re, -Im), (Im, Re), units 2^-80).  They were made in double precision; A = 1: on a processor with AVX-512, R = 1: with r2 and r3 rounded to doubles first; behind a
stroke / six numbers k: the rows of the equations had been multiplied by 2^k.  = means the
record that was computed last;  K T c0 c1 seed  in its place a record that stands in another text.
\x07 K T seed | way | constants | slopes \x07  stands in a certificate written out in one line (Cert) for its lists cR, cI and V: middles and slopes of the six unknowns.
way: B A R: the slopes were made in double precision, by the inverse as above; V A N: the same in one of the charts for a large d23 (roots.cpp), and the third unknown was put
together from the others in whole numbers (link);  -: the slopes stand here as differences of the last places, in units of the last of 53 binary digits or with an x before it in
units 2^-80.  constants: twelve signs, 0 = the solution rounded to units 2^-80, a = to units 2^-68, else the difference; nothing = as the way gives them."""
import re
import subprocess

SHAPES = [[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)], [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)], [(0, 0), (1, 0), (0, 1)]]
WAYS = {'a': '(%d, %d, (%s : Int))', 'b': '((%d : Nat), (%d : Nat), (%s : Int))'}
MIDDLE = re.compile(r'pc := [^\[]{0,40}\[\(\(?(-?\d+)\)? : Int\), \(\(?(-?\d+)\)? : Int\)\]')
LITERAL = re.compile('\x07([01])([01])([^\x07|]*)\\|([^\x07|]*)\\|([^\x07|]*)\\|([^\x07|]*)\x07')
FRONT = re.compile(r'fun t => \[\((-?\d+) : ℤ\), \((-?\d+) : ℤ\)\]\.getD t 0, fun t => \[\(-?\d+ : ℤ\), \(-?\d+ : ℤ\)\]\.getD t 0, $')
MATRIX = re.compile('\x06([YD])([01])([01])(/[0-9,]+)?([^\x06]*)\x06')
BOTH = re.compile('[\x04\x06\x07]')
MARK = re.compile('\x04([01])([01])([012])([ab.])([^\x04|]*)(?:\\|([^\x04]*))?\x04')


class Solver:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, line):
        self.p.stdin.write((line + '\n').encode())
        self.p.stdin.flush()
        r = self.p.stdout.readline().decode().rstrip('\n')
        return None if r[:2] == 'NO' or not r else [int(x) for x in r.split(' ')]


def unit(w):
    return 1 << max(0, abs(w).bit_length() - 53)


def short(w):
    """the whole number w in units of the last of its 53 binary digits"""
    u = unit(w)
    q = (abs(w) + (u >> 1)) // u
    return q if w >= 0 else -q


def terms(shape, c, dif=None):
    """the numbers of the twelve lists out of the 72 coefficients"""
    v = [c[6 * a + SHAPES[0].index(m)] for a in range(12) for m in SHAPES[shape]]
    if shape == 2:
        d = iter(dif)
        v = [w if k % 3 == 0 else (short(w) + next(d)) * unit(w) for k, w in enumerate(v)]
    return v


def lists(shape, way, v):
    T = SHAPES[shape]
    n = len(T)
    if way == '.':                                     # in the lines of numbers of leaves.py
        return ','.join(' '.join('%d %d %d' % (*T[k], v[n * a + k]) for k in range(n)) for a in range(12))
    f = WAYS[way]
    return '[' + ', '.join('[' + ', '.join(f % (*T[k], v[n * a + k]) for k in range(n)) + ']' for a in range(12)) + ']'


def matrix(which, v):
    """the text of the matrix (or of the two matrices) out of the answer to B"""
    out = []
    for k in ((0,) if which == 'Y' else (1, 2)):
        r, i = v[72 * k:72 * k + 36], v[72 * k + 36:72 * k + 72]
        rows = [r[6 * a:6 * a + 6] + [-x for x in i[6 * a:6 * a + 6]] for a in range(6)] + [i[6 * a:6 * a + 6] + r[6 * a:6 * a + 6] for a in range(6)]
        out.append('[' + ', '.join('[' + ', '.join('(%d : Int)' % x for x in row) + ']' for row in rows) + ']')
    return out[0] if which == 'Y' else '[' + ', '.join(out) + ']'


def times(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def near(x, d):
    q, r = divmod(x, d)
    return q + (2 * r >= d)


SC = 1 << 80


def product(a, b):
    """middle and the two slopes of a product, each as a pair of whole numbers in units 2^-80"""
    m = times(a[0], b[0])
    s = [[x + y for x, y in zip(times(a[0], b[t]), times(b[0], a[t]))] for t in (1, 2)]
    return [(near(m[0], SC), near(m[1], SC))] + [(near(x, SC), near(y, SC)) for x, y in s]


def link(p0, p1, a2, e, v):
    """the third unknown f = (V - p^2 e) / (r3^2 a^2) with p = 1 + r2 a, r2 = p0 - p1, r3 = p0 + p1: middle and slopes"""
    r2, r3 = [(p0 - p1, 0), (SC, 0), (-SC, 0)], [(p0 + p1, 0), (SC, 0), (SC, 0)]
    q = product(r2, a2)
    p = [(q[0][0] + SC, q[0][1]), q[1], q[2]]
    w = product(product(p, p), e)
    n = [(x[0] - y[0], x[1] - y[1]) for x, y in zip(v, w)]
    k = product(product(r3, r3), product(a2, a2))
    den = k[0][0] ** 2 + k[0][1] ** 2
    m = times(n[0], (k[0][0], -k[0][1]))
    out = [(near(m[0] * SC, den), near(m[1] * SC, den))]
    k2 = times(k[0], k[0])
    den = k2[0] ** 2 + k2[1] ** 2
    for t in (1, 2):
        x, y = times(n[t], k[0]), times(n[0], k[t])
        s = times((x[0] - y[0], x[1] - y[1]), (k2[0], -k2[1]))
        out.append((near(s[0] * SC, den), near(s[1] * SC, den)))
    return out


def numbers(solver, c, way, p0, p1):
    """twelve constants and 24 slopes as the way gives them"""
    con = [c[6 * a] for a in range(12)]
    if way == '-':
        return con, None
    a = solver.ask(way)
    if a is None:
        return None
    s = a[216:240] if way[0] == 'B' else a[:24]
    if way[0] == 'V':
        if way[2] in '234':
            con[5], con[11] = (con[5] + 2048 >> 12 << 12), (con[11] + 2048 >> 12 << 12)
        u = [[(con[j], con[j + 6]), (s[2 * j], s[12 + 2 * j]), (s[2 * j + 1], s[13 + 2 * j])] for j in range(3)]
        u[2][0] = a[24], a[25]
        f = link(p0, p1, *u)
        con[2], con[8] = f[0]
        s[4], s[16], s[5], s[17] = *f[1], *f[2]
    return con, s


def literal(solver, c, way, con, slo, p0, p1):
    """the lists cR, cI and V of a certificate"""
    m, v = numbers(solver, c, way, int(p0), int(p1))
    for a, d in enumerate(con.split(' ') if con else ()):
        w = c[6 * a]
        m[a] = w if d == '0' else (w + 2048 >> 12 << 12) if d == 'a' else w + int(d)
    if v is None:
        v, s = [], slo.split(' ')
        for a in range(12):
            for k, q in ((0, 3), (1, 1)):
                w, d = c[6 * a + q], s[2 * a + k]
                v.append(w + int(d[1:]) if d[0] == 'x' else (short(w) + int(d)) * unit(w))
    z = lambda x: ', '.join('(%d : ℤ)' % y for y in x)
    return 'fun j => [%s].getD j 0, fun j => [%s].getD j 0, fun a k => (([%s]' % (z(m[:6]), z(m[6:]), ', '.join('[%s]' % z(v[2 * a:2 * a + 2]) for a in range(12)))


def middle(text, at):
    b = text.rfind('\n', 0, at) + 1
    if text[b:b + 1] == '\x01':
        return tuple(text[b + 1:text.index('|', b)].split(' '))
    k = text.rfind('pc := ', 0, at)
    m = MIDDLE.match(text, k) if k >= 0 else None
    return m.groups() if m else None


def decode(stored, solver):
    if not BOTH.search(stored):
        return stored
    out, end, made = [], 0, None
    for b in BOTH.finditer(stored):
        if b.start() < end:
            continue
        m = {'\x04': MARK, '\x06': MATRIX, '\x07': LITERAL}[b[0]].match(stored, b.start())
        out.append(stored[end:m.start()])
        if b[0] == '\x04':
            c, made = solver.ask('%s %s %s %s %s' % (m[1], m[2], *middle(stored, m.start()), m[5])), None
            if c is None:
                raise ValueError('a record without a solution')
            out.append(lists(int(m[3]), m[4], terms(int(m[3]), c, [int(x) for x in m[6].split(' ')] if m[6] else None)))
        elif b[0] == '\x07':
            pc = FRONT.search(stored, stored.rfind('\n', 0, m.start()) + 1, m.start())
            c, made = solver.ask('%s %s %s %s %s' % (m[1], m[2], pc[1], pc[2], m[3])), None
            if c is None:
                raise ValueError('a certificate without a solution')
            out.append(literal(solver, c, m[4], m[5], m[6], pc[1], pc[2]))
        else:
            if m[5] != '=':
                made = None
                if solver.ask(m[5]) is None:
                    raise ValueError('a record without a solution')
            k = m[2] + m[3] + (m[4] or '')
            if made is None or made[0] != k:
                made = k, solver.ask('B' + k)
            out.append(matrix(m[1], made[1]))
        end = m.end()
    out.append(stored[end:])
    return ''.join(out)
