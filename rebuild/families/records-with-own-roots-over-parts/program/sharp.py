"""Records with a root of their own: a box or a part of it, the root tube and the tubes above it found there, with the sharper test of sharp.c.

The root is followed with another pair of equations for (u2, u3) than in records.py (OTHER: the first one a polynomial of degree 4 in u2 alone, the
second one linear in u3). The start values are carried in 384 steps, first to the middle of the whole box, then to the middle of the part."""
import ctypes
import re
from fractions import Fraction as Fr

import numpy as np

import children
import exact
import records
from exact import K, ONE

HALF = ONE // 2
# operands are counted backwards; 'times' k x = k times node x, a whole number
OTHER = ([('cst', ONE, 0), ('cst', HALF, 0), ('cst', HALF // 2, 0), ('cst', 0, 0), ('cst', 0, ONE), ('pv', 0), ('pv', 1), ('pv', 2), ('mul', 3, 3), ('sub', 9, 1),
         ('mul', 4, 2), ('add', 11, 1), ('mul', 3, 1), ('sub', 13, 3), ('mul', 5, 1), ('mul', 8, 7), ('sub', 16, 1), ('mul', 16, 5), ('mul', 17, 4),
         ('add', 15, 3), ('sub', 4, 16), ('fv', 0), ('fv', 1), ('mul', 4, 4), ('mul', 15, 15), ('mul', 16, 1), ('mul', 25, 1), ('mul', 20, 12),
         ('times', 2, 21), ('sub', 2, 1), ('times', 2, 30), ('times', 6, 23), ('mul', 24, 1), ('mul', 27, 1), ('mul', 28, 1), ('add', 5, 1),
         ('mul', 7, 1), ('times', 4, 33), ('mul', 22, 1), ('mul', 33, 1), ('times', 3, 40), ('mul', 33, 33), ('mul', 36, 1), ('mul', 37, 1),
         ('add', 4, 1), ('mul', 6, 1), ('add', 10, 1), ('mul', 21, 1), ('mul', 36, 25), ('mul', 37, 1), ('mul', 29, 29), ('mul', 1, 1),
         ('mul', 3, 1), ('times', 4, 30), ('mul', 46, 1), ('mul', 43, 1), ('mul', 35, 6), ('mul', 2, 1), ('add', 6, 1), ('mul', 51, 5),
         ('add', 13, 1), ('mul', 11, 1), ('add', 4, 1), ('times', 2, 40), ('mul', 52, 1), ('mul', 53, 1), ('mul', 45, 1), ('add', 5, 1),
         ('mul', 60, 5), ('mul', 57, 1), ('add', 3, 1), ('times', 2, 63), ('mul', 53, 1), ('mul', 61, 54), ('mul', 53, 1), ('add', 3, 1),
         ('mul', 62, 56), ('mul', 55, 1), ('add', 3, 1)], [70, 78])


LIB = []


def load(path):
    LIB.append(ctypes.CDLL(path))


def without_times(prog, outs):
    """the same program with sums x + x .. in place of whole multiples: the same whole numbers, and the same double numbers"""
    new, at = [], []

    def put(op, *nodes):
        new.append((op,) + tuple(len(new) - x for x in nodes))
        return len(new) - 1

    for i, t in enumerate(prog):
        if t[0] == 'times':
            x = at[i - t[2]]
            two = put('add', x, x)
            if t[1] == 2:
                at.append(two)
            elif t[1] == 4:
                at.append(put('add', two, two))
            else:
                three = put('add', two, x)
                at.append(three if t[1] == 3 else put('add', three, three))
        elif t[0] in ('mul', 'add', 'sub'):
            at.append(put(t[0], *(at[i - x] for x in t[1:])))
        else:
            new.append(t)
            at.append(len(new) - 1)
    return new, [at[k] for k in outs]


PLAIN = without_times(*OTHER)


def other_rows(g):
    v = []
    for t in PLAIN[0]:
        v.append(g.put(*t) if t[0] in ('fv', 'pv', 'cst') else getattr(g, t[0])(v[-t[1]], v[-t[2]]))
    return [v[k] for k in PLAIN[1]]


class Test(exact.Test):
    form = 2            # the bound of the residual: 1, 2 and 3 as in sharp.c (degree 10), 0 as in exact.c (degree 6)
    first = None        # form 3 keeps the bound found with the first inverse when a second one, of higher degree, is tried

    def radii(self, cen, Y, pins, most=12):
        if not self.form:
            return super().radii(cen, Y, pins, most)
        rad, inverse = (ctypes.c_uint64 * (2 * self.n))(), b''.join(exact.model(p) for row in Y for p in row)
        if self.form != 3 or not self.first:
            self.first = inverse
        ok = LIB[0].sharp_radii(self.form, *self.args, b''.join(map(exact.model, cen)), inverse, self.first, b''.join(pins), len(pins), most, rad)
        return [rad[2 * i] + (rad[2 * i + 1] << 64) for i in range(self.n)] if ok else None


SYSTEMS = {}


def five(rexp, cexp):
    if (rexp, cexp) not in SYSTEMS:
        prog = [records.scale({'c': cexp, 'r': rexp}[t[0]][t[1]]) if t[0] in ('c', 'r') else t for t in records.FIVE[0]]
        SYSTEMS[rexp, cexp] = records.five(rexp, cexp)[0], Test(5, prog, records.FIVE[1])
    return SYSTEMS[rexp, cexp]


def carried_far(state, target, which=None):
    """the start values in 384 steps at the target; which = only these rows of them (every solution is followed for itself)"""
    if which is not None:
        state = state[:3] + (state[3][which],)
    return children.carry(state, target, 384)[0]


def tube(system, test, form, z, pv, pins, degrees=(2, 6)):
    test.form, test.first = form, None
    return next(filter(None, (records.tube(system, test, z, pv, pins, d) for d in degrees)), None)


def own_record(cell, state, which, root_form, forms):
    """root tube and tubes of the solutions `which` over the box `cell`; state = their start values in its middle; forms = form of the bound for each tube"""
    if 'root' not in SYSTEMS:
        SYSTEMS['root'] = records.System(2, other_rows), Test(2, *PLAIN)
    system, test = SYSTEMS['root']
    plain = records.equations()[2]
    _, u2, u3, Z = state
    path = records.track(system, (u2, u3), lambda i, sv: cell.pv(sv))
    root = tube(system, test, root_form, path[-1], cell.pv(1.0), cell.pins, (2,))
    if not root:
        raise SystemExit('no tube around the root')
    pins = cell.pins + [exact.model(c, r) for c, r in zip(root[0], root[1])]
    point, out = [np.array([complex(v)]) for v in cell.centre + (u2, u3)], []
    for idx, form, z in zip(which, forms, Z):
        z = [complex(v) for v in z]
        J = plain.matrix([np.array([v]) for v in z], point)
        rexp, cexp = records.balance(np.array([[complex(np.ravel(J[i][j])[0]) for j in range(5)] for i in range(5)]))
        system5, test5 = five(rexp, cexp)
        zt = records.track(system5, [z[j] / 2.0 ** cexp[j] for j in range(5)], lambda i, sv: cell.pv(sv) + path[i])[-1]
        pv = cell.pv(1.0) + path[-1]
        t = tube(system5, test5, form, zt, pv, pins)
        if not t:
            raise SystemExit('no tube around solution %d' % idx)
        out.append((idx, rexp, cexp) + t)
    return root, out


def product(a, b):
    out = ctypes.create_string_buffer(len(a))
    LIB[0].product(a, b, out)
    v = [int.from_bytes(out.raw[16 * i:16 * i + 16], 'little', signed=True) for i in range(2 * len(K))]
    return v[:len(K)], v[len(K):]


def reciprocal(cen, rad):
    """a polynomial close to 1 / u^2 for the tube (cen, rad) of u: eight Newton steps in whole numbers"""
    P = product(exact.model(cen, rad), exact.model(cen, rad))
    c = 1 / (complex(P[0][0], P[1][0]) / ONE)
    zero = [0] * (len(K) - 1)
    r = [round(c.real * ONE)] + zero, [round(c.imag * ONE)] + zero
    for _ in range(8):
        q = product(exact.model(P), exact.model(r))
        rest = [2 * ONE - q[0][0]] + [-x for x in q[0][1:]], [-x for x in q[1]]
        r = product(exact.model(r), exact.model(rest))
    return r


# ---- the text ----
PART = re.compile(r'^namespace \S+\.k(\d+)_(\d+)_(\d+)_(\d+)\S*\n(.*?)^end \S+$', re.M | re.S)


def numbers(v):
    return '[%s]' % ', '.join(hex(x) if x > 10 ** 9 else str(x) for x in v)


def pieces(polynomials):
    return [records.packed(p) for c in polynomials for p in c]


def tube_numbers(t):
    _, rexp, cexp, cen, rad, Y = t
    v = [e + 60 for e in rexp + cexp] + pieces(cen) + rad + pieces([c for row in Y for c in row])
    for c, r in zip(cen, rad):
        a, b, q = exact.disc(c, r)
        v += [2 * a if a >= 0 else -2 * a - 1, 2 * b if b >= 0 else -2 * b - 1, q]
    return v


def listed(pattern, block):
    return [int(x.strip('()')) for x in re.search(pattern, block, re.M)[1].split(', ')]


def whole_box(bx, k, idx):
    """corners of the box of which bx is the part idx after k cuts"""
    out = []
    for c, r, i in zip(bx[::2], bx[1::2], idx):
        low = Fr(c - r - 2 * r * i, ONE)
        out.append((low, low + Fr(2 * r << k, ONE)))
    (s0, s1), a, t = out
    return ((s0 + s1) / 2, (s1 - s0) / 2) + a + t


def text(frame, first, number):
    """the frame with the numbers put in at @rl2 (root), @c3 (one line for each solution; the digit = form of the bound) and @sdl (two reciprocals);
    first = middle of the first box of the list, or None when the start values are found in the middle of the box itself"""
    parts = [(m, [int(x) for x in m.groups()[:4]]) for m in PART.finditer(frame)]
    corners = whole_box(listed(r'^noncomputable def bx : List Int := \[(.*)\]$', parts[0][0][5]), parts[0][1][0], parts[0][1][1:])
    middle = records.Box(*corners).centre
    wanted = [listed(r'^/-- classes \[(.*)\] -/$', m[5]) for m, _ in parts]
    every = sorted(set(sum(wanted, [])))
    state = carried_far(children.begin(first or middle, number), middle, every)
    out, at = [], 0
    for (m, (k, *idx)), which in zip(parts, wanted):
        cell, rows = children.part_of(corners, k, idx), [every.index(x) for x in which]
        near = carried_far(state, cell.centre, rows) if k else state[:3] + (state[3][rows],)
        root, tubes = own_record(cell, near, which, int(re.search(r'^@rl(\d)$', m[5], re.M)[1]), [int(x) for x in re.findall(r'^@c(\d)$', m[5], re.M)])
        lines = iter(['noncomputable def c%d : List Nat := %s' % (i, numbers(tube_numbers(t))) for i, t in enumerate(tubes)])
        put = {'rl': lambda: 'noncomputable def rl : List Nat := ' + numbers(pieces(root[0]) + root[1] + pieces([c for row in root[2] for c in row])),
               'c': lambda: next(lines),
               'sdl': lambda: 'def sdl : List Nat := ' + numbers(pieces([reciprocal(c, r) for c, r in zip(root[0], root[1])]))}
        out += [frame[at:m.start(5)], re.sub(r'^@(rl|c|sdl)\d?$', lambda x: put[x[1]](), m[5], flags=re.M)]
        at = m.end(5)
    return ''.join(out) + frame[at:]
