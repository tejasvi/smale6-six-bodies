#!/usr/bin/env python3
"""cells.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean
LIBRARIES = folder with newton.so (newton.c), exact6.so and exact10.so (exact.c with -DDEG=6 and -DDEG=10)

A box of three parameters (s, A, Tau) belongs to one of the roots (u2, u3) of two equations. It is cut in half k times in each direction; a cell is one
of the parts. An own-root record belongs to a cell: a tube around the root over the cell, found for this cell alone, and above it tubes around some of
the 120 solutions (x, y, h12, h13, h23) of five more equations: centres (polynomials of degree 6 or 10 in the parameters), radii, an approximate inverse
of the matrix of derivatives, and for each two tubes a number that says why they are disjoint. Which cells, which degree and which solutions stand in a
file is all that data/records.tsv.xz says; every other number is computed here.

The start values come from the middle of the box (start_values.py) and are carried by Newton steps to the middle of the cell. Centres and inverses are
found with double numbers: Newton steps from the middle of the cell out to n x n x n points with |z| = 1, then a discrete Fourier transform. The radii and
all tests are exact (exact.py)."""
import ctypes
import lzma
import math
import os
import re
import sys
from fractions import Fraction as Fr

import numpy as np

import equations as eq
import exact
from exact import ONE
from start_values import start_values

HERE = os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)
STEPS = np.linspace(0, 1, 33)
# the points exp(2 pi i k / 32), bit by bit; every second one for the smaller grid
CIRCLE = np.array([complex(*map(float.fromhex, w.split(','))) for w in """
    0x1.0000000000000p+0,0x0.0p+0 0x1.f6297cff75cb0p-1,0x1.8f8b83c69a60ap-3 0x1.d906bcf328d46p-1,0x1.87de2a6aea963p-2
    0x1.a9b66290ea1a3p-1,0x1.1c73b39ae68c8p-1 0x1.6a09e667f3bcdp-1,0x1.6a09e667f3bccp-1 0x1.1c73b39ae68c9p-1,0x1.a9b66290ea1a3p-1
    0x1.87de2a6aea964p-2,0x1.d906bcf328d46p-1 0x1.8f8b83c69a60dp-3,0x1.f6297cff75cb0p-1 0x1.1a62633145c07p-54,0x1.0000000000000p+0
    -0x1.8f8b83c69a608p-3,0x1.f6297cff75cb0p-1 -0x1.87de2a6aea962p-2,0x1.d906bcf328d46p-1 -0x1.1c73b39ae68c6p-1,0x1.a9b66290ea1a5p-1
    -0x1.6a09e667f3bccp-1,0x1.6a09e667f3bcdp-1 -0x1.a9b66290ea1a4p-1,0x1.1c73b39ae68c8p-1 -0x1.d906bcf328d46p-1,0x1.87de2a6aea965p-2
    -0x1.f6297cff75cb0p-1,0x1.8f8b83c69a617p-3 -0x1.0000000000000p+0,0x1.1a62633145c07p-53 -0x1.f6297cff75cb0p-1,-0x1.8f8b83c69a60ep-3
    -0x1.d906bcf328d47p-1,-0x1.87de2a6aea961p-2 -0x1.a9b66290ea1a5p-1,-0x1.1c73b39ae68c6p-1 -0x1.6a09e667f3bcep-1,-0x1.6a09e667f3bccp-1
    -0x1.1c73b39ae68c8p-1,-0x1.a9b66290ea1a3p-1 -0x1.87de2a6aea96dp-2,-0x1.d906bcf328d44p-1 -0x1.8f8b83c69a619p-3,-0x1.f6297cff75cafp-1
    -0x1.a79394c9e8a0ap-53,-0x1.0000000000000p+0 0x1.8f8b83c69a60cp-3,-0x1.f6297cff75cb0p-1 0x1.87de2a6aea967p-2,-0x1.d906bcf328d45p-1
    0x1.1c73b39ae68c5p-1,-0x1.a9b66290ea1a5p-1 0x1.6a09e667f3bcbp-1,-0x1.6a09e667f3bcep-1 0x1.a9b66290ea1a3p-1,-0x1.1c73b39ae68c8p-1
    0x1.d906bcf328d44p-1,-0x1.87de2a6aea96ep-2 0x1.f6297cff75cafp-1,-0x1.8f8b83c69a61bp-3""".split()])


class Box:
    """middle and half width in each of the three parameters"""

    def __init__(self, *par):
        self.par = par
        self.centre = tuple(float(c) for c, _ in par)

    def cell(self, k, idx):
        out = []
        for (c, r), i in zip(self.par, idx):
            h = r / 2 ** k
            out.append((c - r + h * (2 * i + 1), h))
        return Box(*out)


class Layout:
    """polynomials up to a degree in the three parameters, found from n x n x n points"""

    def __init__(self, deg, n, lib):
        self.deg, self.n, self.lib, self.K, self.tests = deg, n, lib, exact.monomials(deg), {}
        W = CIRCLE[::len(CIRCLE) // n]
        self.torus = [t.ravel() for t in np.meshgrid(W, W, W, indexing='ij')]
        self.place = [self.K.index(a) for a in sorted(self.K, key=lambda a: (sum(a), a[2], a[1], a[0]))]

    def pins(self, box):
        """the three parameters as polynomials"""
        out = []
        for i, (c, r) in enumerate(box.par):
            co = [0] * len(self.K)
            co[0], co[self.K.index(tuple(int(j == i) for j in range(3)))] = int(c * ONE), int(r * ONE)
            out.append(exact.model((co, [0] * len(self.K))))
        return out

    def points(self, box, sv):
        return [np.asarray(float(c) + float(r) * (sv * t), dtype=complex) for (c, r), t in zip(box.par, self.torus)]

    def track(self, system, z0, pv):
        """from the middle to the points |z| = 1 in 33 steps; the values of every step"""
        z, path = [np.full(self.n ** 3, v, dtype=complex) for v in z0], []
        for i, sv in enumerate(STEPS):
            z = [v.copy() for v in system.newton(z, pv(i, sv), 4)[0]]
            path.append(z)
        return path

    def coefficients(self, vals, deg):
        n = self.n
        C = np.fft.fftn(np.asarray(vals).reshape(n, n, n), axes=(-3, -2, -1)) / n ** 3
        return {(i, j, k): C[i, j, k] for i in range(deg + 1) for j in range(deg + 1 - i) for k in range(deg + 1 - i - j)}

    def whole(self, co):
        return tuple([int(round(float(part(co[a])) * ONE)) if a in co else 0 for a in self.K] for part in (np.real, np.imag))

    def term(self, v, a):
        """v z^a at all points. The last digits depend on the order of two factors: numpy took them the other way round on the larger grid, where it
        writes a product over its second factor; both orders are written out here"""
        t0, t1, t2 = (t ** k for t, k in zip(self.torus, a))
        p = np.multiply(t0, v) if t0.nbytes >= 1 << 18 else np.multiply(v, t0)
        return np.multiply(np.multiply(p, t1), t2)

    def tube(self, system, test, z, pv, pins, dy):
        """centres, radii and inverse of the matrix of derivatives (polynomials of degree dy) from the values z on the torus, or None"""
        cos = [self.coefficients(v, self.deg) for v in z]
        cen = [self.whole(co) for co in cos]
        c = [sum(self.term(v, a) for a, v in co.items()) for co in cos]
        n, J = system.n, system.matrix(c, pv)
        J = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), (self.n ** 3,)) for j in range(n)], -1) for i in range(n)], -2)
        Yv = np.linalg.inv(J)
        Y = [[self.whole(self.coefficients(Yv[..., i, j], dy)) for j in range(n)] for i in range(n)]
        rad = test.radii(cen, Y, pins)
        if rad and all(exact.away_from_zero(cen[j], rad[j]) for j in range(2)):
            return cen, rad, Y
        return None

    def test(self, key, n, prog, outs):
        if key not in self.tests:
            self.tests[key] = exact.Test(n, prog, outs, self.lib)
        return self.tests[key]

    def filled(self, coefs):
        """a polynomial of lower degree"""
        return coefs + [0] * (len(self.K) - len(coefs))

    def packed(self, coefs):
        """one number: power of two (8 bits), width (8), count (10), then sign and size of each coefficient"""
        v = [coefs[p] for p in self.place]
        while v and v[-1] == 0:
            v.pop()
        e = min([min((x & -x).bit_length() - 1 for x in v if x)] + [255]) if v else 0
        w = max([(abs(x) >> e).bit_length() for x in v] + [0]) + 1
        return e | w << 8 | len(v) << 16 | sum((abs(x) >> e << 1 | (x < 0)) << w * k for k, x in enumerate(v)) << 26


# ---- start values ----
ROOT, PLAIN, SCALED, LAYOUT = [], [], {}, {}


def five(rexp, cexp):
    if (rexp, cexp) not in SCALED:
        prog = [eq.scale({'c': cexp, 'r': rexp}[t[0]][t[1]]) if t[0] in ('c', 'r') else t for t in eq.FIVE[0]]
        SCALED[rexp, cexp] = eq.System(5, eq.five_rows, rexp, cexp), prog
    return SCALED[rexp, cexp]


def begin(box, number):
    """the values in the middle of the box, and that middle as they see it: the masses are rounded to double numbers first, then the parameters taken back"""
    u2, u3, z = start_values(*box.centre, number)
    s, A, Tau = box.centre
    e = s * s
    h, T = float(A * e), 1 - Tau * e
    t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
    return (math.sqrt(e), h / e, (1 - t ** 3) / e), u2, u3, np.array(z)


def steps(state, target, count):
    p0, u2, u3, Z = state
    n = len(Z)
    zr, zs = [np.array([u2]), np.array([u3])], [Z[:, j].copy() for j in range(5)]
    for k in range(1, count + 1):
        p = [a + (b - a) * (k / count) for a, b in zip(p0, target)]
        zr = ROOT[0].newton(zr, [np.array([complex(v)]) for v in p], 5)[0]
        zs = PLAIN[0].newton(zs, [np.full(n, complex(v)) for v in p + [zr[0][0], zr[1][0]]], 5)[0]
    Z = np.stack(zs, -1)
    gap = np.abs(Z[:, None, :] - Z[None, :, :]).max(-1) + np.eye(n) * 9
    return (tuple(target), complex(zr[0][0]), complex(zr[1][0]), Z), float(gap.min())


def carry(state, target):
    """Newton steps along the straight line to the target; more and smaller ones if two solutions end at one place"""
    new, gap = steps(state, target, 384)
    return steps(state, target, 1536)[0] if gap < 1e-6 else new


# ---- one record ----
def own_root(box, state):
    lay = LAYOUT[6]
    path = lay.track(ROOT[0], state[1:3], lambda i, sv: lay.points(box, sv))
    test, pins = lay.test('root', 2, *eq.ROOT), lay.pins(box)
    for dy in (2, 6):
        t = lay.tube(ROOT[0], test, path[-1], lay.points(box, 1.0), pins, dy)
        if t:
            return t
    raise SystemExit('no tube around the root')


def tubes_over(lay, box, state, root, which):
    """(number, rexp, cexp, centres, radii, inverse) for each solution named"""
    _, u2, u3, Z = state
    pins = lay.pins(box) + [exact.model([lay.filled(part) for part in c], r) for c, r in zip(root[0], root[1])]
    path = lay.track(ROOT[0], (u2, u3), lambda i, sv: lay.points(box, sv))
    point = [np.array([complex(v)]) for v in box.centre + (u2, u3)]
    out = []
    for idx in which:
        z = [complex(v) for v in Z[idx]]
        J = PLAIN[0].matrix([np.array([v]) for v in z], point)
        rexp, cexp = eq.balance(np.array([[complex(np.ravel(J[i][j])[0]) for j in range(5)] for i in range(5)]))
        system, prog = five(rexp, cexp)
        test = lay.test((rexp, cexp), 5, prog, eq.FIVE[1])
        zt = lay.track(system, [z[j] / 2.0 ** cexp[j] for j in range(5)], lambda i, sv: lay.points(box, sv) + path[i])[-1]
        pv = lay.points(box, 1.0) + path[-1]
        t = lay.tube(system, test, zt, pv, pins, 2) or lay.tube(system, test, zt, pv, pins, 6)
        if not t:
            raise SystemExit('no tube around solution %d' % idx)
        out.append((idx, rexp, cexp) + t)
    return out


def disjoint(tubes):
    """for each two tubes: j if their discs in unknown j are apart, 5 + j if the difference of the centres shows it"""
    kmax = max([0] + [-min(t[2]) for t in tubes])
    U = [[([v << t[2][j] + kmax for v in t[3][j][0]], [v << t[2][j] + kmax for v in t[3][j][1]], t[4][j] << t[2][j] + kmax) for j in range(5)] for t in tubes]
    discs = [[exact.disc(u[:2], u[2]) for u in row] for row in U]
    rows = [[] for _ in range(max(len(U) - 1, 0))]
    for i in range(len(U)):
        for k in range(i + 1, len(U)):
            w = next((j for j, (a, b) in enumerate(zip(discs[i], discs[k])) if (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 > (a[2] + b[2]) ** 2), -1)
            for j in range(5 if w < 0 else 0):
                (ra, ia, qa), (rb, ib, qb) = U[i][j], U[k][j]
                rest = sum(abs(p - q) for p, q in zip(ra[1:], rb[1:])) + sum(abs(p - q) for p, q in zip(ia[1:], ib[1:]))
                if max(abs(ra[0] - rb[0]), abs(ia[0] - ib[0])) - rest > qa + qb:
                    w = 5 + j
                    break
            if w < 0:
                raise SystemExit('two tubes are not apart')
            rows[i].append(w)
    return rows


def record(space, box, state, deg, which):
    """the lines of one record"""
    root, lay = own_root(box, state), LAYOUT[deg]
    tubes = tubes_over(lay, box, state, root, which)
    rows, n, pack = disjoint(tubes), len(tubes), LAYOUT[6].packed
    flat = [pack(p) for c in root[0] for p in c] + root[1] + [pack(p) for row in root[2] for c in row for p in c]
    ten = deg == 10
    L = ['namespace %s' % space, '', 'open D3PTM.N3B', '', 'noncomputable def bx : List Int := [%s]' % ', '.join(str(int(v * ONE)) for p in box.par for v in p)]
    if ten:      # the root once more, written as polynomials of degree 10
        L.append('noncomputable def rl : List Nat := [%s]' % ', '.join('0x%x' % v for v in [lay.packed(lay.filled(p)) for c in root[0] for p in c] + root[1]))
    L.append('noncomputable def %s : List Nat := [%s]' % ('rl6' if ten else 'rl', ', '.join('0x%x' % v for v in flat)))
    for i, (_, rexp, cexp, cen, rad, Y) in enumerate(tubes):
        v = [e + 60 for e in rexp + cexp] + [lay.packed(p) for c in cen for p in c] + rad + [lay.packed(p) for row in Y for c in row for p in c]
        for c, r in zip(cen, rad):
            a, b, q = exact.disc(c, r)
            v += [2 * a if a >= 0 else -2 * a - 1, 2 * b if b >= 0 else -2 * b - 1, q]
        L.append('noncomputable def c%d : List Nat := [%s]' % (i, ', '.join('0x%x' % x for x in v)))
    L += ['noncomputable def w%d : List Nat := [%s]' % (i, ', '.join(map(str, r))) for i, r in enumerate(rows)]
    X = '10' if ten else ''

    def tail(i):
        return ', '.join('decC%s c%d' % (X, j) for j in range(i, n))

    def nest(i):
        return ''.join('(w%d ++ ' % j for j in range(i, n - 1)) + '[]' + ')' * max(n - 1 - i, 0)
    r = 'rl6' if ten else 'rl'
    L += ['theorem own_ok : N3BQ.rootOKq bx (decR %s) = true := by decide +kernel' % r, 'theorem hrC : N3BQ.RootCert bx (decR %s) := N3BQ.RootCert.ofKRQ own_ok' % r]
    L += ['theorem cls_%d : classOK%s (cpins%s bx (decR%s rl)) (decC%s c%d) = true := by decide +kernel' % (i, X, X, X, X, i) for i in range(n)]
    L += ['theorem row_%d : (pairsFrom (decC%s c%d) [%s] w%d).1 = true := by decide +kernel' % (i, X, i, tail(i + 1), i) for i in range(n - 1)]
    name = 'D3PTM.N3B.crecOK10' if ten else 'N3B.Child.crecOK'
    L += ['noncomputable def cs : List CRec := [%s]' % tail(0), 'noncomputable def ws : List Nat := %s' % nest(0),
          'theorem crec_ok : %s bx (decR%s rl) cs ws = true :=' % (name, X), '  %s_of_parts' % name,
          '    (by simp only [cs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and])' % ', '.join('cls_%d' % i for i in range(n)),
          '    rfl', '    (by', '      simp only [cs, ws]']
    L += ['      rw [Compose.disjOK_cons_append (decC%s c%d) [%s] w%d %s rfl, row_%d, Bool.true_and]' % (X, i, tail(i + 1), i, nest(i + 1), i) for i in range(n - 1)]
    return L + ['      rfl)', '', 'end %s' % space, '']


# ---- one module ----
def table(modules):
    """the lines of data/records.tsv.xz for these modules, and the boxes among theirs that have a record of degree 10"""
    want, out, ten = {m.split('.', 1)[1]: m for m in modules}, {}, set()
    boxes = {'.'.join(m.split('.')[1:3]) for m in modules}
    with lzma.open(os.path.join(HERE, '..', 'data', 'records.tsv.xz'), 'rt') as f:
        for line in f:
            name, _, rest = line.rstrip('\n').partition('\t')
            if name in want:
                out[want[name]] = rest
            whole = '.'.join(name.split('.')[:2])
            if whole in boxes and '__o10' in rest:
                ten.add(whole)
    return out, ten


def text(module, line, ten, states):
    whole = '.'.join(module.split('.')[:3])
    tag = whole.split('.')[2]
    if line.startswith('parts '):                # a module that was too long: its parts, and the SHA-256 of the text before it was cut
        _, parts, blocks, digest = line.split()
        L = ['-- parts of %s' % digest] + ['import %s.q%d' % (whole, i) for i in range(int(parts))]
        return '\n'.join(L + ['', '/-! %s: %s blocks in %s parts (npsHoles1 split_ns_v1.py) -/' % (whole, blocks, parts)]) + '\n'
    k, number, b = map(int, re.fullmatch(r's(\d+)o128_r([1-3])_b(\d+)', tag).groups())
    i, j = divmod(b - 40000, 64)                 # slab k/128; a grid of 1/8 by 1/4 for A and Tau
    box = Box((Fr(k, 128), Fr(1, 128)), (Fr(2 * i + 1, 16) - 8, Fr(1, 16)), (Fr(2 * j + 1, 8), Fr(1, 8)))
    if tag not in states:
        states[tag] = carry(begin(box, number), box.centre)
    recs = [(w.partition(':')[0], [int(v) for v in w.partition(':')[2].split(',')]) for w in line.split()]
    head = 'part of %s (npsHoles1 split_ns_v1.py): independent blocks of the generated module, same names' % whole if module != whole else \
        ('%s (generated by pmReplay2b py/npsown_emit_v1.py; do not edit): the %d own-root add-on records of NP-S box %s (npsBig1 own roots, K_RQ on each leaf box).'
         % (whole, len(recs), tag))
    L = ['import D3PTMN3BRec_v1', 'import N3BComposeV1', 'import N3BChildRecDefsV1'] + ['import N3BRec10DefsV1'] * ten + [
        'import N3BRootQV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! %s -/' % head, '']
    for name, which in recs:
        cell, _, kind = name.partition('__')
        depth, *idx = map(int, cell[1:].split('_'))
        part = box.cell(depth, idx)
        L += record('%s.%s' % (whole, name), part, carry(states[tag], part.centre), 10 if kind.startswith('o10') else 6, which)
    L += ['#print axioms %s.%s.%s' % (whole, name, t) for t in ('crec_ok', 'hrC') for name, _ in recs]
    return '\n'.join(L + ([''] if module == whole else [])) + '\n'


def main():
    lib, out, modules = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
    eq.load(os.path.join(lib, 'newton.so'))
    ROOT.append(eq.System(2, eq.root_rows))
    PLAIN.append(eq.System(5, eq.five_rows))
    for deg, n in ((6, 16), (10, 32)):
        LAYOUT[deg] = Layout(deg, n, ctypes.CDLL(os.path.join(lib, 'exact%d.so' % deg)))
    (lines, ten), states = table(modules), {}
    for m in modules:
        if m not in lines:
            raise SystemExit('no such module in data/records.tsv.xz: ' + m)
        path = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write(text(m, lines[m], '.'.join(m.split('.')[1:3]) in ten, states))
        print(m, flush=True)


if __name__ == '__main__':
    main()
