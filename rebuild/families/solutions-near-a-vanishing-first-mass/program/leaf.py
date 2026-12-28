"""One leaf: the tube of the root, the tube of each class of solutions, the exclusion test of each class, and the Lean text."""
import math
from fractions import Fraction

import numpy as np

import engine as E
import small_mass
import tubes
from nodes import with_derivatives

ONE, HALF = E.ONE, 1 << 183
KEEP_CENTRE, KEEP_INVERSE = 16, 16        # centres are rounded to multiples of 2^-44, inverses to 16 digits (base 2)
# order in which the coefficients are packed: by degree, then by the power of z_3, then of z_2
ORDER = [E.MONOMIALS.index((k - b - c, b, c)) for k in range(E.DEGREE + 1) for c in range(k + 1) for b in range(k - c + 1)]
UP_TO = [0, 1, 4, 10, 20, 35, 56, 84]     # number of coefficients up to a degree


# ---- numbers into one whole number
def _split(v):
    size = [abs(x) for x in v]
    e = min(min((x & -x).bit_length() - 1 for x in size if x), 255)
    return e, [x >> e for x in size]


def pack(v):
    """coefficients (in the order ORDER) with one width: common power of two, width, length, then size and sign"""
    if not any(v):
        return 0
    n = next(k for k in UP_TO if k >= 1 + max(i for i, x in enumerate(v) if x))
    e, size = _split(v[:n])
    w = max(x.bit_length() for x in size) + 1
    f = 0
    for x, g in zip(reversed(v[:n]), reversed(size)):
        f = f << w | g << 1 | (x < 0)
    return (f << 10 | n) << 16 | w << 8 | e


def pack_by_degree(v):
    """the same with a width of its own for every degree"""
    if not any(v):
        return 0
    top = max(i for i, x in enumerate(v) if x)
    groups = next(g for g in range(1, 8) if UP_TO[g] > top)
    e, size = _split(v)
    x, at = e | groups << 8, 12
    for g in range(groups):
        a, b = UP_TO[g], UP_TO[g + 1]
        w = max(s.bit_length() for s in size[a:b]) + 1 if any(size[a:b]) else 0
        x |= w << at
        at += 8
        for k in range(a, b if w else a):
            x |= (size[k] << 1 | (v[k] < 0)) << at
            at += w
    return x


def join(values):
    """each value with its width (16 bits) in front, the first lowest"""
    x, at = 0, 0
    for v in values:
        w = v.bit_length()
        x |= (w | v << 16) << at
        at += 16 + w
    return x


def zigzag(z):
    return 2 * z if z >= 0 else -2 * z - 1


def round_centre(v):
    h = 1 << (KEEP_CENTRE - 1)
    return [((x + h) >> KEEP_CENTRE) << KEEP_CENTRE if x >= 0 else -(((h - x) >> KEEP_CENTRE) << KEEP_CENTRE) for x in v]


def round_inverse(v):
    e = max(0, max(abs(x) for x in v).bit_length() - KEEP_INVERSE)
    return [((x + (1 << (e - 1))) >> e) << e for x in v] if e else v


# ---- models with rounded coefficients
def _changed(m, how):
    return E.model(*(how(v) for v in E.coefficients(m)))


class Data:
    """a tube with its numbers as they stand in the text"""

    def __init__(self, tube, centre_rounded, inverse_rounded):
        self.centre = [_changed(m, round_centre) for m in tube.centre] if centre_rounded else tube.centre
        self.inverse = [_changed(m, round_inverse) for m in tube.inverse] if inverse_rounded else tube.inverse
        self.radii = tube.radii

    def models(self):
        return [E.wider(c, r) for c, r in zip(self.centre, self.radii)]

    def numbers(self, write):
        return [write([v[k] for k in ORDER]) for m in self.centre for v in E.coefficients(m)]

    def inverse_numbers(self):
        return [pack([v[k] for k in ORDER]) for m in self.inverse for v in E.coefficients(m)]

    def discs(self):
        """centre and radius of a disc round each unknown"""
        out = []
        for m, r in zip(self.centre, self.radii):
            re, im = E.coefficients(m)
            out.append((re[0], im[0], sum(abs(v) for v in re[1:]) + sum(abs(v) for v in im[1:]) + r))
        return out

    def holds(self, exact, derivative, pins):
        """the test of the tube, and that no unknown vanishes on it"""
        if not E.holds(exact, derivative, E.stack(self.centre), E.stack(self.inverse), E.stack(pins), self.radii):
            return False
        return all((1 + r) ** 2 <= a * a + b * b for a, b, r in self.discs()) and all(E.number(m, E.WORDS - 2) < HALF for m in self.centre)


def exact_pair(nodes, outs, n):
    return E.Program(nodes, outs), E.Program(*with_derivatives(nodes, outs, n))


# ---- the exclusion: 9 < |N / L| is impossible for the sought configurations, or the quotient is not real, or it is too small
class Value:
    def __init__(self, m):
        re, im = E.coefficients(m)
        self.re, self.im = re[0], im[0]
        self.rest = sum(abs(v) for v in re[1:]) + sum(abs(v) for v in im[1:]) + E.number(m, E.WORDS - 1)
        self.clean = E.number(m, E.WORDS - 2) < HALF

    def upper(self):
        return abs(self.re) + abs(self.im) + self.rest

    def lower(self):
        return max(0, math.isqrt(self.re ** 2 + self.im ** 2) - self.rest) if self.clean else 0


HIGH = Fraction(9057, 1000)


def _box_allows(box):
    """the bound 9 .. 9.057 for the last two tests holds on this box"""
    m = Fraction((abs(box[0]) + abs(box[1])) ** 3 * (abs(box[4]) + abs(box[5])), 1 << 240)
    low, high = 1 - m, 1 + m
    if low <= 0:
        return False
    v = max(low + 1 / low, high + 1 / high)
    c = (HIGH - 1 - v) / 3
    return c >= 1 and v <= c ** 3 - 3 * c


def exclude(box, cexp, models, pins, last_test):
    """the first test that holds, with its numbers; last_test: whether the test 'khd' may be used"""
    held, given = E.stack(models), E.stack(pins)
    out, ok = E.Program(*small_mass.exclusion(cexp)).values(held, given)
    if not ok:
        return None
    low, n = Value(out[0]), Value(out[1])
    l, ln = low.lower(), n.lower()

    def distance(kr, ki):
        """upper bound of |N - (kr + i ki) L|"""
        d, good = E.Program(*small_mass.exclusion(cexp, (kr, ki))).values(held, given)
        d = Value(d[0])
        return d.upper() if good and d.clean else None

    k = None
    if (low.re, low.im) != (0, 0):
        q = complex(n.re, n.im) / complex(low.re, low.im)
        a, b = Fraction(round(q.real * 64), 64), Fraction(round(q.imag * 64), 64)
        kr, ki = int(a * ONE), int(b * ONE)
        kn = int(math.sqrt(float(a) ** 2 + float(b) ** 2) * 4096) + 1
        while (kr ** 2 + ki ** 2) * 4096 ** 2 > kn ** 2 * ONE ** 2:
            kn += 1
        k = kr, ki, kn
    if l > 0:
        d = distance(k[0], k[1]) if k else None
        if d is not None and d * 4096 + k[2] * l < 9 * 4096 * l:
            return 't4d', k[0], k[1], k[2], 4096, l
        if n.upper() < 9 * l and n.clean:
            return 't4d', 0, 0, 0, 1, l
        if d is not None and k[1] != 0 and d * ONE < abs(k[1]) * l:
            return 't3d', k[0], k[1], l
    if ln > 0 and _box_allows(box) and low.clean and 9057 * low.upper() < ln * 1000:
        return 'kh', ln
    if last_test and k and l > 0 and _box_allows(box):
        kl = math.isqrt(4096 ** 2 * (k[0] ** 2 + k[1] ** 2)) // ONE
        if d is not None and 9057 * 4096 < kl * 1000 and d * (4096 * 1000) < (kl * 1000 - 9057 * 4096) * l:
            return 'khd', k[0], k[1], kl, 4096, 9057, 1000, l
    return None


# ---- one leaf
class Leaf:
    pass


class Work:
    """what all leaves share"""

    def __init__(self):
        self.root = tubes.Equations(small_mass.root_rows, 2)
        self.root_exact = self.root.exact, self.root.exact_derivative
        self.ready = {}

    def equations(self, rexp, cexp):
        key = tuple(rexp), tuple(cexp)
        if key not in self.ready:
            if len(self.ready) > 400:
                self.ready.clear()
            self.ready[key] = tubes.Equations(small_mass.class_rows(rexp, cexp), 5), exact_pair(*small_mass.library_class(rexp, cexp), 5)
        return self.ready[key]


def compute(work, box, root_start, classes, first=False, run=map):
    """box: centre and half width of nu, A, Tau (fractions); root_start: u2, u3 at the centre; classes: (number, rexp, cexp, scaled centre);
    first: written by the first form of the program, which has no test 'khd'.  A class for which no choice of the data passes is left out."""
    leaf = Leaf()
    centres, halves = box[::2], box[1::2]
    leaf.box = [int(v * ONE) for v in box]
    pins, moving = tubes.box_models(centres, halves), tubes.box_path(centres, halves)
    root, path = tubes.tube(work.root, root_start, moving, [], pins)
    leaf.root = next((d for d in (Data(root, False, True), Data(root, False, False)) if d.holds(*work.root_exact, pins)), None)
    if leaf.root is None:
        raise ArithmeticError('the tube of the root fails')
    own, seen = pins + root.models(), pins + leaf.root.models()
    way = np.concatenate([moving, path], 1)

    def one(c):
        number, rexp, cexp, start = c
        eq, exact = work.equations(rexp, cexp)
        t, _ = tubes.tube(eq, start, way, [], own)
        for choice in ((True, True), (True, False), (False, True), (False, False)):
            d = Data(t, *choice)
            if d.holds(*exact, seen):
                k = exclude(leaf.box, cexp, d.models(), seen, not first)
                if k:
                    return number, rexp, cexp, d, k
        return None

    leaf.classes = [c for c in run(one, classes) if c]
    leaf.first = first
    return leaf


# ---- the text
def natural(v):
    return '(nat_lit %d)' % v if v < 1 << 64 else '(nathex% "' + format(v, 'x') + '")'


def whole(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)


def root_number(d):
    return join(d.numbers(pack) + list(d.radii) + d.inverse_numbers())


def class_number(rexp, cexp, d):
    head = [e + 60 for e in rexp] + [e + 60 for e in cexp]
    return join(head + d.numbers(pack_by_degree) + list(d.radii) + d.inverse_numbers() + [w for a, b, r in d.discs() for w in (zigzag(a), zigzag(b), r)])


IMPORTS = ['import D3PTMN3BLnLeafLib_v1_s', 'import KLiftMK1b.LnK.KHdV1_s']
OPTIONS = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false']
PINS = 'cpins BX (decR (decL 14 RD))'


def text(leaf, tag, root):
    """tag: the name of the leaf; root: number of the root (1, 2, 3)"""
    n, space = len(leaf.classes), 'D3PTM.N3BS.LnL_' + tag
    L = IMPORTS[:1 if leaf.first else 2] + [''] + OPTIONS + ['']
    L += ['/-! Ln leaf `%s` (`D3PTMN3BLnLeaf_%s_v2_s.lean`, helper 9ab6944e, generated by gen_lnleaf_v2.py from %s_r123Ln.json, root %s): `rootLnOK`, '
          '%d `lnClassOK` and %d `lnKillOK` theorems. Leaf format v4. -/' % (tag, tag, tag, root, n, n), '']
    L += ['namespace ' + space, '', 'open PTM D3PTM.N3BS D3PTM.N3B', '', 'noncomputable section', '']
    L += ['/-- the box `[NC0, RN, AC, RA, TC, RT]` at `2 ^ -60` -/', 'noncomputable def BX : List Int := [%s]' % ', '.join(whole(v) for v in leaf.box), '']
    L += ['/-- the root tube -/', 'noncomputable def RD : Nat := ' + natural(root_number(leaf.root)), '']
    for c, rexp, cexp, d, k in leaf.classes:
        L += ['/-- class %d -/' % c, 'noncomputable def C%d : Nat := %s' % (c, natural(class_number(rexp, cexp, d))), '']
        if k[0] == 'khd':
            L += ['/- class %d: KHd kill; its datum (kr ki klN klD khN khD l) is in theorem k%d_ok -/' % (c, c), '', '']
        else:
            v = {'t4d': '.t4d %s %s %s %s %s', 't3d': '.t3d %s %s %s', 'kh': '.kh %s'}[k[0]]
            f = {'t4d': (whole, whole, natural, natural, natural), 't3d': (whole, whole, natural), 'kh': (natural,)}[k[0]]
            L += ['/-- the kill datum of class %d -/' % c, 'noncomputable def K%d : LnKill := %s' % (c, v % tuple(g(x) for g, x in zip(f, k[1:]))), '']
    L += ['#print "MARK root_ok"', 'n3b_kernel_by root_ok rootLnOK_of_F : rootLnOK BX (decR (decL 14 RD)) = true', '']
    for c, rexp, cexp, d, k in leaf.classes:
        L += ['#print "MARK c%d_ok"' % c, 'n3b_kernel_by c%d_ok lnClassOK_of_F : lnClassOK (%s) (decLn C%d) = true' % (c, PINS, c), '', '#print "MARK k%d_ok"' % c]
        if k[0] == 'khd':
            f = (whole, whole, natural, natural, natural, natural, natural)
            L += ['theorem k%d_ok : KLiftMK1b.LnK.lnKHdOK BX (%s) (decLn C%d) %s = true := by' % (c, PINS, c, ' '.join(g(x) for g, x in zip(f, k[1:])))]
        else:
            L += ['theorem k%d_ok : lnKillOK BX (%s) (decLn C%d) K%d = true := by' % (c, PINS, c, c)]
        L += ['  decide +kernel', '']
    L += ['end', '', 'end ' + space, '', '#print axioms %s.root_ok' % space]
    for c, *_ in leaf.classes:
        L += ['#print axioms %s.c%d_ok' % (space, c), '#print axioms %s.k%d_ok' % (space, c)]
    return '\n'.join(L) + '\n'


def joined(name, tags, texts):
    """several small leaves in one file"""
    L = IMPORTS + [''] + OPTIONS
    L += ['', '/-! %s (npcRBlean1, lnbatch_build_v1): %d Ln leaf records in one module, each block unchanged from its generator output' % (name, len(tags)),
          '(kliftMK1b gen_lnleaf_v2k + s0slabLean1 leaf_s_v1): %s -/' % ' '.join(tags), '']
    last = []
    for t, tag in zip(texts, tags):
        space = 'D3PTM.N3BS.LnL_' + tag
        a, b = t.index('namespace ' + space + '\n'), t.index('end ' + space + '\n')
        L += [t[a:b] + 'end ' + space, '']
        last += [x for x in t[b:].split('\n') if x.startswith('#print axioms ')]
    return '\n'.join(L + last) + '\n'
