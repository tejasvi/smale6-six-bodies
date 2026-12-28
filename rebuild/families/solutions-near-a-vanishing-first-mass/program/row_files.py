"""The files S0SL.<row>_R<root>.b<k>: they read all cells of one row of cells and one root and give every solution as an entry of a list: its scales
and, for each unknown, a disc that holds it.  A solution that the file of its cell does not hold (none of the four tests there excludes it) is written
out here with its numbers and a fifth test: the quotient N / L is not real, computed with an approximate inverse of L (`seed`).  The cells of some rows
have no file of their own; they are written out here as a whole.  Which test excludes a solution of such a cell, and with which numbers, stands in the
table data/tests/; it is not looked for here."""
from fractions import Fraction

import numpy as np

import engine as E
import leaf
import tubes
from nodes import Builder

LIMIT = 120                               # solutions in one file at most
DIGIT, SLOTS = 184, 13                    # a polynomial as one whole number: bits of a coefficient, places of a power
IMPORTS = ['S0SV.KHdLnV1', 'D3PTMN3BLnLeafLib_v1_s']
OPTIONS = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', 'set_option Elab.async false']
PINS = 'cpins BX (decR (decL 14 RD))'


def groups(cells, count):
    """the cells of each file: in the order of their names, at most 120 solutions together"""
    out, n = [[]], 0
    for c in sorted(cells):
        if out[-1] and n + count[c] > LIMIT:
            out.append([])
            n = 0
        out[-1].append(c)
        n += count[c]
    return out


# ---- a solution with its own numbers
def _keep_multiples(v, bits):
    """nearest multiples of 2^bits, halves away from 0"""
    h = 1 << (bits - 1)
    return [((x + h) >> bits) << bits if x >= 0 else -(((h - x) >> bits) << bits) for x in v]


def _keep_digits(v, digits):
    e = max(0, max(abs(x) for x in v).bit_length() - digits)
    return [((x + (1 << (e - 1))) >> e) << e for x in v] if e else v


def _quotient(cexp):
    """L and N as in small_mass.exclusion, with every product and sum made once"""
    b = Builder(5)
    mul, add, sub = b.mul, b.add, b.sub
    nu, a_, half, one = b.pv(0), b.pv(1), b.cst(E.ONE // 2, 0), b.one()
    m1 = mul(mul(nu, nu), nu)
    h, rest = mul(m1, a_), sub(one, m1)
    m2, m3 = mul(mul(rest, add(one, h)), half), mul(mul(rest, sub(one, h)), half)
    u2, u3 = b.pv(3), b.pv(4)
    x, y, h12, h13 = [mul(b.cst(E.ONE << e if e >= 0 else E.ONE >> -e, 0), b.fv(j)) for j, e in enumerate(cexp[:4])]
    a, c = mul(u2, u2), mul(u3, u3)
    a2, c2, x2, y2 = mul(a, a), mul(c, c), mul(x, x), mul(y, y)
    k12, k13 = mul(mul(h12, h12), h12), mul(mul(h13, h13), h13)
    nu2 = mul(nu, nu)
    low = add(mul(mul(mul(m2, c), mul(k12, x)), sub(a2, mul(nu2, x2))), mul(mul(mul(m3, a), mul(k13, y)), sub(c2, mul(nu2, y2))))
    n = mul(mul(a, c), add(add(nu2, mul(mul(m2, a), x)), mul(mul(m3, c), y)))
    return E.Program(*b.emit([low, n]))


class Frame:
    """the root of a cell with its path"""

    def __init__(self, work, box, root_start):
        centres, halves = box[::2], box[1::2]
        pins, moving = tubes.box_models(centres, halves), tubes.box_path(centres, halves)
        root, path = tubes.tube(work.root, root_start, moving, [], pins)
        self.root, self.pins, self.way = root, pins + root.models(), np.concatenate([moving, path], 1)


def own_numbers(work, frame, c, how):
    """the tube of a solution with shortened numbers.  how (five stages of the program that wrote the files first): 'r' centre and inverse as short as
    the radii allow, 's' the inverse with 16 digits; with the whole centre: 'n' the inverse as short as the radii allow, 'm' with 24 digits, 'f' with all"""
    number, rexp, cexp, start = c
    eq, _ = work.equations(rexp, cexp)
    t, _ = tubes.tube(eq, start, frame.way, [], frame.pins)
    d, small, large = leaf.Data(t, False, False), min(t.radii).bit_length(), max(t.radii).bit_length()
    cut = max(0, min(16, small - 15)) if how in 'rs' else 0
    digits = {'r': 16 + large - small, 'n': 16 + large - small, 's': 16, 'm': 24, 'f': 48}[how]
    if cut:
        d.centre = [E.model(*(_keep_multiples(v, cut) for v in E.coefficients(m))) for m in t.centre]
    if digits < 48:
        d.inverse = [E.model(*(_keep_digits(v, digits) for v in E.coefficients(m))) for m in t.inverse]
    return d


def seed_of(cexp, d, pins):
    return seed(_quotient(cexp).values(E.stack(d.models()), E.stack(pins))[0][0])


def known_test(words):
    """the text of a test out of its words in data/tests/: L with the name of the test and its numbers, or K with numbers alone"""
    kind, *w = words.split(',')
    s = ' '.join(x if x[0] == '.' else whole(int(x)) for x in w)
    return kind, '(%s)' % s if kind == 'L' else s


def seed(low):
    """a polynomial near 1 / L"""
    re, im = E.coefficients(low)
    v = 0
    for a, x, y in zip(E.MONOMIALS, re, im):
        w = complex(x, y) / E.ONE
        for p, k in zip(tubes._POWER, a):
            if k:
                w = w * p[k]
        v = v + w
    return tubes._whole(tubes._transform(1 / v), E.DEGREE)


def packed(v):
    return sum(x << DIGIT * (a + SLOTS * b + SLOTS ** 2 * c) for x, (a, b, c) in zip(v, E.MONOMIALS))


def pair(m):
    return '(%s, %s)' % tuple(large(packed(v)) for v in E.coefficients(m))


def large(v):
    return '(Int.ofNat %s)' % leaf.natural(v) if v >= 0 else '(Int.negSucc %s)' % leaf.natural(-v - 1)


# ---- the text
def whole(v):
    return '(%d)' % v if v < 0 else str(v)


def entry(cexp, d):
    return '⟨1, [%s], [%s], 1⟩' % (', '.join(str(e + 60) for e in cexp), ', '.join('(%s, %s, %d)' % (whole(a), whole(b), r) for a, b, r in d.discs()))


def numbers_text(n, c, d):
    """a solution's numbers and the test of its tube"""
    return ['def C%d : Nat := %s' % (n, leaf.natural(leaf.class_number(c[1], c[2], d))), '',
            'theorem c%d_ok : lnClassOK (%s) (decLn C%d) = true := lnClassOK_of_F (by decide +kernel)' % (n, PINS, n), '']


def cell_text(work, group, tag, row, box, root_start, classes, first, how, absent, alone, tests):
    """row: middle and half width of A and Tau for the whole row; how: number of a solution -> way of shortening (see own_numbers);
    absent: numbers that the file of the cell does not have; alone: the cell has no file, all of it is written here;
    tests: for such a cell, number of a solution -> the test that excludes it, with its numbers (none: the fifth test)"""
    wide, cell = 'S0SR.' + group, tag.rsplit('_', 1)[1]
    space = 'S0SL.' + tag
    a, ra, t, rt = box[2:]
    at = [int((c + s * h) * E.ONE) for c, h in ((a, ra), (t, rt)) for s in (-1, 1)]
    level = 0 if cell == 'nT' else len(cell) - 1
    place = [(c - c0) * 2 ** level / h0 for c, c0, h0 in ((a, row[0], row[1]), (t, row[2], row[3]))]
    size = [h * 2 ** level / h0 for h, h0 in ((ra, row[1]), (rt, row[3]))]
    assert all(Fraction(v).denominator == 1 for v in place + size + [x * E.ONE for x in (a, ra, t, rt)])
    held = {} if alone else {c[0]: c for c in leaf.compute(work, box, root_start, [c for c in classes if c[0] not in absent], first=first).classes}
    where = '%s.hW %s' % (wide, ' '.join(whole(v) for v in at))
    T, own, frame, units = [], alone, None, [int(v * E.ONE) for v in box]
    for c in classes:
        n = c[0]
        if n in held:
            _, _, cexp, d, k = held[n]
            by = 'entLK_ok' if k[0] == 'khd' else 'entL_ok'
        else:
            own, cexp, frame = True, c[2], frame or Frame(work, box, root_start)
            d = own_numbers(work, frame, c, how.get(n, 'r'))
            kind, numbers = known_test(tests[n]) if n in tests else ('C', pair(seed_of(cexp, d, frame.pins)))
            by = {'L': 'entL_ok', 'K': 'entLK_ok', 'C': 'entLC_ok'}[kind]
            test = {'L': 'lnKillOK BX', 'K': 'KLiftMK1b.LnK.lnKHdOK BX', 'C': 'LnC.lnCOK'}[kind]
            T.append('\n'.join(([] if alone else ['/-- class %d (not in the leaf; seeded test 3) -/' % n]) + numbers_text(n, c, d) +
                               ['theorem k%d_ok : %s (%s) (decLn C%d) %s = true := by decide +kernel' % (n, test, PINS, n, numbers), '', '']))
        text = '\n'.join(['def E%d : Ent := %s' % (n, entry(cexp, d)), '', 'theorem e%d_ok : entIsL E%d (decLn C%d) = true := by decide +kernel' % (n, n, n), '',
                          'theorem ent%d : EntOK %s E%d := %s %s.hW root_ok link_ok in_ok c%d_ok k%d_ok e%d_ok' % (n, where, n, by, wide, n, n, n), ''])
        if n in held:
            T.append(text)
        else:
            T[-1] += text
    good = 'fun _ h => absurd h List.not_mem_nil'
    for c in reversed(classes):
        good = 'List.forall_mem_cons.mpr ⟨ent%d, %s⟩' % (c[0], good)
    L = ['namespace ' + space, '', 'open PTM D3PTM.N3BS S0SV'] + ([] if alone else ['open D3PTM.N3BS.LnL_' + tag]) + ['', 'noncomputable section', '']
    if alone:
        frame = frame or Frame(work, box, root_start)
        L += ['def BX : List Int := [%s]' % ', '.join(whole(v) for v in units), '', 'def RD : Nat := ' + leaf.natural(leaf.root_number(leaf.Data(frame.root, False, False))), '',
              'theorem root_ok : rootLnOK BX (decR (decL 14 RD)) = true := rootLnOK_of_F (by decide +kernel)', '']
    L += ['theorem link_ok : linkL %s.BW BX %s.RW (decR (decL 14 RD)) %d %s = true := by decide +kernel' % (wide, wide, level, ' '.join(whole(int(v)) for v in place + size)), '']
    L += ['theorem in_ok : recInL %s.BW BX %s = true := by decide +kernel' % (wide, ' '.join(whole(v) for v in at)), '']
    L += ['\n'.join(T), '/-- the entries of this leaf -/', 'def new : List Ent := [%s]' % ', '.join('E%d' % c[0] for c in classes), '']
    L += ['theorem good : ∀ E ∈ new, EntOK %s E :=' % where, '  ' + good, '', 'end', '', 'end ' + space, '']
    return '\n'.join(L), own


def file_text(name, group, cells, texts, modules):
    """cells: names of the cells, texts: what cell_text gave, modules: the files that hold the cells"""
    row, root = group.rsplit('_R', 1)
    imports = {'S0SR.' + group} | set(IMPORTS) | set(modules) | ({'S0SV.KillLnV1'} if any(own for _, own in texts) else set())
    count = sum(t.count('\ndef E') for t, _ in texts)
    L = ['import ' + m for m in sorted(imports)] + [''] + OPTIONS + ['']
    L += ['/-! %s (row_emit_v3.py): adaptors of Ln leaves of row task %s, root %s: %d records, %d classes. -/' % (name, row, root, len(cells), count), '']
    return '\n'.join(L) + '\n' + '\n'.join(t for t, _ in texts) + ''.join('#print axioms S0SL.%s.good\n' % c for c in cells)
