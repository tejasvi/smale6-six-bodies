"""texts.py MODULE OUT [PROCESSES]      the Lean text of one module, below the folder OUT; without the kind at its end (D, A, B, C<number>) all files of that base or tree
texts.py --all OUT [PROCESSES]         all of them
texts.py --sums [PROCESSES]            writes nothing, prints module and SHA-256 of every text

CIRCLES  SlotA1.F5C4<cell>.T<36 + cell>i<i>j<j><kind>   (cell 1: SlotA1.F5P1)
  D the numbers of the pieces, the trees of splits, the radius, the eight rows K;  C<c> the kernel tests ten pieces;  B trees, radius and rows are tested;  A all together
TUBES    SlotA1.K4C4<cell>.T<36 + cell>b<base><signs><kind>   (cell 1: SlotA1.K4P1, SlotA1.K4P2; signs p and m for + and -)
  D the numbers of the tubes, the tree, the square in which w2 lies;  C<c> the kernel tests twenty tubes;  A what the tree covers
HOLES    SlotA1.K4H.HT<36 + cell>b<base>ppp<kind>       the same numbers for the boxes that a tree leaves open

data/circles.xz: package, cell, i, j, form of the test (k or -), the 40 numbers K, the 16 trees one behind the other
data/tubes.xz:   package, 36 + cell, base, sheet 0 to 7, form of the test, the square, the tree, a letter for the test of every tube, the numbers of the tests
data/holes.tsv:  36 + cell, base, package of the tree, form of the test, how many
In a tree W P O is a split with its children after it, . a record, x a box that lies outside, h a hole. Letters of the tests: u and d the first
kill test with the factor i and -i, k l m the three kill tests with their factor, e and g two more tests with two numbers."""
import hashlib
import lzma
import multiprocessing
import os
import re
import sys

import records
from records import SC

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
SIGNS = ['+++', '++-', '+-+', '+--', '-++', '-+-', '--+', '---']
SPLIT = {'W': 'splitW', 'P': 'splitP', 'O': 'splitO'}
HEAD = ['set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
HEAD_T = ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
OPEN = 'open HA1.GK HA1.GK.ACR'


def lint(v):
    return '(%d)' % v if v < 0 else '%d' % v


def nested(names, between, close):
    """a op (b op (c ..)); close: the last one stands in brackets too"""
    s = names[-1]
    for k, n in enumerate(reversed(names[:-1])):
        s = '%s ++ (%s)' % (n, s) if close or k else '%s ++ %s' % (n, s)
    return s


def chain(first, names, last=None):
    s = last or names[-1]
    for n in reversed(names if last else names[:-1]):
        s = '%s %s (%s)' % (first, n, s)
    return s


def lists(n, size):
    return [list(range(a, min(a + size, n))) for a in range(0, n, size)]


def compute(job):
    return records.packed(getattr(records, job[0])(*job[1:]))


def all_numbers(jobs, processes):
    if processes > 1 and len(jobs) > 20:
        with multiprocessing.Pool(processes) as p:
            return p.map(compute, jobs, chunksize=10)
    return [compute(j) for j in jobs]


class Tree:
    """reads a tree out of its letters: paths of the records and of the holes"""

    def __init__(self, text, starts):
        self.text, self.at, self.paths, self.holes = text, 0, [], []
        self.trees = [self.read(s) for s in starts]
        assert self.at == len(text)

    def read(self, path):
        k = self.text[self.at]
        self.at += 1
        if k in '.h':
            (self.paths if k == '.' else self.holes).append(path)
            return k, len(self.paths) - 1
        return (k,) if k == 'x' else (k, [self.read('%s%s%d' % (path, k, c)) for c in range(2 if k == 'W' else 4)])


class Circle:
    def __init__(self, package, cell, i, j, form, sheets, trees):
        self.package, self.cell, self.i, self.j, self.form = package, int(cell), int(i), int(j), form
        self.sheets = [int(v) for v in sheets.split(',')]
        self.tc = 36 + self.cell
        self.name = 'T%di%sj%s' % (self.tc, i, j)
        self.space = 'SlotA1.%s.%s' % (package, self.name)
        t = Tree(trees, ['A%d%d' % (r // 4, r % 4) for r in range(16)])
        self.trees, n = t.trees, len(t.paths)
        self.paths = t.paths[::-1]                      # the first piece is the last one of the trees
        self.lists = lists(n, 10)
        self.rp = records.radius(self.cell)
        self.place = '(rootPcG %d %s %s)' % (self.tc, i, j)

    def kinds(self):
        return ['D', 'A', 'B'] + ['C%d' % c for c in range(len(self.lists))]

    def term(self, t):
        return '(.leaf %d)' % (len(self.paths) - 1 - t[1]) if t[0] == '.' else '(.%s %s)' % (SPLIT[t[0]], ' '.join(map(self.term, t[1])))

    def D(self, processes):
        _, _, _, o, p, _ = records.base_box(4, self.cell, self.i, self.j)
        numbers = all_numbers([('circle', 4, self.cell, self.i, self.j, q, self.sheets, self.rp) for q in self.paths], processes)
        t = ['import SlotA1.FahF5Tree', 'import SlotA1.FahG6Defs', ''] + HEAD + [
            "/-! # %sD (slotAlg1 fah_emit_f5_v1): kind-F base (tc %d, i %d, j %d), om centre (%s, %s), %d piece records (deliver_v424), %d chunks of 10, 16 arc trees, R' = %d/%d. -/"
            % (self.space, self.tc, self.i, self.j, o, p, len(self.paths), len(self.lists), self.rp.numerator, self.rp.denominator), '', 'namespace ' + self.space, '', OPEN, '']
        for k, (w, n) in enumerate(numbers):
            t += ['/-- %s -/' % self.paths[k], 'noncomputable def r%d : Nat × Nat := (%d, 0x%x)' % (k, w, n)]
        t.append('')
        t += ['noncomputable def L%d : List (Nat × Nat) := [%s]' % (c, ', '.join('r%d' % k for k in own)) for c, own in enumerate(self.lists)]
        return t + ['noncomputable def L : List (Nat × Nat) := ' + nested(['L%d' % c for c in range(len(self.lists))], '++', True), '',
                    'def roots : List FTreeF := [%s]' % ', '.join(map(self.term, self.trees)), '', 'def Rp : Int := %d' % int(self.rp * SC), '',
                    'def K (b : Nat) : Int × Int × Int × Int × Int := ([%s] : List (Int × Int × Int × Int × Int)).getD b (0, 0, 0, 0, 0)'
                    % ', '.join('(%s)' % ', '.join('(%d)' % v for v in self.sheets[5 * b:5 * b + 5]) for b in range(8)), '', 'end ' + self.space, '']

    def C(self, c):
        own = self.lists[c]
        k = self.form == 'k'
        return ['import %sD' % self.space, 'import SlotA1.FahF5All'] + (['import SPSP4.SlotKV1'] if k else []) + [''] + HEAD + ['namespace ' + self.space, '', OPEN, ''] + [
            ('theorem ok_%d : f5PieceOK r%d = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)' if k else 'theorem ok_%d : f5PieceOK r%d = true := by decide +kernel') % (r, r) for r in own] + [
            '', 'theorem l%d_ok : L%d.all f5PieceOK = true := %s' % (c, c, chain('SlotA1.F5.all_cons_of', ['ok_%d' % r for r in own], 'SlotA1.F5.all_nil_of _')), '', 'end ' + self.space, '']

    def B(self):
        return ['import %sD' % self.space, ''] + HEAD + ['namespace ' + self.space, '', OPEN, '',
                'theorem tree_ok : fBaseTreeOK L Rp %s rootH4 roots = true := by decide +kernel' % self.place, '',
                'theorem rad_ok : fRadOK Rp %s rootH4 = true := by decide +kernel' % self.place, '',
                'theorem sheets_ok : allB 8 (fun b => fSheetOK L b (K b) Rp) = true := by decide +kernel', '',
                'end ' + self.space, ''] + ['#print axioms %s.%s' % (self.space, n) for n in ('tree_ok', 'rad_ok', 'sheets_ok')] + ['']

    def A(self):
        n = range(len(self.lists))
        return ['import %sD' % self.space] + ['import %sC%d' % (self.space, c) for c in n] + ['import %sB' % self.space, 'import SlotA1.FahF5All', ''] + HEAD + [
            'namespace ' + self.space, '', OPEN, '', 'theorem pieces_ok : L.all f5PieceOK = true := %s' % chain('SlotA1.F5.all_append_of', ['l%d_ok' % c for c in n]), '',
            '/-- the F part of `G6Data.BaseOK` for base (%d, %d, %d) -/' % (self.tc, self.i, self.j),
            'theorem f_ok : L.all f5PieceOK = true ∧ fBaseTreeOK L Rp %s rootH4 roots = true ∧' % self.place,
            '    fRadOK Rp %s rootH4 = true ∧ ∀ b < 8, fSheetOK L b (K b) Rp = true :=' % self.place,
            '  ⟨pieces_ok, tree_ok, rad_ok, fun b hb => allB_spec 8 _ sheets_ok b hb⟩', '', 'end ' + self.space, '', '#print axioms %s.f_ok' % self.space, '']

    def write(self, kind, processes=1):
        t = self.D(processes) if kind == 'D' else self.C(int(kind[1:])) if kind[0] == 'C' else getattr(self, kind)()
        return '\n'.join(t)


def whole(s):
    if s == '0':
        return 0
    a, z = s.lstrip('-').split('.')
    v = int(a, 16) << int(z)
    return -v if s[0] == '-' else v


class Tube:
    def __init__(self, package, tc, base, sheet, form, square, tree, letters, numbers):
        self.package, self.tc, self.base, self.b, self.form = package, int(tc), base, int(sheet), form
        self.cell = self.tc - 36
        self.square = [int(v) for v in square.split(',')]
        kk = 4 if self.cell == 0 else 3
        self.i, self.j = divmod(int(base), 2 * kk)
        self.beta = SIGNS[self.b]
        self.signs = [1 if c == '+' else -1 for c in self.beta]
        self.name = 'T%sb%s%s' % (tc, base, self.beta.replace('+', 'p').replace('-', 'm'))
        self.space = 'SlotA1.%s.%s' % (package, self.name)
        t = Tree(tree, [''])
        self.tree, self.paths, self.holes, self.outside = t.trees[0], t.paths, t.holes, tree.count('x')
        v = iter([whole(s) for s in numbers.split()])
        self.codes = []
        for c in letters:
            if c in 'ud':
                self.codes.append((0, 0, 0, SC if c == 'u' else -SC))
            elif c in 'klm':
                self.codes.append((0, 'klm'.index(c), next(v), next(v)))
            else:
                self.codes.append((2 if c == 'e' else 3, next(v), next(v), 0))
        self.lists = lists(len(self.paths), 20)
        _, _, _, o, p, _ = records.base_box(4, self.cell, self.i, self.j)
        self.place = 'rootPc4 %d %s %s' % (self.tc, lint(int(o * SC)), lint(int(p * SC)))
        self.file = 't_4_%d_b%s_%s.jsonl' % (self.cell, base, self.beta)

    def kinds(self):
        return ['D', 'A'] + ['C%d' % c for c in range(len(self.lists))]

    def term(self, t):
        if t[0] == '.':
            return '(.leaf %d)' % t[1]
        return '(.out 2)' if t[0] == 'x' else '.hole' if t[0] == 'h' else '(.split %d %s)' % (' OP'.index(t[0]), ' '.join(map(self.term, t[1])))

    def numbers(self, paths, codes, processes):
        return all_numbers([('tube', 4, self.cell, self.i, self.j, self.signs, p, self.square, c) for p, c in zip(paths, codes)], processes)

    def D(self, processes):
        t = ['import SlotA1.FahT4TreeDefs', ''] + HEAD_T + [
            '/-! # %sD (slotAlg1 fah_emit_k4_v1): data of %s (kind T, tc %d, base %d, sheet %s = b %d; %d data leaves, %d OUT C, %d holes; %d chunks of 20; root box standard). -/'
            % (self.space, self.file, self.tc, int(self.base), self.beta, self.b, len(self.paths), self.outside, len(self.holes), len(self.lists)),
            '', 'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '']
        t += ['noncomputable def r%d : Nat × Nat := (%d, 0x%x)' % (k, w, n) for k, (w, n) in enumerate(self.numbers(self.paths, self.codes, processes))]
        t += ['noncomputable def L%d : List (Nat × Nat) := [%s]' % (c, ', '.join('r%d' % r for r in own)) for c, own in enumerate(self.lists)]
        return t + ['noncomputable def L : List (Nat × Nat) := ' + (nested(['L%d' % c for c in range(len(self.lists))], '++', False) if self.lists else '[]'), '',
                    'def T : FTree := ' + self.term(self.tree), '', 'def Tb : Int × Int × Int := (%s)' % ', '.join(map(lint, self.square)), '', 'end ' + self.space, '']

    def C(self, c):
        own = self.lists[c]
        k = self.form == 'k'
        return ['import %sD' % self.space, 'import SlotA1.FahT4All'] + (['import SPSP4.SlotKV1'] if k else []) + [''] + HEAD_T + ['namespace ' + self.space, '', OPEN, ''] + [
            ('theorem leaf_%d : tbLeafOKP3 r%d = true := SPSP4.SlotK.tbLeafOKP3_of_K (by decide +kernel)' if k else 'theorem leaf_%d : tbLeafOKP3 r%d = true := by decide +kernel') % (r, r) for r in own] + [
            '', 'theorem l%d_ok : tbLeafsOK L%d = true := %s' % (c, c, chain('SlotA1.K4.all_cons_of', ['leaf_%d' % r for r in own], 'SlotA1.K4.all_nil_of _')), '', 'end ' + self.space, '']

    def A(self):
        n, b, q = range(len(self.lists)), self.b, self.place
        return ['import %sD' % self.space] + ['import %sC%d' % (self.space, c) for c in n] + ['import SlotA1.FahT4Tree', 'import HA1.GK.AC.FahAll', ''] + HEAD_T + [
            'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '', 'theorem tree_ok : ftree4B %d Tb L T (%s) rootH4 = true := by decide +kernel' % (b, q), '',
            'theorem leaves_ok : tbLeafsOK L = true := %s' % (chain('all_append_of', ['l%d_ok' % c for c in n]) if self.lists else 'rfl'), '',
            'theorem hlo : 0 ≤ (%s) 1 - rootH4 1 := %s' % (q, q.replace('rootPc4', 'rootPc4_lo')), '', "/-- the kind-4 cover of the tree's root box (`tbTree_cover`) -/",
            'theorem cover (p : Nat → ℝ) (hp : inBox 4 (%s) rootH4 p) :' % q,
            '    (∃ r ∈ L, tbLeafOKP3 r = true ∧ skS0 r = betaS0 %d ∧ skS3 r = betaS3 %d ∧ skS4 r = betaS4 %d ∧' % (b, b, b),
            '        inBox 4 (slPc r) (slH r) p ∧ fld r 276 = Tb.1 ∧ fld r 277 = Tb.2.1 ∧ fld r 278 = Tb.2.2) ∨', '      81 < 4 * (p 2 ^ 2 + p 3 ^ 2) * p 1 ^ 2 ∨',
            "      (%d = 0 ∧ ∃ pc' h' : Nat → Int, inBox 4 pc' h' p ∧ h' 0 ≤ SC / 64 ∧ h' 2 ≤ SC / 256 ∧ h' 3 ≤ SC / 256 ∧" % b,
            "        ((List.range 4).map pc', (List.range 4).map h') ∈ holesOf 2 T (%s) rootH4) :=" % q,
            '  tbTree_cover %d Tb L T (%s) rootH4 tree_ok leaves_ok hlo p hp' % (b, q), '', 'end ' + self.space, '', '#print axioms %s.cover' % self.space, '']

    write = Circle.write


class Hole:
    """the holes of a tree of tubes"""

    def __init__(self, tree, form):
        self.t, self.form = tree, form
        self.name = 'H' + tree.name
        self.space = 'SlotA1.K4H.' + self.name
        self.lists = lists(len(tree.holes), 20)

    kinds = Tube.kinds

    def D(self, processes):
        t = self.t
        s = ['import SlotA1.FahT4TreeDefs', 'import %sD' % t.space, ''] + HEAD_T + [
            '/-! # %sD (slotAlg1 fah_emit_k4hole_v1): %d hole records of %s (kind T, tc %d, base %d, sheet %s); tree %s.T. -/' % (self.name, len(t.holes), t.file, t.tc, int(t.base), t.beta, t.space),
            '', 'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '']
        s += ['noncomputable def h%d : Nat × Nat := (%d, 0x%x)' % (k, w, n) for k, (w, n) in enumerate(t.numbers(t.holes, [(9, 0, 0, 0)] * len(t.holes), processes))]
        s += ['noncomputable def LH%d : List (Nat × Nat) := [%s]' % (c, ', '.join('h%d' % r for r in own)) for c, own in enumerate(self.lists)]
        return s + ['noncomputable def LH : List (Nat × Nat) := ' + nested(['LH%d' % c for c in range(len(self.lists))], '++', False), '', 'end ' + self.space, '']

    def C(self, c):
        own = self.lists[c]
        k = self.form == 'k'
        return ['import %sD' % self.space, 'import SlotA1.FahT4All', 'import SlotA1.FahT4Hole'] + (['import SPSP4.SlotHoleKV1'] if k else []) + [''] + HEAD_T + ['namespace ' + self.space, '', OPEN, ''] + [
            ('theorem hole_%d : tbHoleOKP3 h%d = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)' if k else 'theorem hole_%d : tbHoleOKP3 h%d = true := by decide +kernel') % (r, r) for r in own] + [
            '', 'theorem lh%d_ok : LH%d.all tbHoleOKP3 = true := %s' % (c, c, chain('SlotA1.K4.all_cons_of', ['hole_%d' % r for r in own], 'SlotA1.K4.all_nil_of _')), '', 'end ' + self.space, '']

    def A(self):
        t, n, b, q = self.t, range(len(self.lists)), self.t.b, self.t.place
        return ['import %sD' % self.space] + ['import %sC%d' % (self.space, c) for c in n] + ['import SlotA1.FahT4Hole', 'import SlotA1.FahF5All', ''] + HEAD_T + [
            'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '', 'theorem lh_ok : LH.all tbHoleOKP3 = true := %s' % chain('SlotA1.F5.all_append_of', ['lh%d_ok' % c for c in n]), '',
            'theorem recs_ok : holeRecsOK %d %s.Tb LH %s.T (%s) rootH4 = true := by decide +kernel' % (b, t.space, t.space, q), '',
            '/-- `HoleZ` (the tube zero, `w2 ∈ T_b`) on every hole box of the tree -/',
            'theorem holes_z : ∀ hb ∈ holesOf 2 %s.T (%s) rootH4, HoleZ (betaS0 %d) (betaS3 %d) (betaS4 %d) %s.Tb' % (t.space, q, b, b, b, t.space),
            '    (fun t => hb.1.getD t 0) (fun t => hb.2.getD t 0) :=', '  holes_holeZ %d %s.Tb LH lh_ok %s.T (%s) rootH4 recs_ok' % (b, t.space, t.space, q), '',
            'end ' + self.space, '', '#print axioms %s.holes_z' % self.space, '']

    write = Circle.write


def read(table):
    p = os.path.join(DATA, table)
    return [l.rstrip('\n').split('\t') for l in (lzma.open(p, 'rt') if p.endswith('.xz') else open(p))]


def units(space=None):
    """circles, tubes and holes; space: only the one of this name"""
    want = lambda s: space is None or s == space
    for r in read('circles.xz'):
        if want('SlotA1.%s.T%di%sj%s' % (r[0], 36 + int(r[1]), r[2], r[3])):
            yield Circle(*r)
    holes = {(r[0], r[1]): r for r in read('holes.tsv')}
    for r in read('tubes.xz'):
        h = holes.get((r[1], r[2])) if r[3] == '0' else None
        s = 'T%sb%s%s' % (r[1], r[2], SIGNS[int(r[3])].replace('+', 'p').replace('-', 'm'))
        if want('SlotA1.%s.%s' % (r[0], s)):
            yield Tube(*r)
        if h and h[2] == r[0] and want('SlotA1.K4H.H' + s):
            yield Hole(Tube(*r), h[3])


def save(out, name, text):
    p = os.path.join(out, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d.part' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    os.replace(q, p)


def one(a):
    unit, kinds, out = a
    r = []
    for k in kinds:
        t = unit.write(k)
        if out:
            save(out, unit.space + k, t)
        r.append((unit.space + k, hashlib.sha256(t.encode()).hexdigest()))
    return r


def jobs():
    for u in units():
        yield u, ['D']
        yield u, u.kinds()[1:]


def main(a):
    n = lambda k: int(a[k]) if len(a) > k else min(16, os.cpu_count() or 1)
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None
        with multiprocessing.Pool(n(2) if out else n(1)) as p:
            for r in p.imap_unordered(one, ((u, k, out) for u, k in jobs())):
                if not out:
                    print('\n'.join('\t'.join(x) for x in r), flush=True)
        return
    m = re.fullmatch(r'(.*?\d+(?:j\d+|[pm]{3}))([ABD]|C\d+)?', a[0])
    u = next(units(m.group(1)), None) if m else None
    kinds = [k for k in u.kinds() if m.group(2) in (None, k)] if u else []
    if not kinds:
        sys.exit('no such module here: ' + a[0])
    for k in kinds:
        save(a[1], u.space + k, u.write(k, n(2)))


if __name__ == '__main__':
    if len(sys.argv) < 2 or len(sys.argv) < 3 and sys.argv[1] != '--sums':
        sys.exit(__doc__)
    main(sys.argv[1:])
