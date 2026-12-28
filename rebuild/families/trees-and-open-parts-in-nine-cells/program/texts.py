"""texts.py MODULE OUT [PROCESSES]      the Lean text of one module, below the folder OUT; without the kind at its end (D, A, L, C<number>) all files of that tree
texts.py --all OUT [PROCESSES]         all of them
texts.py --sums [PROCESSES]            writes nothing, prints module and SHA-256 of every text

TREES       FAH1.T5C5<cell>.T<45 + cell>b<base><signs><kind>       (signs p and m for + and -)
  D the boxes of the leaves, the tree, the square in which w2 lies;  A the kernel tests the tree;  L every leaf has its theorem in the file PTMFahTTMLeaf_t5<cell>_b<base>_<signs>_g<number>_v1, 100 leaves a file
OPEN PARTS  FAH1.K5H.HT<45 + cell>b<base>ppp<kind>
  D the numbers of the tubes over the boxes that a tree leaves open;  C<c> the kernel tests twenty of them;  A all together
JOINS       FAH1.G5<cell>.*                                          kept as they are

data/trees.xz:   cell, base, sheet 0 to 7, end of the name of the search file, the square, the tree
data/holes.tsv:  45 + cell, base, form of the test (k or -), how many
data/joins.xz:   the texts of the joins one behind the other, each after a line %%% and its name
In a tree O and P are a split with its four children after it (O: of omega, P: of u and xi), . a leaf, x a box that lies outside, h a box that stays open."""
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
HEAD = ['set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
HEAD_H = ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000', '']
OPEN = 'open HA1.GK HA1.GK.ACR'


def nested(names, op=' ++ '):
    """a ++ (b ++ (c ++ d)): the last one without brackets of its own"""
    s = names[-1]
    for k, n in enumerate(reversed(names[:-1])):
        s = n + op + ('(%s)' % s if k else s)
    return s


def chain(first, names, last=None):
    s = last or names[-1]
    for n in reversed(names if last else names[:-1]):
        s = '%s %s (%s)' % (first, n, s)
    return s


def lists(n, size):
    return [list(range(a, min(a + size, n))) for a in range(0, n, size)]


def compute(job):
    return records.packed(records.tube(*job))


class Tree:
    def __init__(self, cell, base, sheet, end, square, letters):
        self.cell, self.base, self.b, self.end, self.letters = int(cell), base, int(sheet), '' if end == '-' else end, letters
        self.square = [int(v) for v in square.split(',')]
        self.tc = 45 + self.cell
        self.beta = SIGNS[self.b]
        self.signs = [1 if c == '+' else -1 for c in self.beta]
        self.sss = self.beta.replace('+', 'p').replace('-', 'm')
        self.name = 'T%db%s%s' % (self.tc, base, self.sss)
        self.space = 'FAH1.T5C5%d.%s' % (self.cell, self.name)
        self.i, self.j = divmod(int(base), 2 * (4 if self.cell == 0 else 3))
        self.file = 't_5_%d_b%s_%s%s.jsonl' % (self.cell, base, self.beta, self.end)
        self.box = records.base_box(5, self.cell, self.i, self.j)
        self.at, self.paths, self.holes = 0, [], []
        self.term = self.read('')
        assert self.at == len(letters)
        self.outside = letters.count('x')
        self.place = [int(self.box[3] * SC), int(self.box[4] * SC)]

    def read(self, path):
        k = self.letters[self.at]
        self.at += 1
        if k == '.':
            self.paths.append(path)
            return '(.leaf %d)' % (len(self.paths) - 1)
        if k == 'h':
            self.holes.append(path)
            return '.hole'
        return '(.out 2)' if k == 'x' else '(.split %d %s)' % (' OP'.index(k), ' '.join(self.read('%s%s%d' % (path, k, c)) for c in range(4)))

    def kinds(self):
        return ['D', 'A', 'L']

    def D(self, processes):
        t = ['import SlotA1.FahTTMTree', ''] + HEAD + ['/-! # %sD (slotAlg1 fah_emit_ttm_v1): row-5 T_TM tree %s (cell (5,%d), base b%s = (%d, %d), sheet %s): %d box records, %d out, %d holes. -/'
                                                      % (self.name, self.file, self.cell, self.base, self.i, self.j, self.beta, len(self.paths), self.outside, len(self.holes)),
                                                      '', 'namespace ' + self.space, '', OPEN, '']
        for k, p in enumerate(self.paths):
            u, x, h, o, q, g, _, _ = records.leaf_box(self.box + (0, 0), p)
            n = 0
            for v in reversed([4] + self.signs + [int(c * SC) for c in (u, x, o, q, h, h, g, g)]):
                n = n << 88 | v + (1 << 87)
            t.append('def r%d : Nat × Nat := (88, 0x%x)' % (k, n))
        t.append('')
        parts = lists(len(self.paths), 64) or [[]]
        t += ['def L%d : List (Nat × Nat) := [%s]' % (c, ', '.join('r%d' % k for k in own)) for c, own in enumerate(parts)]
        return t + ['', 'def LB : List (Nat × Nat) := ' + nested(['L%d' % c for c in range(len(parts))]), '', 'def T : FTree := ' + self.term, '',
                    'def Tb : Int × Int × Int := (%d, %d, %d)' % tuple(self.square), '', 'end ' + self.space, '']

    def A(self):
        return ['import %sD' % self.space, ''] + HEAD + ['/-! # %sA (slotAlg1 fah_emit_ttm_v1): the T_TM tree check of %s. -/' % (self.name, self.name), '', 'namespace ' + self.space, '', OPEN, '',
                'theorem tree_ok : ftreeTMB %d LB T (rootPc4 %d (%d) (%d)) rootH4 = true := by decide +kernel' % (self.b, self.tc, self.place[0], self.place[1]), '',
                'end ' + self.space, '', '#print axioms %s.tree_ok' % self.space, '']

    def L(self):
        n, where = len(self.paths), 't5%d_b%s_%s_g' % (self.cell, self.base, self.sss)
        b = '(betaS0 %d) (betaS3 %d) (betaS4 %d) Tb' % (self.b, self.b, self.b)
        t = ['import %sD' % self.space] + ['import PTMFahTTMLeaf_%s%03d_v1' % (where, g) for g in range((n + 99) // 100)] + [''] + HEAD + [
            '/-! # %sL (slotAlg1 fah_emit_ttm_v1): TTMLeavesL of %s from the emitter-v9 leaf theorems F_<path> (%d of %d records). -/' % (self.name, self.name, n, n), '',
            'namespace ' + self.space, '', OPEN, '']
        parts = lists(n, 64) or [[]]
        for c, own in enumerate(parts):
            s = 'trivial'
            for k in reversed(own):
                s = '⟨tubeFact_congr _ _ _ _ _ _ _ _ (by decide +kernel) PTMFahTTM.%s%03d.F_%s, %s⟩' % (where, k // 100, self.paths[k] or 'R', s)
            t += ['theorem lv%d : TTMLeavesL %s L%d := by' % (c, b, c), '  unfold L%d' % c, '  exact ' + s, '']
        s = '(lv%d)' % (len(parts) - 1)
        for c in range(len(parts) - 2, -1, -1):
            s = '(TTMLeavesL_append _ _ _ _ _ _ (lv%d) %s)' % (c, s)
        return t + ['/-- the leaf family of the whole tree -/', 'theorem leaves : TTMLeaves %s LB := by' % b, '  apply ttmLeaves_of_L', '  unfold LB', '  exact ' + s, '', 'end ' + self.space, '']

    def write(self, kind, processes=1):
        t = self.D(processes) if kind == 'D' else self.C(int(kind[1:])) if kind[0] == 'C' else getattr(self, kind)()
        return '\n'.join(t)


class Open:
    """the tubes over the boxes that a tree leaves open"""

    def __init__(self, tree, form):
        self.t, self.form = tree, form
        self.name = 'H' + tree.name
        self.space = 'FAH1.K5H.' + self.name
        self.lists = lists(len(tree.holes), 20)
        self.place = 'rootPc4 %d %s' % (tree.tc, ' '.join('(%d)' % v if v < 0 else '%d' % v for v in tree.place))

    def kinds(self):
        return ['D', 'A'] + ['C%d' % c for c in range(len(self.lists))]

    def D(self, processes):
        t = self.t
        jobs = [(5, t.cell, t.i, t.j, t.signs, p, t.square, (9, 0, 0, 0)) for p in t.holes]
        if processes > 1 and len(jobs) > 20:
            with multiprocessing.Pool(processes) as p:
                numbers = p.map(compute, jobs, chunksize=10)
        else:
            numbers = [compute(j) for j in jobs]
        s = ['import SlotA1.FahT4TreeDefs', 'import %sD' % t.space, ''] + HEAD_H + [
            '/-! # %sD (slotAlg1 fah_emit_k4hole_v1): %d hole records of %s (kind T, tc %d, base %d, sheet %s); tree %s.T. -/' % (self.name, len(t.holes), t.file, t.tc, int(t.base), t.beta, t.space),
            '', 'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '']
        s += ['noncomputable def h%d : Nat × Nat := (%d, 0x%x)' % (k, w, n) for k, (w, n) in enumerate(numbers)]
        s += ['noncomputable def LH%d : List (Nat × Nat) := [%s]' % (c, ', '.join('h%d' % r for r in own)) for c, own in enumerate(self.lists)]
        return s + ['noncomputable def LH : List (Nat × Nat) := ' + nested(['LH%d' % c for c in range(len(self.lists))]), '', 'end ' + self.space, '']

    def C(self, c):
        own, k = self.lists[c], self.form == 'k'
        return ['import %sD' % self.space, 'import SlotA1.FahT4All', 'import SlotA1.FahT4Hole'] + (['import SPSP4.SlotHoleKV1'] if k else []) + [''] + HEAD_H + ['namespace ' + self.space, '', OPEN, ''] + [
            ('theorem hole_%d : tbHoleOKP3 h%d = true := SPSP4.SlotK.tbHoleOKP3_of_K (by decide +kernel)' if k else 'theorem hole_%d : tbHoleOKP3 h%d = true := by decide +kernel') % (r, r) for r in own] + [
            '', 'theorem lh%d_ok : LH%d.all tbHoleOKP3 = true := %s' % (c, c, chain('SlotA1.K4.all_cons_of', ['hole_%d' % r for r in own], 'SlotA1.K4.all_nil_of _')), '', 'end ' + self.space, '']

    def A(self):
        t, n, b, q = self.t, range(len(self.lists)), self.t.b, self.place
        return ['import %sD' % self.space] + ['import %sC%d' % (self.space, c) for c in n] + ['import SlotA1.FahT4Hole', 'import SlotA1.FahF5All', ''] + HEAD_H + [
            'namespace ' + self.space, '', OPEN + ' L8B.F1.Iv', '', 'theorem lh_ok : LH.all tbHoleOKP3 = true := %s' % chain('SlotA1.F5.all_append_of', ['lh%d_ok' % c for c in n]), '',
            'theorem recs_ok : holeRecsOK %d %s.Tb LH %s.T (%s) rootH4 = true := by decide +kernel' % (b, t.space, t.space, q), '',
            '/-- `HoleZ` (the tube zero, `w2 ∈ T_b`) on every hole box of the tree -/',
            'theorem holes_z : ∀ hb ∈ holesOf 2 %s.T (%s) rootH4, HoleZ (betaS0 %d) (betaS3 %d) (betaS4 %d) %s.Tb' % (t.space, q, b, b, b, t.space),
            '    (fun t => hb.1.getD t 0) (fun t => hb.2.getD t 0) :=', '  holes_holeZ %d %s.Tb LH lh_ok %s.T (%s) rootH4 recs_ok' % (b, t.space, t.space, q), '',
            'end ' + self.space, '', '#print axioms %s.holes_z' % self.space, '']

    write = Tree.write


class Join:
    def __init__(self, space, text):
        self.space, self.text = space, text

    def kinds(self):
        return ['']

    def write(self, kind, processes=1):
        return self.text


def units(space=None):
    want = lambda s: space is None or s == space
    holes = {tuple(l.split('\t')[:2]): l.split('\t')[2] for l in open(os.path.join(DATA, 'holes.tsv'))}
    for l in lzma.open(os.path.join(DATA, 'trees.xz'), 'rt'):
        r = l.rstrip('\n').split('\t')
        n = 'T%db%s%s' % (45 + int(r[0]), r[1], SIGNS[int(r[2])].replace('+', 'p').replace('-', 'm'))
        if want('FAH1.T5C5%s.%s' % (r[0], n)):
            yield Tree(*r)
        f = holes.get((str(45 + int(r[0])), r[1])) if r[2] == '0' else None
        if f and want('FAH1.K5H.H' + n):
            yield Open(Tree(*r), f)
    for t in lzma.open(os.path.join(DATA, 'joins.xz'), 'rt', encoding='utf-8', newline='\n').read().split('%%% ')[1:]:
        n, s = t.split('\n', 1)
        if want(n):
            yield Join(n, s)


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
    return ((u, u.kinds(), None) for u in units())


def main(a):
    n = lambda k: int(a[k]) if len(a) > k else min(16, os.cpu_count() or 1)
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None
        with multiprocessing.Pool(n(2) if out else n(1)) as p:
            for r in p.imap_unordered(one, ((u, k, out) for u, k, _ in jobs())):
                if not out:
                    print('\n'.join('\t'.join(x) for x in r), flush=True)
        return
    m = re.fullmatch(r'(.*b\d\d[pm]{3})([DAL]|C\d+)?', a[0])
    space, kind = (m.group(1), m.group(2)) if m else (a[0], '')
    u = next(units(space), None)
    kinds = [k for k in u.kinds() if kind in (None, k)] if u else []
    if not kinds:
        sys.exit('no such module here: ' + a[0])
    for k in kinds:
        save(a[1], u.space + k, u.write(k, n(2)))


if __name__ == '__main__':
    if len(sys.argv) < 2 or len(sys.argv) < 3 and sys.argv[1] != '--sums':
        sys.exit(__doc__)
    main(sys.argv[1:])
