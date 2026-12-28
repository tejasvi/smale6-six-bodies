"""texts.py MODULE OUT [PROCESSES]: writes the Lean text of MODULE to OUT/<its path>.lean ; without the kind at its end all files of the base

Modules  FAH1.F5C5<cell>.T<45 + cell>i<i>j<j><kind>  with the kinds
  DR<g>  64 lists of 50 records each: the numbers (records.py)          C<c>   the kernel tests the 50 records of list c
  D      the tree of splits, the numbers of the base                    A      all records of the base together
  B      the tree covers the base, the radius, the numbers of the base; in large bases put together from
  PC<k>  parts of the tree    and    SH<g>  the numbers of the base against the records of group g

data/trees.tsv.zst: cell, i, j, largest part of the tree that is tested at once (or - for a tree in one piece), the option
maxRecDepth of file D, the 40 numbers that every record of the base ends with, the 16 trees one behind the other: W P O a split
with its children after it, . a record, x a box that is left out."""
import os, re, subprocess, sys
from multiprocessing import Pool
import records
from records import SC

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
LIST, GROUP, SMALL = 50, 64, 48
SPLIT = {'W': 'splitW', 'P': 'splitP', 'O': 'splitO'}
OPEN = ['open HA1.GK HA1.GK.ACR', '']


def options(depth):
    return ['set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth %d' % depth, '']


def nested(names):
    s = names[-1]
    for k in range(len(names) - 2, -1, -1):
        s = '%s ++ (%s)' % (names[k], s) if k < len(names) - 2 else '%s ++ %s' % (names[k], s)
    return s


def one_by_one(oks):
    s = 'SlotA1.F5.all_nil_of _'
    for ok in reversed(oks):
        s = 'SlotA1.F5.all_cons_of %s (%s)' % (ok, s)
    return s


def appended(oks):
    s = oks[-1]
    for ok in reversed(oks[:-1]):
        s = 'SlotA1.F5.all_append_of %s (%s)' % (ok, s)
    return s


def term(t):
    if t[0] == '.':
        return '(.leaf %d)' % t[1]
    return '.outC' if t[0] == 'x' else '(.%s %s)' % (SPLIT[t[0]], ' '.join(map(term, t[1])))


def count(t):
    return 1 if t[0] == '.' else 0 if t[0] == 'x' else sum(map(count, t[1]))


def compute(job):
    return records.packed(records.record(*job))


class Base:
    def __init__(self, cell, i, j, limit, depth, sheets, trees):
        self.cell, self.i, self.j, self.limit, self.depth, self.trees = cell, i, j, limit, depth, []
        self.sheets = [int(v) for v in sheets.split(',')]
        self.tc = 45 + cell
        self.family = 'FAH1.F5C5%d' % cell
        self.name = 'T%di%dj%d' % (self.tc, i, j)
        self.space = self.family + '.' + self.name
        self.paths = []
        self.at = 0
        self.text = trees
        for r in range(16):
            self.trees.append(self.read('A%d%d' % (r // 4, r % 4)))
        assert self.at == len(trees)
        n = len(self.paths)
        self.lists = [list(range(a, min(a + LIST, n))) for a in range(0, n, LIST)]
        self.groups = [list(range(a, min(a + GROUP, len(self.lists)))) for a in range(0, len(self.lists), GROUP)]
        self.rp = records.radius(cell)
        self.place = '(rootPcG %d %d %d)' % (self.tc, i, j)

    def read(self, path):
        k = self.text[self.at]
        self.at += 1
        if k == '.':
            self.paths.append(path)
            return ('.', len(self.paths) - 1)
        if k == 'x':
            return ('x',)
        return (k, [self.read('%s%s%d' % (path, k, c)) for c in range(2 if k == 'W' else 4)])

    def DR(self, g, processes=1):
        own = [k for c in self.groups[g] for k in self.lists[c]]
        jobs = [(self.cell, self.i, self.j, self.paths[k], self.sheets, self.rp) for k in own]
        if processes > 1:
            with Pool(processes) as p:
                numbers = p.map(compute, jobs, chunksize=20)
        else:
            numbers = map(compute, jobs)
        t = ['import SlotA1.FahF5Tree', 'import SlotA1.FahG6Defs', ''] + options(200000) + [
            '/-! # %sDR%d (slotAlg1 fah_emit_f5_v3): records and chunk lists of chunks %d-%d of kind-F base (tc %d, i %d, j %d). -/'
            % (self.space, g, self.groups[g][0], self.groups[g][-1], self.tc, self.i, self.j), '', 'namespace ' + self.space, ''] + OPEN
        for k, (w, n) in zip(own, numbers):
            t += ['/-- %s -/' % self.paths[k], 'noncomputable def r%d : Nat × Nat := (%d, 0x%x)' % (k, w, n)]
        t.append('')
        for c in self.groups[g]:
            t.append('noncomputable def L%d : List (Nat × Nat) := [%s]' % (c, ', '.join('r%d' % k for k in self.lists[c])))
        return t + ['', 'noncomputable def G%d : List (Nat × Nat) := %s' % (g, nested(['L%d' % c for c in self.groups[g]])), '', 'end ' + self.space, '']

    def D(self):
        _, _, _, o, p, _ = records.base_box(self.cell, self.i, self.j)
        rows = [self.sheets[5 * b:5 * b + 5] for b in range(8)]
        return ['import %sDR%d' % (self.space, g) for g in range(len(self.groups))] + ['import SlotA1.FahF5Tree2', ''] + options(self.depth) + [
            "/-! # %sD (slotAlg1 fah_emit_f5_v3): kind-F base (tc %d, i %d, j %d), om centre (%s, %s), %d piece records in DFS order "
            "of the 16 arc trees, %d chunks of %d in %d groups, R' = %d/%d. -/" % (
                self.space, self.tc, self.i, self.j, o, p, len(self.paths), len(self.lists), LIST, len(self.groups), self.rp.numerator, self.rp.denominator),
            '', 'namespace ' + self.space, ''] + OPEN + [
            'noncomputable def L : List (Nat × Nat) := ' + nested(['G%d' % g for g in range(len(self.groups))]), '',
            'def roots : List FTreeF2 := [%s]' % ', '.join(map(term, self.trees)), '',
            'def Rp : Int := %d' % int(self.rp * SC), '',
            'def K (b : Nat) : Int × Int × Int × Int × Int := ([%s] : List (Int × Int × Int × Int × Int)).getD b (0, 0, 0, 0, 0)'
            % ', '.join('(%s)' % ', '.join('(%d)' % v for v in r) for r in rows), '', 'end ' + self.space, '']

    def C(self, c):
        own = self.lists[c]
        return ['import %sDR%d' % (self.space, c // GROUP), 'import SlotA1.FahF5All', 'import SPSP4.SlotKV1', ''] + options(200000) + ['namespace ' + self.space, ''] + OPEN + [
            'theorem ok_%d : f5PieceOK r%d = true := SPSP4.SlotK.f5PieceOK_of_K (by decide +kernel)' % (k, k) for k in own] + [
            '', 'theorem l%d_ok : L%d.all f5PieceOK = true := %s' % (c, c, one_by_one(['ok_%d' % k for k in own])), '', 'end ' + self.space, '']

    def A(self):
        t = ['import %sD' % self.space] + ['import %sC%d' % (self.space, c) for c in range(len(self.lists))] + [
            'import %sB' % self.space, 'import SlotA1.FahF5All', ''] + options(200000) + ['namespace ' + self.space, ''] + OPEN
        for g, own in enumerate(self.groups):
            t += ['theorem g%d_ok : G%d.all f5PieceOK = true := by' % (g, g), '  unfold G%d' % g, '  exact %s' % appended(['l%d_ok' % c for c in own]), '']
        return t + ['theorem pieces_ok : L.all f5PieceOK = true := by', '  unfold L', '  exact %s' % appended(['g%d_ok' % g for g in range(len(self.groups))]), '',
                    '/-- the F part of `G6Data.BaseOK` for base (%d, %d, %d) -/' % (self.tc, self.i, self.j),
                    'theorem f_ok : L.all f5PieceOK = true ∧ fBaseTreeOK2 L Rp %s rootH4 roots = true ∧' % self.place,
                    '    fRadOK Rp %s rootH4 = true ∧ ∀ b < 8, fSheetOK L b (K b) Rp = true :=' % self.place,
                    '  ⟨pieces_ok, tree_ok, rad_ok, fun b hb => allB_spec 8 _ sheets_ok b hb⟩', '', 'end ' + self.space, '', '#print axioms %s.f_ok' % self.space, '']

    def last_lines(self):
        return ['end ' + self.space, ''] + ['#print axioms %s.%s' % (self.space, n) for n in ('tree_ok', 'rad_ok', 'sheets_ok')] + ['']

    def B(self):
        if self.limit is not None:
            return self.split()['B']
        return ['import %sD' % self.space, 'import SlotA1.FahF5Tree2', ''] + options(200000) + ['namespace ' + self.space, ''] + OPEN + [
            'theorem tree_ok : fBaseTreeOK2 L Rp %s rootH4 roots = true :=' % self.place, '  fBaseTreeOK2_of_F _ _ _ _ _ (by decide +kernel)', '',
            'theorem rad_ok : fRadOK Rp %s rootH4 = true := by decide +kernel' % self.place, '',
            'theorem sheets_ok : allB 8 (fun b => fSheetOK L b (K b) Rp) = true := by decide +kernel', ''] + self.last_lines()

    def split(self):
        """B, PC and SH of a base whose tree is tested in parts"""
        parts, small, glue, number = [], [], [], [0]

        def node(t, q, pc, h, t1, t2, s):
            n = count(t)
            number[0] += 1
            name = 'f%d' % number[0]
            says = 'ftreeFOKF2 Rp %s %s %s %s %s %s %d ((L.drop %d).take %d) = some (%d + %d, [])' % (q, term(t), pc, h, t1, t2, s, s, n, s, n)
            if n <= self.limit or t[0] in '.x':
                (small if n <= SMALL else parts).append((name, says, n))
                return name
            kids = t[1]
            m = [count(k) for k in kids]
            starts = [s + sum(m[:k]) for k in range(len(kids))]
            if t[0] == 'W':
                tm = '((%s + %s) / 2)' % (t1, t2)
                a = node(kids[0], q, pc, h, t1, tm, s)
                b = node(kids[1], q, pc, h, tm, t2, starts[1])
                glue.extend(['theorem %s : %s := by' % (name, says),
                             '  have hh := FAH1.F5Split.splitW_of Rp %s %s %s %s %s %s %s %d %d %d ((L.drop %d).take %d) ((L.drop (%s)).take %d) (by decide) %s %s'
                             % (q, term(kids[0]), term(kids[1]), pc, h, t1, t2, s, starts[1], s + n, s, m[0], '%d + %d' % (s, m[0]), m[1], a, b),
                             '  rw [← FAH1.F5Split.take2 L %d %d %d] at hh' % (s, m[0], m[1]), '  exact hh', ''])
                return name
            dims = '(0, 1)' if t[0] == 'P' else '(2, 3)'
            half = '(childH %s %s)' % (h, dims)
            sub = [node(kids[k], q, '(childPc %s %s %s %d)' % (pc, h, dims, k), half, t1, t2, starts[k]) for k in range(4)]
            glue.extend(['theorem %s : %s := by' % (name, says),
                         '  have hh := FAH1.F5Split.%s_of Rp %s %s %s %s %s %s %s %s %s %d %d %d %d %d %s (by decide) %s'
                         % (SPLIT[t[0]], q, *map(term, kids), pc, h, t1, t2, s, starts[1], starts[2], starts[3], s + n,
                            ' '.join('((L.drop (%s)).take %d)' % (' + '.join(str(x) for x in [s] + m[:k]), m[k]) for k in range(4)), ' '.join(sub)),
                         '  rw [← FAH1.F5Split.take4 L %d %d %d %d %d] at hh' % (s, *m), '  exact hh', ''])
            return name

        sizes = [count(t) for t in self.trees]
        first = [sum(sizes[:r]) for r in range(17)]
        facts = [node(t, '(%d / 4)' % r, self.place, 'rootH4', '(arcLo (%d %% 4))' % r, '(arcHi (%d %% 4))' % r, first[r]) for r, t in enumerate(self.trees)]
        files, own, n = [], [], 0
        for p in parts:
            if own and n + p[2] > self.limit:
                files.append(own)
                own, n = [], 0
            own.append(p)
            n += p[2]
        if own:
            files.append(own)
        start = ['import %sD' % self.space, 'import FAH1.F5SplitV3', ''] + options(2000000)
        out, names = {}, []
        for k, own in enumerate(files):
            t = start + ['/-! # %sPC%d (faceAH1 bsplit_emit_v2): %d subtree pieces, %d records. -/' % (self.name, k, len(own), sum(p[2] for p in own)), '', 'namespace ' + self.space, ''] + OPEN
            for name, says, _ in own:
                t = t + ['theorem %s : %s := by decide +kernel' % (name, says), '']
            out['PC%d' % k] = t + ['end ' + self.space, ''] + ['#print axioms %s.%s' % (self.space, p[0]) for p in own] + ['']
            names.append('PC%d' % k)
        for g in range(len(self.groups)):
            out['SH%d' % g] = start + ['/-! # %sSH%d (faceAH1 bsplit_emit_v2): the 8 sheet tests on record group G%d. -/' % (self.name, g, g), '', 'namespace ' + self.space, ''] + OPEN + [
                'theorem sh%d : allB 8 (fun b => fSheetOK G%d b (K b) Rp) = true := by decide +kernel' % (g, g), '', 'end ' + self.space, '', '#print axioms %s.sh%d' % (self.space, g), '']
            names.append('SH%d' % g)
        rest = lambda k: '[%s]' % ', '.join('roots.getD %d .outC' % r for r in range(k, 16))
        total = first[16]
        t = ['import %s%s' % (self.space, n) for n in names] + [''] + options(2000000) + [
            '/-! # %sB (faceAH1 bsplit_emit_v2, replaces the single-module check): tree_ok, rad_ok, sheets_ok of base (%d, %d, %d), %d records, '
            'from %d piece modules (%d pieces, LIMIT %d), %d inline pieces, %d glue nodes and %d group sheet checks. -/' % (
                self.name, self.tc, self.i, self.j, total, len(files), len(parts), self.limit, len(small), sum(x.startswith('theorem') for x in glue), len(self.groups)), '',
            'namespace ' + self.space, ''] + OPEN
        for name, says, _ in small:
            t += ['theorem %s : %s := by decide +kernel' % (name, says), '']
        t += glue + ['theorem treeF_ok : fBaseTreeOKF2 L Rp %s rootH4 roots = true := by' % self.place,
                     '  apply FAH1.F5Split.fBaseTreeOKF2_of_roots _ _ _ _ _ (by decide) (by decide)',
                     '  have k16 : (frootsF2 Rp %s rootH4 16 [] %d (L.drop %d)).isSome = true := rfl' % (self.place, total, total)]
        for r in range(15, -1, -1):
            s, n = first[r], sizes[r]
            t += ['  have k%d : (frootsF2 Rp %s rootH4 %d %s %d (L.drop %d)).isSome = true :=' % (r, self.place, r, rest(r), s, s),
                  '    FAH1.F5Split.frootsF2_step Rp %s rootH4 %d (roots.getD %d .outC) %s %d %d (L.drop %d) %s' % (self.place, r, r, rest(r + 1), s, n, s, facts[r]),
                  '      (by rw [FAH1.F5Split.drop_drop_eq L %d %d %d (by norm_num)]; exact k%d)' % (s, n, first[r + 1], r + 1)]
        ends = 'sh%d' % (len(self.groups) - 1)
        for g in range(len(self.groups) - 2, -1, -1):
            ends = 'FAH1.F5Split.sheets_append _ _ _ _ sh%d (%s)' % (g, ends)
        out['B'] = t + ['  rw [List.drop_zero] at k0', '  exact k0', '', 'theorem tree_ok : fBaseTreeOK2 L Rp %s rootH4 roots = true :=' % self.place,
                        '  fBaseTreeOK2_of_F _ _ _ _ _ treeF_ok', '', 'theorem rad_ok : fRadOK Rp %s rootH4 = true := by decide +kernel' % self.place, '',
                        'theorem sheets_ok : allB 8 (fun b => fSheetOK L b (K b) Rp) = true := by', '  unfold L', '  exact %s' % ends, ''] + self.last_lines()
        return out

    def kinds(self):
        """the endings of all modules of the base"""
        n = ['DR%d' % g for g in range(len(self.groups))] + ['D', 'A', 'B'] + ['C%d' % c for c in range(len(self.lists))]
        return n + ([k for k in self.split() if k != 'B'] if self.limit is not None else [])

    def write(self, kind, processes=1):
        k, n = re.fullmatch(r'([A-Z]+)(\d*)', kind).groups()
        if k in ('PC', 'SH'):
            t = self.split()[kind] if self.limit is not None else None
        elif n:
            t = self.DR(int(n), processes) if k == 'DR' else self.C(int(n))
        else:
            t = {'A': self.A, 'B': self.B, 'D': self.D}[k]()
        return '\n'.join(t)


def bases(wanted=None):
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'trees.tsv.zst')], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        c, i, j, limit, depth, sheets, trees = line.rstrip('\n').split('\t')
        if wanted is None or wanted == (int(c), int(i), int(j)):
            yield Base(int(c), int(i), int(j), None if limit == '-' else int(limit), int(depth), sheets, trees)
    if p.wait():
        sys.exit('data/trees.tsv.zst could not be read to its end')


def main():
    module, out = sys.argv[1], sys.argv[2]
    processes = int(sys.argv[3]) if len(sys.argv) > 3 else min(16, os.cpu_count() or 1)
    m = re.fullmatch(r'FAH1\.F5C5(\d)\.T(\d+)i(\d+)j(\d+)((?:DR|C|PC|SH)\d+|[ABD])?', module)
    own = list(bases((int(m.group(1)), int(m.group(3)), int(m.group(4))))) if m and int(m.group(2)) == 45 + int(m.group(1)) else []
    kinds = own[0].kinds() if own else []
    if m and m.group(5):
        kinds = [k for k in kinds if k == m.group(5)]
    if not kinds:
        sys.exit('no such module here: ' + module)
    to = os.path.join(out, *own[0].family.split('.'))
    os.makedirs(to, exist_ok=True)
    for k in kinds:
        name = os.path.join(to, own[0].name + k + '.lean')
        with open('%s.%d.part' % (name, os.getpid()), 'w', encoding='utf-8') as f:
            f.write(own[0].write(k, processes))
        os.replace(f.name, name)


if __name__ == '__main__':
    main()
