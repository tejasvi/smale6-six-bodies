"""write_file.py MODULE|all OUT [LANES]: the Lean texts of the package T85G1R1, written below OUT.
data/trees.txt.xz has one line for each of the 32 boxes of masses: its four numbers, its tree in the order top down, first half first (0 to 3 = cut across this side, C = made smaller, L = leaf),
and the weight of every leaf (how long Lean needs for it). Boxes, tests and all numbers are computed again: witnesses.py says for a box which test it passes and with which numbers.
Modules DataGA16S<n>: some subtrees each, packed by their weights. Modules CombGA16S<n>: the upper part of the tree of one box."""
import lzma
import os
import re
import sys
import multiprocessing
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import witnesses as W
PACKAGE, TAG, ROW = 'T85G1R1', 'GA16', 1
UNIT, UNIT_LEAVES, STATEMENT, STATEMENT_LEAVES, MODULE = 240, 24, 500, 32, 800      # largest weight and number of leaves of a subtree and of a statement, largest weight of a module
CONTRACTS, NODES = 48, 240      # largest numbers of steps in one theorem of a Comb module
sys.setrecursionlimit(100000)


# ---- the words of Lean -------------------------------------------------------

def whole(x):
    return '(%d)' % x if x < 0 else '%d' % x


def box(b):
    return '(Box4.mk %s)' % ' '.join('(IIvl.mk %s %s)' % (whole(x), whole(y)) for x, y in b)


def form(t):
    return '(Tm4.mk %s)' % ' '.join(map(whole, t))


def pair(z):
    return '(CTm4.mk %s %s)' % (form(z[0]), form(z[1]))


def forms(name, w):
    return '(%s %s)' % (name, ' '.join(map(form, w)))


def pairs(w):
    return ' '.join(map(pair, w))


def cubes(w):
    return forms('Ir3Wit6.mk', w)


def fifths(w):
    return forms('Ir5Wit6.mk', w)


def matrix(m):
    return '(Mat8.mk %s)' % ' '.join('(Vec8.mk %s)' % ' '.join('(CInt.mk %s %s)' % (whole(x), whole(y)) for x, y in r) for r in m)


def multiplier(w):
    return '(LamWit.mk %s %s %s)' % (cubes(w[0]), w[1], form(w[2]))


def masses(w):
    lam, k, ixs, rs, m = w
    return '(RefMassWit.mk %s %s %s %s %s)' % (multiplier(lam), k, ' '.join(map(str, ixs[:4])), ' '.join(form(r) for r in rs[:4]), form(m))


def inverse(w):
    i, order, r, scale, c, w1, w2, p, linear = w
    return '(SurvRumpWit.mk %s %s %s %s %s %s %s %s %s)' % (i, order, form(r), whole(scale), whole(c), pair(w1), pair(w2), matrix(p), 'true' if linear else 'false')


def smaller(w):
    i, b, m, lam, five, ys, zs, last = w
    return '(SurvContractWit.mk %s %s %s %s %s %s %s %s)' % (i, box(b), masses(m), form(lam), fifths(five), pairs(ys), pairs(zs), 'Option.none' if last is None else '(Option.some %s)' % inverse(last))


def leaf(t):
    k = t[0]
    if k == 'leafO':
        return '(Det8Tree.leafO %s)' % t[1]
    if k == 'leafDzDet':
        return '(Det8Tree.leafDzDet %s)' % cubes(t[1])
    if k == 'leafDzLam':
        return '(Det8Tree.leafDzLam %s)' % multiplier(t[1])
    if k == 'leafDzSign':
        return '(Det8Tree.leafDzSign %s %s)' % (multiplier(t[1]), t[2])
    if k == 'leafPhiRef':
        lam, rs, lo, hi, ws = t[1]
        return '(Det8Tree.leafPhiRef (PhiRefWit.mk %s %s %s %s %s))' % (multiplier(lam), ' '.join(map(whole, rs)), whole(lo), whole(hi), ' '.join(map(whole, ws)))
    if k == 'leafRefT1':
        m, j, us, vs, lo, hi = t[1]
        return '(Det8Tree.leafRefT1 (RefT1Wit.mk %s %s %s %s %s %s))' % (masses(m), j, ' '.join(map(whole, us)), ' '.join(map(whole, vs)), whole(lo), ' '.join(map(whole, hi)))
    m, ys, lam, five, zs, one, two = t[1]
    return '(Det8Tree.leafDet8 (Det8LeafWit.mk %s %s %s %s %s [%s] [%s]))' % (masses(m), pairs(ys), form(lam), fifths(five), pairs(zs), ', '.join(map(inverse, one)), ', '.join(map(smaller, two)))


def end(t):
    if t[0] == 'ofV1':
        return '(DomTree.ofV1 %s)' % leaf(t[1])
    m, lam, five, k, order, c, w1, w2, p, es = t[1]
    return '(DomTree.leafDomDet8 (DomDet8Wit.mk %s %s %s %s %s %s %s %s %s %s))' % (masses(m), form(lam), fifths(five), k, order, whole(c), pair(w1), pair(w2), matrix(p), ' '.join(map(whole, es[:4])))


# ---- the trees ---------------------------------------------------------------

class Tree:
    """nodes in the order top down; for every node its letter, its children, the weight and the number of leaves below it"""

    def __init__(self, line):
        cell, self.letters, weights = line.rstrip('\n').split('\t')
        self.cell = tuple(map(int, cell.split('_')))
        n = len(self.letters)
        self.below, self.weight, self.leaves, self.boxes = [()] * n, [0] * n, [0] * n, {}
        weights = list(map(int, weights.split()))
        stack = []
        for q in range(n - 1, -1, -1):
            c = self.letters[q]
            if c == 'L':
                self.weight[q], self.leaves[q] = weights.pop(), 1
            elif c == 'C':
                a = stack.pop()
                self.below[q], self.weight[q], self.leaves[q] = (a,), self.weight[a] + 2, self.leaves[a]
            else:
                a, b = stack.pop(), stack.pop()
                self.below[q], self.weight[q], self.leaves[q] = (a, b), self.weight[a] + self.weight[b] + 1, self.leaves[a] + self.leaves[b]
            stack.append(q)
        self.parent = [None] * n
        for q, s in enumerate(self.below):
            for a in s:
                self.parent[a] = q
        self.boxes[0] = W.subrootBox4(*self.cell)

    def smaller_box(self, q):
        """the numbers and the smaller box at a node C; how often the box was made smaller just before decides whether it may be tried again"""
        d, a = 0, self.parent[q]
        while a is not None and self.letters[a] == 'C':
            d, a = d + 1, self.parent[a]
        found, less, _ = W.leaf_of_box(ROW, self.box(q), allow_contract=d < 3)
        if found is not None or less is None:
            sys.exit('another number came out in the tree of %s: no smaller box' % (self.cell,))
        return less[1], less[2]

    def box(self, q):
        if q not in self.boxes:
            a = self.parent[q]
            b = self.box(a)
            if self.letters[a] == 'C':
                self.boxes[q] = self.smaller_box(a)[1]
            else:
                s = int(self.letters[a])
                m = (b[s][0] + b[s][1]) // 2
                for n, half in zip(self.below[a], ((b[s][0], m), (m, b[s][1]))):
                    self.boxes[n] = b[:s] + (half,) + b[s + 1:]
        return self.boxes[q]

    def text(self, q):
        """the subtree at q as a term"""
        c = self.letters[q]
        if c == 'L':
            d, a = 0, self.parent[q]
            while a is not None and self.letters[a] == 'C':
                d, a = d + 1, self.parent[a]
            found = W.leaf_of_box(ROW, self.box(q), allow_contract=d < 3)[0]
            if found is None:
                sys.exit('another number came out in the tree of %s: a leaf passes no test' % (self.cell,))
            return end(found)
        if c == 'C':
            three, less = self.smaller_box(q)
            self.boxes[self.below[q][0]] = less
            return '(DomTree.contractDzDet %s %s %s)' % (cubes(three), box(less), self.text(self.below[q][0]))
        return '(DomTree.split %s %s %s)' % (c, self.text(self.below[q][0]), self.text(self.below[q][1]))


def pack(trees):
    """units (subtrees that are one term), statements of them, modules of statements; and for every tree the upper part above its units"""
    units, upper = [], []

    def cut(t, q):
        c = t.letters[q]
        if t.weight[q] <= UNIT and t.leaves[q] <= UNIT_LEAVES or c == 'L':
            units.append((t, q))
            return ('unit', len(units) - 1, 0, 1)
        if c == 'C':
            s = cut(t, t.below[q][0])
            return ('C', q, s, s[-2] + 1, s[-1] + 1)
        a, b = (cut(t, s) for s in t.below[q])
        return (c, q, a, b, a[-2] + b[-2], a[-1] + b[-1] + 1)

    for t in trees:
        upper.append(cut(t, 0))

    def fill(items, limit, most):
        out, now, w, n = [], [], 0, 0
        for x, wx, nx in items:
            if now and (w + wx > limit or n + nx > most):
                out.append((now, w, n))
                now, w, n = [], 0, 0
            now.append(x)
            w, n = w + wx, n + nx
        return out + ([(now, w, n)] if now else [])

    statements = fill([(u, units[u][0].weight[units[u][1]], units[u][0].leaves[units[u][1]]) for u in range(len(units))], STATEMENT, STATEMENT_LEAVES)
    modules = [m[0] for m in fill([(s, s[1], 0) for s in statements], MODULE, 1)]
    place = {u: (n, k, i if len(s[0]) > 1 else -1) for n, m in enumerate(modules) for k, s in enumerate(m) for i, u in enumerate(s[0])}
    return units, upper, modules, place


OPEN = ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxHeartbeats 0', 'open WSPSDet8R015 WSPSR1P230']

FIRST = (1, 6, 8631)      # three files of a first trial have no line on heartbeats


def data_module(n, units, modules):
    name = '%s.Data%sS%04d' % (PACKAGE, TAG, n)
    lines = ['import WSPSR1P230.DomChunkBridgeV1'] + [s for s in OPEN if n not in FIRST or 'Heartbeats' not in s] + ['namespace ' + name]
    for k, (us, _, _) in enumerate(modules[n]):
        t = [units[u] for u in us]
        if len(t) == 1:
            lines.append('theorem b%d : Exists fun t : DomTree => checkDomTree %d %s t = true :=\n  Exists.intro %s (by decide +kernel)' % (k, ROW, box(t[0][0].box(t[0][1])), t[0][0].text(t[0][1])))
        else:
            lines.append('theorem b%d : ExistsDomBoxes 1 [%s] :=\n  Exists.intro [%s] (by decide +kernel)' % (k, ', '.join(box(a.box(q)) for a, q in t), ', '.join(a.text(q) for a, q in t)))
    return name, '\n'.join(lines + ['end ' + name + '\n'])


def upper_module(n, trees, upper, place):
    t, top = trees[n], upper[n]
    name = '%s.Comb%sS%03d' % (PACKAGE, TAG, n)
    lines, count = [], [0]

    def used(r):
        return {place[r[1]][0]} if r[0] == 'unit' else set().union(*(used(s) for s in r[2:-2]))

    def theorem(r, root=False):
        """one theorem for the node r; parts that do not fit get theorems of their own, written before it"""
        own = 'ok_%d_%d_%d_%d_%d' % ((ROW,) + t.cell) if root else 'c%d' % count[0]
        count[0] += not root
        body = []

        def unit(r):
            m, k, i = place[r[1]]
            e = '%s.Data%sS%04d.b%d' % (PACKAGE, TAG, m, k)
            if i < 0:
                return e
            for _ in range(i):
                e = '(exists_tail_of_boxes %s)' % e
            return '(exists_head_of_boxes %s)' % e

        def step(r, below):
            b = box(t.box(r[1]))
            if r[0] == 'C':
                three, less = t.smaller_box(r[1])
                s = 'exists_checkContractDom %d %s %s %s (by decide +kernel) %s' % (ROW, b, box(less), cubes(three), below[0])
            else:
                x = t.box(r[1])[int(r[0])]
                s = 'exists_checkSplit%sDom %d %s %s rfl rfl %s %s' % (r[0], ROW, b, whole((x[0] + x[1]) // 2), below[0], below[1])
            body.append('  have h%d := %s' % (len(body), s))
            return 'h%d' % (len(body) - 1)

        def whole_part(r):
            return unit(r) if r[0] == 'unit' else step(r, [whole_part(s) for s in r[2:-2]])

        def within(r, contracts, nodes):
            if r[0] == 'unit':
                return unit(r), 0, 1
            if r[-2] <= contracts and r[-1] <= nodes:
                return whole_part(r), r[-2], r[-1]
            return theorem(r), 0, 1

        if r[0] == 'unit':
            last = unit(r)
        elif r[0] == 'C':
            last = step(r, [within(r[2], CONTRACTS - 1, NODES - 1)[0]])
        else:
            a, c, k = within(r[2], CONTRACTS // 2, NODES // 2)
            last = step(r, [a, within(r[3], CONTRACTS - c, NODES - k - 1)[0]])
        lines.append('%stheorem %s : Exists fun t : DomTree => checkDomTree %d %s t = true := by' % ('' if root else 'private ', own, ROW, box(t.box(r[1]))))
        lines.extend(body)
        lines.append('  exact ' + last)
        return own

    theorem(top, True)
    imports = sorted('import %s.Data%sS%04d' % (PACKAGE, TAG, m) for m in used(top))
    return name, '\n'.join(['import WSPSR1P230.DomChunkBridgeV1'] + imports + OPEN + ['namespace ' + name] + lines + ['end ' + name + '\n'])


def place_file(out, name, text):
    """in one step, so that a call beside this one never reads half a file"""
    p = os.path.join(out, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
    with open(q, 'w', encoding='ascii', newline='\n') as f:
        f.write(text)
    os.replace(q, p)


def start():
    global TREES, UNITS, UPPER, MODULES, PLACE
    with lzma.open(os.path.join(HERE, '..', 'data', 'trees.txt.xz'), 'rt') as f:
        TREES = [Tree(line) for line in f]
    UNITS, UPPER, MODULES, PLACE = pack(TREES)


def write(job):
    kind, n, out = job
    place_file(out, *(data_module(n, UNITS, MODULES) if kind == 'Data' else upper_module(n, TREES, UPPER, PLACE)))
    return 1


def main():
    module, out = sys.argv[1], sys.argv[2]
    start()
    if module == 'all':
        jobs = [('Comb', n, out) for n in range(len(TREES)) if UPPER[n][0] != 'unit'] + [('Data', n, out) for n in range(len(MODULES))]
        with multiprocessing.get_context('fork').Pool(int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()) as pool:
            print(sum(pool.imap_unordered(write, jobs, chunksize=1)), 'files written')
        return
    m = re.fullmatch(PACKAGE + r'\.(Data|Comb)' + TAG + r'S(\d+)', module)
    if not m or not int(m[2]) < len(MODULES if m[1] == 'Data' else TREES) or module != '%s.%s%sS%0*d' % (PACKAGE, m[1], TAG, 4 if m[1] == 'Data' else 3, int(m[2])):
        sys.exit('not a module of this folder: ' + module)
    write((m[1], int(m[2]), out))


if __name__ == '__main__':
    main()
