"""write_cell.py MODULE OUT          writes OUT/<path of MODULE>.lean
write_cell.py ALL OUT [LANES]     writes all texts
write_cell.py COVER CELL          searches the cover of a cell again and compares it with the table
data/cells.tsv: family and name of the cell, its four bounds (x2 from, to, x3 from, to), the square W3sq of the piece (centre, radius; - where none
is needed), its cover in prefix order: x or y = the box is halved in x2 or x3, the other letters are leaves (numbers_of_a_leaf.py)."""
import os
import sys
from fractions import Fraction
import numbers_of_a_leaf as N
import texts

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
FULL = 48                       # what a file holds, counted by the weight of its leaves


def cells():
    out = {}
    with open(os.path.join(DATA, 'cells.tsv'), encoding='utf-8') as f:
        for l in f:
            if l[0] != '#':
                n, a, b, c, d, square, code = l.rstrip('\n').split('\t')
                out[n] = (tuple(int(Fraction(x) * (1 << 80)) for x in (a, b, c, d)), tuple(int(x) for x in square.split()) if square != '-' else None, code)
    return out


class Cell:
    def __init__(self, name, box, square, code):
        family, self.name = name.split('.')
        self.y, self.box, self.leaves = texts.Family(family[-1], square), box, []
        self.tree, self.proof, end = self.read(code, 0, box)
        assert end == len(code), 'the code of the cover of %s is not one tree' % name
        self.files, now, weight = [], [], 0
        for i, (k, _) in enumerate(self.leaves):
            w = N.WEIGHT[N.KIND[k]]
            if now and weight + w > FULL:
                self.files.append(now)
                now, weight = [], 0
            now.append(i)
            weight += w
        self.files.append(now)

    def read(self, code, p, box):
        k = code[p]
        a, b, c, d = box
        if k in 'xy':
            m = (a + b) // 2 if k == 'x' else (c + d) // 2
            s, q, p = self.read(code, p + 1, (a, m, c, d) if k == 'x' else (a, b, c, m))
            t, r, p = self.read(code, p, (m, b, c, d) if k == 'x' else (a, b, m, d))
            return '(.split%s (%d) %s %s)' % (k.upper(), m, s, t), '⟨%s, %s⟩' % (q, r), p
        i = len(self.leaves)
        self.leaves.append((k, box))
        return '(.leaf (%s))' % self.y.leaf(N.KIND[k], i), 'P%d' % i, p + 1

    def part(self, n):
        f = self.files[n]
        return texts.part(self.y, self.name, n, f[0], f[-1], [t for i in f for t in N.leaf(self.y, i, *self.leaves[i])])

    def whole(self):
        counts = {}
        for k, _ in self.leaves:
            k = N.KIND[k].upper()
            counts[k] = counts.get(k, 0) + 1
        return texts.whole(self.y, self.name, self.box, len(self.files), self.tree, self.proof, counts)


def write(out, name, text):
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.new', 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    os.replace(p + '.new', p)


def job(a):
    out, name, row, n = a
    sys.setrecursionlimit(20000)
    c = Cell(name, *row)
    write(out, name if n is None else '%s_D%02d' % (name, n), c.whole() if n is None else c.part(n))
    return 1


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    module, out = sys.argv[1:3]
    sys.setrecursionlimit(20000)
    T = cells()
    if module == 'COVER':
        c = N.search_cover(texts.Family(out.split('.')[0][-1], T[out][1]), T[out][0])
        print(c)
        sys.exit(0 if c == T[out][2] else 'another cover than in the table')
    if module == 'ALL':
        import multiprocessing
        J = [(out, n, T[n], k) for n in sorted(T) for k in [None] + list(range(len(Cell(n, *T[n]).files)))]
        with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else None) as p:
            print(sum(p.imap_unordered(job, J, 4)), 'texts written')
        return
    n, k = module, None
    if n not in T:
        n, _, k = n.rpartition('_D')
        if n not in T or not k.isdigit() or int(k) >= len(Cell(n, *T[n]).files) or '%02d' % int(k) != k:
            sys.exit('no such module: ' + module)
        k = int(k)
    job((out, n, T[n], k))


if __name__ == '__main__':
    main()
