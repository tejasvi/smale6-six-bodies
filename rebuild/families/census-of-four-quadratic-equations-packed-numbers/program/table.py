"""table.py: which cells and which certificates stand in a module.

data/cells.tsv has one line for each cell: group, number, root cell k0_k1_k2, and for each of the four classes the tree of halvings (S = cut in half,
L = certificate, in the order lower half, upper half).  The root cell is the box between 2^(k/8) and 2^((k+1)/8) in each of the three masses, with the
ends of data/ends.tsv; a few cells have a box of their own.  A box is cut across its longest side (the first one of equal length), in the middle.
In every group the certificates follow one another, 100 to a file L; the cells, 50 to a file C."""
import os
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
ORDER = ('1w', 'w1', 'ww', 'ww2')
ENDS = [int(l.split('\t')[1]) for l in open(os.path.join(DATA, 'ends.tsv')) if l[0] != '#']


class Cell:
    def __init__(self, line):
        q = line.rstrip('\n').split('\t')
        self.group, self.number, self.root, trees = q[:4]
        if len(q) > 4:
            b = [int(x) for x in q[4].split(' ')]
            self.lo, self.hi = b[:3], b[3:]
        else:
            k = [int(x) for x in self.root.split('_')]
            self.lo, self.hi = [ENDS[x] for x in k], [ENDS[x + 1] for x in k]
        self.trees = [(c, self.tree(t)) for c, t in zip(ORDER, trees.split(' ')) if t != '-']

    def tree(self, text):
        """nested: ('L', lo, hi) or ('S', side, middle, lower half, upper half)"""
        sign = iter(text)

        def grow(lo, hi):
            if next(sign) == 'L':
                return ('L', lo, hi)
            side = max(range(3), key=lambda t: hi[t] - lo[t])
            middle = (lo[side] + hi[side]) // 2
            first = grow(lo, [middle if t == side else hi[t] for t in range(3)])
            return ('S', side, middle, first, grow([middle if t == side else lo[t] for t in range(3)], hi))
        return grow(self.lo, self.hi)


def group(name):
    return [Cell(l) for l in open(os.path.join(DATA, 'cells.tsv')) if l.startswith(name + '\t')]


def leaves(tree):
    if tree[0] == 'L':
        yield tree[1:]
    else:
        yield from leaves(tree[3])
        yield from leaves(tree[4])


def certificates(cells):
    """all certificates of a group in their order: name, class, box"""
    for cell in cells:
        for c, tree in cell.trees:
            for j, (lo, hi) in enumerate(leaves(tree)):
                yield 'p%s_%s_%d' % (cell.number, c, j), c, lo, hi


def names():
    """the names of all modules"""
    count = {}
    for l in open(os.path.join(DATA, 'cells.tsv')):
        if l[0] != '#':
            q = l.rstrip('\n').split('\t')
            n = count.setdefault(q[0], [0, 0])
            n[0] += 1
            n[1] += q[3].count('L')
    return ['CN1P.C.%s_%03d' % (g, i) for g, (a, b) in count.items() for i in range((a + 49) // 50)] + ['CN1P.L.%s_%04d' % (g, i) for g, (a, b) in count.items() for i in range((b + 99) // 100)]
