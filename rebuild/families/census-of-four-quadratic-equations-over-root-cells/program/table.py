"""table.py: reads the table of the cells (data/cells.tsv) and of the root files (data/rootfiles.tsv).

cells.tsv, one line for every root cell of a family, fields separated by TAB:
  1 family.root   2 kit of the wrapper (number of its fixed imports, 0 = no wrapper of this form)   3 kind of processor that made it (b or c, see make_text.py)
  4 form of the certificates (a, b, c ..: program/leaf_<form>.py; with switches, see make_text.py)   5 leaves in one pack (0 = every leaf is a module of its own; a list = sizes of the packs)
  6 degrees of the leaves in their order (3, 4 or 5; one digit = the same for all)
  (families with one leaf in a module, QE1, QE1F, QE1G, QE1K, QE2: always kind c and degree 4, make_text.py does not read fields 3 to 6)
  7 the start box in units of 2^-40, three lower ends and three upper ends (- = the root cell of the grid)   8.. for every class  name=tree
A tree is written from the root down, lower half first: ( = the box is halved, any other sign = a leaf:
  g o p e L P K = kinds of certificates (see wrappers.py), x = a box that the root file of the cell names as open,
  . = a box without a certificate in this family (the class is not complete here, or another family covers the box)."""
import os
from boxes import root_box
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
DEGREES = {'3': (3, 1, 0, 2, 2), '4': (4, 1, 0, 2, 2), '5': (5, 2, 0, 3, 2)}  # degrees of the series: D, DY, DF, DM, DK


def line(name, key):
    with open(os.path.join(DATA, name)) as f:
        for l in f:
            if l.startswith(key) and l[len(key)] == '\t':
                return l.rstrip('\n').split('\t')
    raise KeyError('%s is not in data/%s' % (key, name))


def paths(tree):
    """(path, sign) of every leaf, in order"""
    out, todo = [], ['']
    for sign in tree:
        p = todo.pop()
        if sign == '(':
            todo += [p + '1', p + '0']
        else:
            out.append((p, sign))
    assert not todo, 'tree is cut off'
    return out


class Cell:
    def __init__(self, key, fields=None):
        q = fields or line('cells.tsv', key)
        self.key, self.kit, self.setting, self.form = q[0], int(q[1]), q[2], q[3]
        self.root = [int(x) for x in q[0].split('.')[1][1:].split('_')]
        ends = [int(x) for x in q[6].split(',')] if q[6] != '-' else None
        self.start = (ends[:3], ends[3:]) if ends else root_box(self.root)
        self.trees = {c: paths(t) for c, t in (x.split('=') for x in q[7:])}
        self.leaves = [(c, p, k) for c in sorted(self.trees) for p, k in self.trees[c] if k not in 'x.']
        d = q[5]
        self.degrees = d * len(self.leaves) if len(d) == 1 else d
        s = [int(x) for x in q[4].split(',')]
        n = len(self.leaves)
        self.packs = [] if s == [0] else [(i, min(i + s[0], n)) for i in range(0, n, s[0])] if len(s) == 1 else [(sum(s[:i]), sum(s[:i + 1])) for i in range(len(s))]

    def space(self, c, p):
        """the name space of the certificate of a leaf"""
        return 'RWKB4T.%s.%s.L%s' % (self.key, c, p)

    def modules(self):
        """the certificate modules of this cell"""
        return ['RWKB4T.%s.K%d' % (self.key, j) for j in range(len(self.packs))] if self.packs else [self.space(c, p) for c, p, _ in self.leaves]
