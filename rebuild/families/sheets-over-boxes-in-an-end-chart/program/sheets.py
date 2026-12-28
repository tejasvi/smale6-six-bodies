"""sheets.py: the boxes of a sheet, their order, and which of them touch.

A sheet follows one solution over a region of the coordinates (1/rho1, rho3/rho2, 1/rho3), as far as it lies in the part where s * ir < irho1.  The region
is cut into a grid; every box of the grid is halved along the side that is longest in the scale (.03, .03, .02) until a certificate is found.  data/sheets.tsv
has for every sheet how the search went: S a cut, L a leaf, one word for every box of the grid.

The numbers of a leaf depend a little on the way to it, since Newton's method starts from the solution of the box above.  In the sheets with a limit of
seven cuts what was still open then was taken up again later: such a box (R) starts anew and its leaves come last."""
import base64
import math
import os
from fractions import Fraction as Fr

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
KAP = [1.25, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0]


def alive(b):
    return b[2][0] * b[1][0] < b[0][1]


def halves(b):
    w = [float(b[0][1] - b[0][0]) / 0.03, float(b[1][1] - b[1][0]) / 0.03, float(b[2][1] - b[2][0]) / 0.02]
    k = w.index(max(w))
    m = (b[k][0] + b[k][1]) / 2
    return [tuple(s if j == k else b[j] for j in range(3)) for s in ((b[k][0], m), (m, b[k][1]))]


def cuts(a, b, n):
    return [(a + (b - a) * Fr(i, n), a + (b - a) * Fr(i + 1, n)) for i in range(n)]


class Sheet:
    def __init__(self, line):
        self.name, root, region, grid, steps, words, self.kap, self.bits = line.rstrip('\n').split('\t')
        self.root, self.grid, self.steps = int(root), int(grid), int(steps)
        self.region = [Fr(x) for x in region.split()]
        self.boxes, self.way, late = [], [], []         # way of a leaf: the steps of the start and the boxes from the start to the leaf

        def walk(b, word, steps, way):
            if not alive(b):
                return
            c, way = next(word), way + [b]
            if c == 'S':
                for x in halves(b):
                    walk(x, word, steps, way)
            elif c == 'L':
                self.boxes.append(b)
                self.way.append((steps, way))
            else:
                late.append(b)
        R, words = self.region, iter(words.split('.'))
        for p in cuts(R[0], R[1], self.grid):
            for q in cuts(R[2], R[3], self.grid):
                for s in cuts(R[4], R[5], self.grid):
                    if alive((p, q, s)):
                        walk((p, q, s), iter(next(words)), self.steps, [])
        for b in late:
            walk(b, iter(next(words)), 40, [])
        assert next(words, None) is None and len(self.boxes) == len(self.kap)

    def pairs(self):
        """all pairs that touch, in order; (x, y): the tube of x is shown to lie in the larger tube of y"""
        import numpy as np
        d = math.lcm(*{x.denominator for b in self.boxes for s in b for x in s})
        lo, hi = [np.array([[int(s[e] * d) for s in b] for b in self.boxes], dtype=np.int64) for e in (0, 1)]
        bits = base64.b64decode(self.bits)
        out = []
        for i in range(len(self.boxes)):
            l, h = np.maximum(lo[i], lo[i + 1:]), np.minimum(hi[i], hi[i + 1:])
            for j in np.nonzero(np.all(l <= h, axis=1))[0].tolist():
                if int(l[j][2]) * int(l[j][1]) <= int(h[j][0]) * d:
                    n = len(out)
                    out.append((i, i + 1 + j) if bits[n >> 3] >> (n & 7) & 1 else (i + 1 + j, i))
        return out


def table():
    """name -> line of data/sheets.tsv"""
    with open(os.path.join(DATA, 'sheets.tsv'), encoding='utf-8') as f:
        return {l.split('\t', 1)[0]: l for l in f if l[0] != '#'}
