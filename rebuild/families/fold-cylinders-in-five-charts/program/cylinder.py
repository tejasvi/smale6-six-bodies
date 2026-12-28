"""cylinder.py: the certificates of a fold cylinder, made again out of its five trees and one start.

A fold cylinder is a box in x, s, Re q, Im q around a curve of folds (see fold.py). It is cut in two again and again until every piece passes the test
of the kernel; the four faces in Re q and Im q are cut by trees of their own. Every piece has its certificate, and its numbers follow from one zero of
the equations at its centre, found by Newton steps. What a cut hands on to its two halves as the place to start from was fixed when the tree grew, and
the last digits depend on it. So each cut in data/ says it:
    nothing  the zero at the centre of the parent
    c        the constant terms of the parent's polynomials, rounded to 2^-80 (the parent had been a finished piece and was cut later)
    e        the same after the polynomials were made even
    s        the parent's own start (no zero was found at its centre)
With that all numbers of all pieces follow from ONE start in each cylinder.

data/cylinders/<name>.zip holds
    head.json    chart, equation left out (dr), unknown taken as parameter (dc), kind of loops (see steps.py), box, start, numbering of the pieces,
                 scales: lists of six numbers, and which of them belongs to which pieces
    trees.txt    the trees bulk, edgeL, edgeR, edgeB, edgeT in the order of the walk (first half first). A cut is a letter: X S R I in the middle of the box in
                 x, s, Re q, Im q; Q and T together cut a symmetric box in Im q at -h/2 and h/2; P cuts in Im q at the next number of the list `places`
                 in head.json; and what it hands on. A piece is the number of its kind (# before a number of two digits), then n if its polynomials
                 were not made even though its kind (1, 7, 9) would have it, then ! if corrections stand in apart.txt
    radii.bin    the two radii of every piece, as doubles: first bytes of all, second bytes of all, ...; first all rc, then all rt; and of the bytes in
                 each place first all upper halves, then all lower halves, so that only the values 0 to 15 occur
    apart.txt    one line for each piece with !: what is to be added to its 252 numbers
    digits.txt   one line for each piece whose scales are the sizes of its unknowns and were first computed with a last digit more or less: these steps
    texts.json   the frames of the texts (see frames.py)"""
import json
import os
import re
import zipfile
from array import array
from math import isqrt

import fold

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "cylinders")
SC = fold.SC
TREES = ("bulk", "edgeL", "edgeR", "edgeB", "edgeT")
SIDE = {"X": 0, "S": 2, "R": 4, "I": 6, "Q": 6, "T": 6, "P": 6}
EVEN = (1, 7, 9)                               # kinds of pieces whose box is its own mirror image


def halves(box, letter, place=None):
    """place of the cut and the two halves of a box (eight ends)"""
    i = SIDE[letter]
    lo, hi = box[i], box[i + 1]
    m = place if letter == "P" else lo // 2 if letter == "Q" else -lo if letter == "T" else (lo + hi) // 2
    return m, box[:i + 1] + (m,) + box[i + 2:], box[:i] + (m,) + box[i + 1:]


def middle(box):
    """centre and half width in all four directions"""
    return [t for i in (0, 2, 4, 6) for t in ((box[i] + box[i + 1]) // 2, (box[i + 1] - box[i]) // 2)]


def size(z):
    """|z| 2^80, |z| rounded to the nearest double"""
    n = int(z.real * 2.0 ** 200) ** 2 + int(z.imag * 2.0 ** 200) ** 2
    if n == 0:
        return 0
    r = isqrt(n << 40)                         # |z| 2^220
    k = r.bit_length() - 53
    q, rest, half = r >> k, r & (1 << k) - 1, 1 << k - 1
    q += rest > half or rest == half and (q & 1 or r * r < n << 40)
    return round(q * 2.0 ** (k - 220) * SC)


class Cylinder:
    def __init__(self, name):
        z = zipfile.ZipFile(os.path.join(DATA, name + ".zip"))
        self.name = name
        self.head = h = json.loads(z.read("head.json"))
        self.texts = json.loads(z.read("texts.json"))
        self.chart, self.dr, self.dc, self.sky = h["chart"], h["dr"], h["dc"], h["sky"]
        self.box, self.start = tuple(map(int, h["box"])), tuple(complex(float.fromhex(a), float.fromhex(b)) for a, b in h["start"])
        self.nodes, self.first, self.names = [], [], []       # (letter, what it hands on, place) or (None, kind, even, corrected)
        places = iter(map(int, h.get("places", ())))
        for t, line in zip(TREES, z.read("trees.txt").decode().splitlines()):
            self.first.append(len(self.nodes))
            short, k = {"bulk": "bk"}.get(t, "e" + t[-1]), 0
            for letter, hands, kind, plain, apart in re.findall(r"([XSRIQTP])([ces]?)|([0-9]|#[0-9][0-9])(n?)(!?)", line):
                kind = kind and int(kind.lstrip("#"))
                self.nodes.append((letter, hands, next(places) if letter == "P" else None) if letter else (None, kind, kind in EVEN and not plain, bool(apart)))
                if not letter:
                    self.names.append("%s_%d" % (short, k if h["numbering"] == "by tree" else len(self.names)))
                    k += 1
        n = len(self.names)
        b, a = z.read("radii.bin"), bytearray(16 * n)
        for i in range(8):
            up, low = (int.from_bytes(b[2 * n * j:2 * n * (j + 1)], "little") for j in (2 * i, 2 * i + 1))
            a[i::8] = (up << 4 | low).to_bytes(2 * n, "little")
        self.radii = array("d", bytes(a))
        if array("H", [1]).tobytes()[0] == 0:
            self.radii.byteswap()
        self.scale = [k for k, c in h["scales"]["runs"] for _ in range(c)]
        self.scales = [tuple(map(int, v)) for v in h["scales"]["lists"]]
        self.apart = z.read("apart.txt").decode().splitlines()
        self.digits = {int(a): list(map(int, b.split())) for a, b in (line.split(None, 1) for line in z.read("digits.txt").decode().splitlines())}
        # below[k]: number of pieces below node k; piece[k]: number of the first of them; second[k]: the node of the second half
        self.below, self.second = [1] * len(self.nodes), [0] * len(self.nodes)
        done = []
        for k in range(len(self.nodes) - 1, -1, -1):
            if self.nodes[k][0]:
                done.pop()                                     # the first half is node k + 1
                self.second[k] = done.pop()
                self.below[k] = self.below[k + 1] + self.below[self.second[k]]
            done.append(k)

    def root(self, t):
        """the box of a tree: the whole cylinder, or one of its four faces"""
        b = list(self.box)
        i, j = {"bulk": (0, 0), "edgeL": (5, 4), "edgeR": (4, 5), "edgeB": (7, 6), "edgeT": (6, 7)}[t]
        b[i] = b[j]
        return tuple(b)

    def boxes(self, wanted=lambda first, count: True):
        """walks down the trees: node, its box, number of its first piece, start -- only where wanted; the caller sends the start for the halves"""
        n = 0
        for t, k in zip(TREES, self.first):
            todo = [(k, self.root(t), n, self.start)]
            n += self.below[k]
            while todo:
                k, box, i, start = todo.pop()
                if not wanted(i, self.below[k]):
                    continue
                handed = yield k, box, i, start
                if self.nodes[k][0]:
                    _, lo, hi = halves(box, self.nodes[k][0], self.nodes[k][2])
                    todo += [(self.second[k], hi, i + self.below[k + 1], handed), (k + 1, lo, i, handed)]

    def zero(self, box, start):
        x, _, s, _, p, _, q, _ = middle(box)
        return fold.newton(self.chart, start, self.dr, self.dc, x / SC, s / SC, complex(p / SC, q / SC), self.sky)

    def constants(self, box, start, even):
        """the constant terms of the polynomials at the centre of a box, rounded"""
        m = middle(box)
        P, _ = fold.predictor(self.chart, self.zero(box, start), self.dr, self.dc, m, self.sky, even)
        z = [complex(fold.rounded(p[0].real) / SC, fold.rounded(p[0].imag) / SC) for p in P]
        return tuple(z[:self.dc] + [complex(m[4] / SC, m[6] / SC)] + z[self.dc:])

    def handed(self, box, start, how):
        return start if how == "s" else self.constants(box, start, how == "e") if how else tuple(self.zero(box, start))

    def pieces(self, first, count):
        """number of the piece and all numbers of its certificate, for count pieces from the first on"""
        wanted, apart, answer = lambda i, n: i < first + count and first < i + n, None, None
        walk = self.boxes(wanted)
        while True:
            try:
                k, box, i, start = walk.send(answer)
            except StopIteration:
                return
            node, answer = self.nodes[k], None
            if node[0]:
                answer = self.handed(box, start, node[1])
                continue
            z, m = self.zero(box, start), middle(box)
            w = fold.whole(*fold.predictor(self.chart, z, self.dr, self.dc, m, self.sky, node[2]))
            if node[3]:
                if apart is None:
                    apart = {int(a): b for a, b in (line.split(None, 1) for line in self.apart)}
                w = [a + int(b) for a, b in zip(w, apart[i].split())]
            n = len(self.names)
            yield i, [self.dr, self.dc] + m + [t for j in range(6) for t in w[30 * j:30 * j + 30] + [0]] + w[180:] + [
                round(self.radii[i] * SC), round(self.radii[n + i] * SC), *self.sizes(z, node[1], i), node[1]]

    def sizes(self, z, kind, i):
        """the six scales of piece i: one of the lists, or (-1) the sizes of the unknowns, at least 1/10; in a box of kind 1 a pair of mirror images has the larger one"""
        k = self.scale[i]
        if k >= 0:
            return self.scales[k]
        a = [max(size(t), round(0.1 * SC)) for t in z]
        if kind == 1:
            a = [max(a[i], a[j]) for i, j in enumerate(fold.MIRROR)]
        a = a[:self.dc] + a[self.dc + 1:]
        return [v + d * (1 << v.bit_length() - 53) for v, d in zip(a, self.digits[i])] if i in self.digits else a

    def places(self):
        """the trees with the places of their cuts and the boxes, for the texts"""
        out = [None] * len(self.nodes)
        for k, box, i, _ in self.boxes():
            a = self.nodes[k][0]
            out[k] = (None, i, box) if a is None else ("I" if a in "QTP" else a, halves(box, a, self.nodes[k][2])[0], box)
        return out
