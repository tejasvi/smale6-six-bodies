#!/usr/bin/env python3
"""write_text.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean
LIBRARIES = folder with newton.so (newton.c) and exact.so (exact.c with -DDEG=6)

data/records.tsv.xz says which cells of a box have a record in a file, in which chart, and for which solutions; texts.py explains its lines. All numbers
are computed here: the 120 solutions in the middle of the box (start_values.py), 24 Newton steps to the middle of the cell, and the tubes (tubes.py)."""
import lzma
import hashlib
import math
import os
import re
import sys
from fractions import Fraction as Fr

import numpy as np

import texts
import tubes as tb
from start_values import start_values

HERE = os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)


class Neck:
    """a box with its solutions and the tube around its root"""

    def __init__(self, name):
        k, number, b = map(int, re.fullmatch(r's(\d+)o128_r([1-3])_b(\d+)', name).groups())
        i, j = divmod(b - 40000, 64)             # slab k/128; a grid of 1/8 by 1/4 for A and Tau
        self.box = tb.Box([(Fr(k, 128), Fr(1, 128)), (Fr(2 * i + 1, 16) - 8, Fr(1, 16)), (Fr(2 * j + 1, 8), Fr(1, 8))])
        s, A, Tau = self.box.centre
        u2, u3, z = start_values(s, A, Tau, number)
        # the middle as the solutions see it: the masses are rounded to double numbers first, then the parameters taken back
        e = s * s
        h, T = float(A * e), 1 - Tau * e
        t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
        self.at, self.start = (math.sqrt(e), h / e, (1 - t ** 3) / e), (u2, u3, np.array(z))
        self.middle = tb.move(self.start, self.at, self.box.centre, 24)
        self.root, self.exps = tb.root_tube(self.box, (u2, u3)), {}

    def exponents(self, kind, n):
        if (kind, n) not in self.exps:
            u2, u3, z = self.middle
            self.exps[kind, n] = tb.exponents(kind, z[n], u2, u3, self.box.centre)
        return self.exps[kind, n]

    def numbers(self, rec):
        """cell, cn, hn, k, root tube and the list of numbers for each tube of a record"""
        cell, chart = rec[0].split('__')
        k, *idx = map(int, cell[1:].split('_'))
        cn, hn = [2 * i + 1 - 2 ** k for i in idx], [1, 1, 1]
        box = tb.Box([(c + r * Fr(n, 2 ** k), r / 2 ** k) for (c, r), n in zip(self.box.par, cn)])
        root, (u2, u3, z), kind = tb.carried(self.root, cn, hn, k), tb.move(self.start, self.at, box.centre, 24), 'x' if chart[2] == 'c' else 'v'
        lists = []
        for n in (int(t[0]) for t in rec[1]):
            r, c = self.exponents(kind, n)
            cen, rad, Y = tb.tube(box, kind, (u2, u3), z[n], r, c, root)
            lists.append([e + 60 for e in r + c] + [tb.packed(p) for q in cen for p in q] + rad + [tb.packed(p) for row in Y for q in row for p in q])
        return box.six, cn, hn, k, [tb.packed(p) for q in root[0] for p in q] + root[1], lists


DIGITS = 'c07c984631b3e3cc0d3c0a8916dadf0ebd3a7a9d7f8464c6d80b292bed20ab3e'


def digits():
    """SHA-256 of some results of numpy and of its matrix library, whose last digits stand in the texts"""
    v = np.arange(1, 32769, dtype=np.uint64)
    for k in (2654435761, 2246822519, 3266489917):          # mixes the bits
        v = v * k % 2 ** 32
        v ^= v >> 15
    v = v / 2 ** 32 - 0.5
    z = v[:16384] + 1j * v[16384:]
    some = [np.linalg.inv(z[:16000].reshape(640, 5, 5)), np.linalg.inv(z.reshape(4096, 2, 2)), z[7] * tb.POWERS[0][1] * tb.POWERS[1][2] * tb.POWERS[2][3],
            np.array(list(tb.coefficients(z[:4096], 6).values()))]
    return hashlib.sha256(b''.join(a.tobytes() for a in some)).hexdigest()


def table(modules):
    """the lines of data/records.tsv.xz for these modules, and the boxes among theirs with a record in chart v"""
    want, out, v = {m.split('.', 1)[1]: m for m in modules}, {}, set()
    boxes = {'.'.join(m.split('.')[1:3]) for m in modules}
    with lzma.open(os.path.join(HERE, '..', 'data', 'records.tsv.xz'), 'rt') as f:
        for line in f:
            name, _, rest = line.rstrip('\n').partition('\t')
            if name in want:
                out[want[name]] = rest
            box = '.'.join(name.split('.')[:2])
            if box in boxes and '__u2v' in rest:
                v.add(box)
    return out, v


def main():
    lib, out, modules, necks = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:], {}
    tb.load(os.path.join(lib, 'newton.so'), os.path.join(lib, 'exact.so'))
    same = digits() == DIGITS
    if not same:
        print('numpy gives other last digits here than when the texts were written (settings and versions: README.md); the texts will differ in last digits', file=sys.stderr)
    lines, chart_v = table(modules)
    for m in modules:
        if m not in lines:
            raise SystemExit('no such module in data/records.tsv.xz: ' + m)
        box = '.'.join(m.split('.')[1:3])

        def numbers(rec):
            if box not in necks:
                necks.clear()
                necks[box] = Neck(m.split('.')[2])
            return necks[box].numbers(rec)
        path = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        s = texts.text(m, lines[m], box in chart_v, numbers)
        part = '%s.part%d' % (path, os.getpid())
        with open(part, 'w', encoding='utf-8') as f:
            f.write(s)
        os.replace(part, path)
        print(m, flush=True)
    return 0 if same else 3


if __name__ == '__main__':
    sys.exit(main())
