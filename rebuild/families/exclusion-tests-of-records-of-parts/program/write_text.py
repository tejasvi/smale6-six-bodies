#!/usr/bin/env python3
"""write_text.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean
LIBRARIES = folder with newton.so (newton.c) and exact.so (exact.c with -DDEG=6)

data/records.tsv.xz has a line for each box: its records in their order, k1_0_2_1=60,70 = the tubes around solutions 60 and 70 over the part (0, 2, 1) of
the box cut once in each direction; a record without numbers is left out in the file (no test of kills.py excludes all its solutions). A line that begins
with def belongs to one of eight files without the word noncomputable. All numbers are computed here: the 120 solutions in the middle of the box
(start_values.py), 24 Newton steps to the middle of the part, the tubes (tubes.py), and the tests (kills.py)."""
import lzma
import hashlib
import math
import os
import re
import sys
from fractions import Fraction as Fr

import numpy as np

import exact
import kills
import tubes as tb
from start_values import start_values

HERE = os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)
KILLS = []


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
        self.root = tb.root_tube(self.box, (u2, u3))

    def record(self, name, which):
        """the tube around the root, the parameters as polynomials, and (cexp, centres, radii) of each tube of a record"""
        k, *idx = map(int, name[1:].split('_'))
        cn = [2 * i + 1 - 2 ** k for i in idx]
        box = tb.Box([(c + r * Fr(n, 2 ** k), r / 2 ** k) for (c, r), n in zip(self.box.par, cn)])
        root, (u2, u3, z), pins = tb.carried(self.root, cn, [1, 1, 1], k), tb.move(self.start, self.at, box.centre, 24), box.pins()
        u, out = [exact.model(q, v) for q, v in zip(*root)], []
        for n in which:
            r, c = tb.exponents(z[n], u2, u3, box.centre)
            out.append((c,) + tb.tube(box, (u2, u3), z[n], r, c, pins + u))
        return u, pins, out


def text(whole, line, neck):
    """the file of a box"""
    word, recs = '' if line.startswith('def ') else 'noncomputable ', [w.partition('=') for w in line.removeprefix('def ').split()]
    blocks = []
    for name, _, which in recs:
        if which:
            u, pins, tubes = neck.record(name, [int(v) for v in which.split(',')])
            blocks.append(kills.block(KILLS[0], tb.packed, whole, name, u, pins, tubes, word))
    return kills.text(whole, [r[0] for r in recs], blocks)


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
    """the lines of data/records.tsv.xz for these modules"""
    want = {m.split('.', 1)[1] for m in modules if m.startswith('N3BOwnMK.')}
    with lzma.open(os.path.join(HERE, '..', 'data', 'records.tsv.xz'), 'rt') as f:
        return {name: line for name, _, line in (row.rstrip('\n').partition('\t') for row in f) if name in want}


def main():
    lib, out, modules = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
    tb.load(os.path.join(lib, 'newton.so'), os.path.join(lib, 'exact.so'))
    KILLS[:] = [kills.Kills(tb.LIB[1])]
    same = digits() == DIGITS
    if not same:
        print('numpy gives other last digits here than when the texts were written (settings and versions: README.md); the texts will differ in last digits', file=sys.stderr)
    lines = table(modules)
    for m in modules:
        whole = m.split('.', 1)[1]
        if whole not in lines or not m.startswith('N3BOwnMK.'):
            raise SystemExit('no such module in data/records.tsv.xz: ' + m)
        path = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        s = text(whole, lines[whole], Neck(whole.split('.')[1]))
        part = '%s.part%d' % (path, os.getpid())
        with open(part, 'w', encoding='utf-8') as f:
            f.write(s)
        os.replace(part, path)
        print(m, flush=True)
    return 0 if same else 3


if __name__ == '__main__':
    sys.exit(main())
