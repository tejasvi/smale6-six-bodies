#!/usr/bin/env python3
"""Writes the Lean text of one file of the sheets over two parameters (modules Diag2D_*).

    python3 -I sheet_text.py MODULE OUT       -> OUT/MODULE.lean
    python3 -I sheet_text.py --table K OUT    -> every file of table K (a whole number, see data/index.tsv)

A sheet is a zero of a system of seven equations over a region of two parameters, cut into tiles.  A tile holds a box, the
zero as a polynomial of degree 3 over the box, an approximate inverse of the Jacobian matrix of first order, two radii,
seven scales and the kind of its test: 455 whole numbers.  Almost all of them follow from the box and the zero at its middle.
data/tables/ keeps those, and for every other number how many units of its last place it lies away from the value that
tile_numbers.py computes with whole numbers only.  The rest of a text (names, trees of tiles, theorems) stands in the table
as it is, with @T@ in the place of each tile.  So every text comes out byte for byte on every machine; nothing is searched.
Only the standard library of Python (3.8 or later) is needed."""
import bisect
import json
import lzma
import os
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tile_numbers as P  # noqa: E402
import tile_text as X  # noqa: E402

TILE, NEXT = '@T@', '@@@\n'
NCOL = 4 + 14 + 126 + 294 + 10          # box, zero, centre, inverse, radii and scales and kind
# places in the order of the text -> columns
ROOT = [4 + 21 * k + j for k in range(7) for j in (0, 1)]
CENTRE = [4 + 21 * k + j for k in range(7) for j in range(2, 20)]
INVERSE = list(range(151, 445))
REST = list(range(445, 455))
ORDER = [0, 1, 2, 3] + ROOT + CENTRE + INVERSE + REST


def systems(root):
    S = {}
    for k, v in json.load(open(os.path.join(root, 'data', 'systems.json'))).items():
        steps = [tuple(s) for s in v['steps']]
        S[k] = (steps, v['rows'], P.constants(steps))
    return S


def unzigzag(z):
    return (z >> 1) if z & 1 == 0 else -((z + 1) >> 1)


def read_table(path):
    """-> head (names, systems, tiles of each file, exceptions), function line(i) = the columns of tile i, list of the texts without tiles"""
    first, digits, texts = lzma.open(path).read().decode('ascii').split('\n', 2)
    head = json.loads(first)
    raw = bytes.fromhex(digits)
    n = sum(head['tiles'])
    wid, pos, planes = raw[:NCOL], NCOL, []
    for p in range(max(wid) if n else 0):
        for c in range(NCOL):
            if wid[c] > p:
                planes.append((c, 8 * p, pos))
                pos += n
    if pos != len(raw):
        raise SystemExit('table %s: wrong length' % path)

    def line(i):
        v = [0] * NCOL
        for c, s, o in planes:
            v[c] |= raw[o + i] << s
        return [unzigzag(x) for x in v]
    return head, line, texts.split(NEXT)


def numbers(system, c, odd):
    """all numbers of a tile in the order of the text"""
    root = [(c[4 + 2 * k], c[5 + 2 * k]) for k in range(7)]
    T = P.predict(system, c[0], c[1], c[2], c[3], root)
    v = [0] * X.COUNT
    for k in range(18):
        v[ORDER[k]] = c[k]
    for k, y in enumerate(T, 18):
        u = P.unit(y)
        v[ORDER[k]] = (P.near(y, u) + c[k]) << u
    for k in range(438, NCOL):
        v[ORDER[k]] = c[k]
    for k, x in odd.items():
        v[ORDER[int(k)]] = x
    return v


def one_text(S, head, line, texts, i):
    """text of file i of a table"""
    at = sum(head['tiles'][:i])
    part = texts[i].split(TILE)
    out = [part[0]]
    for k, s in enumerate(part[1:]):
        out.append(X.text(numbers(S[head['systems'][i]], line(at + k), head['odd'].get(str(at + k), {}))))
        out.append(s)
    return ''.join(out)


def main():
    a = sys.argv[1:]
    root = os.path.dirname(HERE)
    if len(a) not in (2, 3):
        raise SystemExit('usage: sheet_text.py MODULE OUT | --table K OUT')
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(root, 'data', 'index.tsv')) if not l.startswith('#')]
    if a[0] == '--table':
        k, mods, out = int(a[1]), None, a[2]
    else:
        k, mods, out = bisect.bisect_right([r[1] for r in rows], a[0]) - 1, {a[0]}, a[1]
        if k < 0:
            raise SystemExit('no module %s in the tables' % a[0])
    head, line, texts = read_table(os.path.join(root, 'data', 'tables', '%04d.xz' % k))
    S = systems(root)
    n = 0
    for i, m in enumerate(head['names']):
        if mods is None or m in mods:
            os.makedirs(out, exist_ok=True)
            with open(os.path.join(out, m + '.lean'), 'w', encoding='ascii', newline='\n') as f:
                f.write(one_text(S, head, line, texts, i))
            n += 1
    if n == 0:
        raise SystemExit('no module %s in the tables' % a[0])


if __name__ == '__main__':
    main()
