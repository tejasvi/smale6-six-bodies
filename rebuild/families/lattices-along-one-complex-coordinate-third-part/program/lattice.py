# The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""lattice.py: the solutions over a box in m2 and m3 along one complex coordinate e, covered by cells with middles (i h, j h) and radius h.

From the cell of the start value (and from further cells that a table may name) each cell is made, and in each of the eight directions one asks whether m3 can still lie in the box there; if so, the
neighbour is needed.  Cells with j < 0 are the complex conjugates of those with j > 0 (the solutions with real coordinates lie on j = 0, and there the numbers
are made real)."""
from fractions import Fraction as Fr

from cells import ROOT2, Curve, cell, finish, packed
from series import ONE, minus, plus, shifted, size

AROUND = [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
DEGREE = 7                                               # of the shifted polynomials
STRAIGHT, DIAGONAL = (720575940379279360, 594475150812905472), (612489549322387456, 72057594037927936)    # place and size of the overlap, in units of 2^-60


def overlap(d, i, m, n, neighbour):
    """polynomial i of a cell, written around the middle of its overlap with the cell in direction (m, n); neighbour: d is that other cell"""
    c = d['shifted'].get((i, m, n, neighbour))
    if c is None:
        a, w = STRAIGHT if m == 0 or n == 0 else DIAGONAL
        at = (a * m - neighbour * m * ONE, a * n - neighbour * n * ONE)
        c = d['shifted'][i, m, n, neighbour] = shifted(DEGREE, d['C'][i], at, w)
    return c


def leaves(d, m, n, low, high):
    """on the overlap in direction (m, n) m3 is not real or not in [low, high]"""
    s = overlap(d, 5, m, n, 0)
    p = s.p
    b = p[0][0] if p and p[0] else (0, 0)
    more = sum(size(c) for r in p for c in r[1:]) + s.e + ROOT2 * d['K'][5] * d['rs']
    re, im = (sum(abs(r[0][x]) for r in p[1:] if r) + more for x in (0, 1))
    return im < abs(b[1]) or high + re < b[0] or b[0] + re < low


def agrees(d, f, m, n):
    """on the overlap the solution of cell d lies where cell f has exactly one"""
    return all(plus(overlap(d, i, m, n, 0), minus(overlap(f, i, m, n, 1))).bound() + ROOT2 * d['K'][i] * d['rs'] <= f['K'][i] * f['r'] for i in range(6))


def conjugate(d):
    c = lambda p: [[(x, -y) for x, y in r] for r in p]
    return dict(d, t0=(d['t0'][0], -d['t0'][1]), C=[c(p) for p in d['C']], Y=[[c(p) for p in row] for row in d['Y']], shifted={})


def lattice(chart, form, cap, tol, parts, m2, m3, y, box, upper=True, more=(), floor=0.0):
    """box: middle and half width in m2, the same in m3, in units of 2^-60; parts: 1 / h; m2, m3, y: the start value in the coordinates of chart 3;
    upper: a start value below the real line is replaced by its conjugate before the walk begins; more: further cells (i, j) where the walk begins;
    floor: smallest scale of a coordinate"""
    s0, hs, c3, h3 = box
    if chart == 2:
        z = quotient(1, y[0])
        y = [z, quotient(z, y[1]), y[2], quotient(y[3], z), y[4], y[5]]
    if chart == 31:
        y = [y[1], y[0], *y[2:]]
    if upper and y[0].imag < 0:
        y = [v.conjugate() for v in y]
    curve = Curve(chart, form, cap, tol, m2, m3, y)
    h = ONE // parts
    first = int(round(y[0].real * parts)), abs(int(round(y[0].imag * parts)))
    cells, parent, middle, queue = {}, {c: None for c in (first, *more)}, {}, [first, *more]
    while queue:
        i, j = queue.pop(0)
        start = None
        if parent[i, j] is not None:
            p = parent[i, j]
            if p not in middle:
                middle[p] = curve.at(s0 / ONE, complex(p[0] / parts, p[1] / parts))
            start = middle[p]
        d = cell(curve, s0, hs, (i * h, j * h), h, start, floor)
        if j == 0:
            real = lambda p: [[(x, 0) for x, _ in r] for r in p]
            d['C'], d['Y'] = [real(p) for p in d['C']], [[real(p) for p in row] for row in d['Y']]
            finish(curve, d)
        d['shifted'], d['top'] = {}, curve.top
        cells[i, j] = d
        for m, n in AROUND:
            f = i + m, abs(j + n)
            if f not in parent and not leaves(d, m, n, c3 - h3, c3 + h3):
                parent[f] = i, j
                queue.append(f)
    for (i, j), d in list(cells.items()):
        if j > 0:
            cells[i, -j] = finish(curve, conjugate(d))
    return closed(chart, h, box, cells)


def closed(chart, h, box, cells):
    """the lattice of these cells with the table of the neighbours"""
    c3, h3 = box[2:]
    keys = sorted(cells)
    place = {k: n for n, k in enumerate(keys)}
    table = []
    for i, j in keys:
        row = [None] * 9
        for m, n in AROUND:
            f = i + m, j + n
            if f in cells and agrees(cells[i, j], cells[f], m, n):
                row[3 * (m + 1) + n + 1] = place[f]
            elif not leaves(cells[i, j], m, n, c3 - h3, c3 + h3):
                raise ArithmeticError('two cells do not fit together')
        table.append(row)
    L = [cells[k] for k in keys]
    return dict(chart=chart, h=h, box=box, cells=L, packed=[packed(d) for d in L], table=table)



def part(r, keep, box):
    """some cells (their numbers) of the lattice r over a smaller range of m3"""
    return closed(r['chart'], r['h'], box, {(d['t0'][0] // r['h'], d['t0'][1] // r['h']): d for d in (r['cells'][n] for n in keep)})


def quotient(a, b):
    """a / b as Python divides complex numbers (C. Smith's way), written out"""
    a, b = complex(a), complex(b)
    if abs(b.real) >= abs(b.imag):
        q = b.imag / b.real
        d = b.real + b.imag * q
        return complex((a.real + a.imag * q) / d, (a.imag - a.real * q) / d)
    q = b.real / b.imag
    d = b.real * q + b.imag
    return complex((a.real * q + a.imag) / d, (a.imag * q - a.real) / d)
