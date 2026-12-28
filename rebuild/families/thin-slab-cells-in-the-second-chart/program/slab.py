"""slab.py: the tables of the folder and the names of its modules

data/steps.json.xz     the formula: 432 steps of the first stage, some 1,206 of the second for each choice of the signs, 52 for an excluded quarter; which registers go over, which are stated
data/pieces.tsv.xz     the 4,400 pieces: name, range of r13, two constants, a cube root of tau with a radius, and four rectangles of the first chart (lower and upper end of both parts, over 2^64)
data/cells.tsv.xz      the 20,063 cells: piece, disc of tau, level of the square, its centre, number and count of the part of the range of r13, noise symbols kept between the stages
data/quarters.tsv.xz   the 23,721 excluded quarters: piece, disc, level, centre, noise symbols kept
data/squares.tsv.xz    the 5,524 excluded squares that the quarters fill: piece, disc, edition of the text, level, centre, 1 where the square is a single quarter"""
import json, lzma, os, re
from fractions import Fraction as Fr
from cells import Piece
import texts
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data'); FIRST = 'RCRK1S1ZW.'
CELL = re.compile(r'RCRK1S1ZW\.C\.(\w+)\.k(\d)L(\d)_(\w+?)_(\w+?)_n(\d+)_(\d+)(?:_(S1|S2|Z))?'); QUARTER = re.compile(r'RCRK1S1ZW\.X\.(\w+)\.k(\d)L(\d)_(\w+?)_(\w+?)(?:_(S1|S2X|XL))?'); DISC = re.compile(r'RCRK1S1ZW\.X\.(\w+)\.k(\d)')


def table(name):
    with lzma.open(os.path.join(DATA, name + '.tsv.xz'), 'rt', encoding='ascii') as f: return [l.rstrip('\n').split('\t') for l in f]


def number(s): return Fr(s.replace('m', '-').replace('o', '/'))


class Slab:
    def __init__(s):
        with lzma.open(os.path.join(DATA, 'steps.json.xz'), 'rt') as f: s.P = json.load(f)
        s.pieces = {r[0]: r for r in table('pieces')}; s.cells = {(r[0], int(r[1]), int(r[2]), Fr(r[3]), Fr(r[4]), int(r[5]), int(r[6])): int(r[7]) for r in table('cells')}
        s.quarters = {(r[0], int(r[1]), int(r[2]), Fr(r[3]), Fr(r[4])): int(r[5]) for r in table('quarters')}; s.discs = {}
        for r in table('squares'): s.discs.setdefault((r[0], int(r[1])), (r[2], []))[1].append((int(r[3]), Fr(r[4]), Fr(r[5]), r[6] == '1'))

    def piece(s, name):
        r = s.pieces[name]; n = list(map(int, r[10:])); return Piece(name, Fr(r[1]), Fr(r[2]), ('cst', int(r[3]), int(r[4]), -64), ('cst', int(r[5]), int(r[6]), -64), (Fr(r[7]), Fr(r[8])), Fr(r[9]), *(tuple(n[i:i + 4]) for i in range(0, 16, 4)))

    def write(s, name):
        """module -> its lines, for one module or, where the last part of the name is left out, for all parts of a cell or quarter"""
        m = CELL.fullmatch(name)
        if m: q = m.groups(); k = (q[0], int(q[1]), int(q[2]), number(q[3]), number(q[4]), int(q[5]), int(q[6])); return texts.cell(s.P, s.piece(q[0]), *k[1:], s.cells[k], [q[7]] if q[7] else ['S1', 'S2', 'Z'])
        m = QUARTER.fullmatch(name)
        if m: q = m.groups(); k = (q[0], int(q[1]), int(q[2]), number(q[3]), number(q[4])); return texts.quarter(s.P, s.piece(q[0]), *k[1:], s.quarters[k], [q[5]] if q[5] else ['S1', 'S2X', 'XL'])
        q = DISC.fullmatch(name).groups(); k = (q[0], int(q[1])); return {name: texts.disc(s.piece(q[0]), k[1], *s.discs[k], {(l, x, y) for p, d, l, x, y in s.quarters if (p, d) == k})}

    def names(s):
        for p, k, l, x, y, n, j in s.cells: yield 'RCRK1S1ZW.C.%s.k%dL%d_%s_%s_n%d_%d' % (p, k, l, texts.short(x), texts.short(y), n, j), ('_S1', '_S2', '_Z')
        for p, k, l, x, y in s.quarters: yield 'RCRK1S1ZW.X.%s.k%dL%d_%s_%s' % (p, k, l, texts.short(x), texts.short(y)), ('_S1', '_S2X', '_XL')
        for p, k in s.discs: yield 'RCRK1S1ZW.X.%s.k%d' % (p, k), ('',)
