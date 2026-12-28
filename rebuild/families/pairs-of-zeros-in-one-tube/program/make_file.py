"""make_file.py MODULE OUT : writes the Lean text of PKW.LE3KP<group>B<number> below OUT.
The tables hold the boxes, the bounds and the starts; pair_tube.py computes the numbers of the tubes."""
import hashlib
import json
import lzma
import os
import sys

import pair_tube as T

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
HEAD = '''import PKLF.FastV3
import PK2W.ChKPLJ
%s
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # PKW.%s (pk2Widen1): light certificates of the pair boxes %s .. %s (light_pairs_k_v1.py) -/
%s
open MixTM5 MixTMKitsW192 PKL PKL.Fast

'''
SETTING = {5: (2, 'K6 K3'), 6: (3, 'K8 K4')}                    # degree of the zero: degree of the inverse, the two bounds of the row test
UNIT = 1 << 64


def read_group(group):
    """{number of the file: [box, ..]}; bounds: 24 numbers for the real and again for the imaginary parts, or 48; start: 24 real and 24 imaginary parts, or 24 real ones; a box is (name, degree, centre, half widths, bounds of the zero, inner bounds, length of the pieces, start); length 0: made with 256 and with corrections"""
    files = {}
    with lzma.open(os.path.join(DATA, 'boxes', group + '.tsv.xz'), 'rt') as f:
        for line in f:
            b, name, dc, p0, h, rad, rin, piece, x0 = line.rstrip('\n').split('\t')
            files.setdefault(b, []).append((name, int(dc), [float(v) for v in p0.split()], [float(v) for v in h.split()],
                                            [int(v) for v in rad.split()], [int(v) for v in rin.split()], int(piece), [float(v) for v in x0.split()]))
    return files


def corrections(path):
    """whole numbers c in the unit 2^-64 that are added to the computed ones; stored as z = 2 c or z = -2 c - 1 in hexadecimal digits: the first line holds the last digit of every z, the second line the last but one, .."""
    with lzma.open(path, 'rt') as f:
        lines = f.read().split('\n')
    return [(v >> 1) ^ -(v & 1) for v in (int(''.join(d), 16) for d in zip(*reversed(lines)))]


def literal(v):
    return 'nat_lit 0x%x' % v if v >= 10 ** 18 else str(v)


def pair(ab):
    return '[(%s, %s)]' % (literal(ab[0]), literal(ab[1]))


def box_text(box, zero, inverse):
    name, dc, p0, h, rad, rin = box[:6]
    dy, bounds = SETTING[dc]
    out = ['namespace PKW.' + name]

    def define(what, kind, value):
        out.append('noncomputable def %s : %s := %s' % (what, kind, value))
    trip = 'List (Nat × Nat × Nat)'
    define('ts6', trip, '[' + ', '.join('(%d, %d, %d)' % m for m in T.monomials(dc)) + ']')
    define('tsY', trip, '[' + ', '.join('(%d, %d, %d)' % m for m in T.monomials(dy)) + ']')
    define('radN', 'List Nat', '[' + ', '.join(map(str, rad if len(rad) == 48 else rad + rad)) + ']')
    define('rinN', 'List Nat', '[' + ', '.join(map(str, rin + rin)) + ']')
    one = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    define('pcs', 'List (List ((Nat × Nat × Nat) × Int))', '[' + ',\n  '.join(
        '[((0, 0, 0), (%d)), ((%d, %d, %d), (%d))]' % ((int(p0[i] * UNIT),) + one[i] + (int(h[i] * UNIT),)) for i in range(3)) + ']')
    define('parSt', 'List (List (Nat × Nat))', '[' + ', '.join(['[]'] * 24) + ']')
    define('lamSt', 'List (List (Nat × Nat))', '[]')
    define('cenSt', 'List (List (Nat × Nat))', '[' + ',\n  '.join(pair(z) for z in zero) + ']')
    define('ySt', 'List (List (List (Nat × Nat)))', '[' + ',\n  '.join('[' + ', '.join(pair(z) for z in row) + ']' for row in inverse) + ']')
    out.append('theorem ok : rowRinF %s 10 6 96 ts6 tsY pcs parSt lamSt cenSt ySt radN rinN 24 PK2W.ChKPLJ.prog2 PK2W.ChKPLJ.out2 = true := by decide +kernel' % bounds)
    out.append('end PKW.%s\n\n' % name)
    return '\n'.join(out)


def file_text(module, boxes, numbers_of_boxes, change=None):
    """the whole text; change: boxes that were taken out of the file later, because they stand in another file as well (an empty line stands in the place of each)"""
    blocks, names, more, note = [box_text(b, z, y) for b, (z, y) in zip(boxes, numbers_of_boxes)], [b[0] for b in boxes], '', ''
    if change:
        more, note = 'import %s\n' % change['import'], '/-! %s -/\n' % change['note']
        for i, name in change['out']:
            blocks.insert(i, '\n')
            names.insert(i, name)
    return HEAD % (more, module, names[0], names[-1], note) + ''.join(blocks)


def make(module):
    group, number = module[4:].rsplit('B', 1)
    number = 'B' + number
    boxes = read_group(group)[number]
    form = 1 if any(b[6] == 192 for b in boxes) else 0          # pieces of 192: made on a processor without AVX-512
    eq, fits, lists = T.Equations(os.path.join(DATA, 'equations.json')), {}, []
    for name, dc, p0, h, rad, rin, piece, x0 in boxes:
        fit = fits.get(dc) or fits.setdefault(dc, T.Fit(dc, SETTING[dc][0], form))
        lists.append(T.tube(eq, fit, p0, h, x0, piece or 256))
    if any(b[6] == 0 for b in boxes):
        c, at = corrections(os.path.join(DATA, 'corrections', group, number + '.xz')), 0
        for i, b in enumerate(boxes):
            if b[6] == 0:
                lists[i] = [[v + w for v, w in zip(a, c[at + k:])] for k, a in ((0, lists[i][0]), (len(lists[i][0]), lists[i][1]))]
                at += len(lists[i][0]) + len(lists[i][1])
        assert at == len(c)
    with open(os.path.join(DATA, 'changed_files.json')) as f:
        change = json.load(f).get(module)
    return file_text(module[4:], boxes, [T.long_numbers(b[1], SETTING[b[1]][0], z, y) for b, (z, y) in zip(boxes, lists)], change)


if __name__ == '__main__':
    module, out = sys.argv[1:3]
    kept = os.path.join(DATA, 'definitions', *module.split('.')) + '.lean'
    if os.path.exists(kept):
        with open(kept, encoding='utf-8') as f:
            text = f.read()
    else:
        text = make(module)
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        sums = dict(line.rstrip('\n').split('\t') for line in f if line[0] != '#')
    if hashlib.sha256(text.encode()).hexdigest() != sums[module]:
        print(module + ': this text differs from the published one.', file=sys.stderr)
        sys.exit(3)
