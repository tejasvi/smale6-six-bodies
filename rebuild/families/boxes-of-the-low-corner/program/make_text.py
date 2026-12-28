"""make_text.py MODULE OUT        writes the Lean file of MODULE to OUT/<its path>.lean (with a file above the boxes come the others of its class)
make_text.py ABOVE OUT         all files above the certificates (seconds)
make_text.py ALL OUT [LANES]   every file, LANES processes (about 70 processor hours)"""
import os
import re
import sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import part1
import part2
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
CLASSES = ('11', '1w', 'w1', 'ww', 'ww2')
_tab = {}


def boxes1():
    if 'p1' not in _tab:
        b, h = {}, []
        for l in open(DATA + '/part1_boxes.tsv'):
            r = l.split()
            if r[0] != '#':
                x = tuple(F(v) for v in r[1:7])
                if r[0] == 'hole':
                    h.append(x)
                else:
                    b[int(r[0])] = x
        _tab['p1'] = b, h
    return _tab['p1']


def tree(st, cn):
    if (st, cn) not in _tab:
        _tab[st, cn] = part2.read_tree(open('%s/tree_%s_%s.tsv' % (DATA, st, cn)))
    return _tab[st, cn]


def put(out, name, text):
    f = os.path.join(out, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.part%d' % os.getpid(), 'w', encoding='utf-8', newline='\n') as o:
        o.write(text)
    os.replace(f + '.part%d' % os.getpid(), f)


def one(name, out):
    m = re.fullmatch(r'PieceB1\.D1\.B(\d{5})_(11|1w|w1|ww2?)', name)
    if m:
        return put(out, name, part1.class_text(int(m[1]), m[2], boxes1()[0][int(m[1])]))
    m = re.fullmatch(r'PieceB1\.D2([CL]?)\.W(\d{5,})_(11|1w|w1|ww2?)', name)
    if m:
        st, i = {'': 'main', 'C': 'corner', 'L': 'edge'}[m[1]], int(m[2])
        i, b, _, line = next(v for v in tree(st, m[3]).values() if v[0] == i and v[2] is None)
        text, new = part2.class_text(st, i, m[3], b)
        old = [line['mode'], ','.join(line['signs']) or '-', line['x6'] or '-', ','.join(line['esigns']) or '-'] + [line['choice'][k] for k in ('EH', 'ERp', 'EM')] + ['-' if line['Mn'] is None else str(line['Mn'])]
        if new != old:
            raise SystemExit('%s: the table says %s, the certificate %s' % (name, old, new))
        return put(out, name, text)
    m = re.fullmatch(r'PieceB1\.P1C(\d{4})', name)
    if m:
        return put(out, name, part1.chunk_text(int(m[1]), boxes1()[0]))
    if re.fullmatch(r'PieceB1\.P1(S\d{4}|DefsV1|TopV1)', name):
        files = part1.above(*boxes1())
    else:
        m = re.fullmatch(r'PieceB1\.P2([CL]?)(?:C\d{3,}|SB\d{3}|S\d\d|T)_(11|1w|w1|ww2?)', name)
        if not m:
            raise SystemExit('this program writes no file ' + name)
        st = {'': 'main', 'C': 'corner', 'L': 'edge'}[m[1]]
        files = part2.above(st, m[2], tree(st, m[2]))
    if name not in files:
        raise SystemExit('there is no file ' + name)
    for n, t in files.items():
        put(out, n, t)


def above(out):
    b, h = boxes1()
    for k in sorted({(i - 1) // 8 for i in b}):
        put(out, 'PieceB1.P1C%04d' % k, part1.chunk_text(k, b))
    for n, t in part1.above(b, h).items():
        put(out, n, t)
    for st in ('main', 'corner', 'edge'):
        for cn in CLASSES:
            for n, t in part2.above(st, cn, tree(st, cn)).items():
                put(out, n, t)


def certificates():
    L = ['PieceB1.D1.B%05d_%s' % (i, c) for i in sorted(boxes1()[0]) for c in CLASSES]
    return L + ['PieceB1.%s.W%05d_%s' % (part2.FOLDER[st], v[0], c) for st in ('main', 'corner', 'edge') for c in CLASSES for v in tree(st, c).values() if v[2] is None]


if __name__ == '__main__':
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    what, out = sys.argv[1:3]
    if what == 'ABOVE':
        above(out)
    elif what == 'ALL':
        from concurrent.futures import ProcessPoolExecutor
        above(out)
        L = certificates()
        with ProcessPoolExecutor(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as p:
            for _ in p.map(one, L, [out] * len(L), chunksize=4):
                pass
    else:
        one(what, out)
