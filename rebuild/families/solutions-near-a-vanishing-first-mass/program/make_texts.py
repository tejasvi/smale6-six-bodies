"""make_texts.py NAME|@LIST|all OUT [PROCESSES]: writes the Lean files of the leaves and holds each against its SHA-256."""
import hashlib
import lzma
import multiprocessing
import os
import struct
import sys
import time
from fractions import Fraction

import leaf
import row_files

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
SINGLE, JOINED, END, ROWS = 'D3PTMN3BLnLeaf_', 'D3PTMN3BLnLeafB_', '_v2_s', 'S0SL.'
NU = {k: (Fraction(a, 32768), Fraction(r, 32768)) for k, a, r in (('3', 256, 256), ('4', 912, 400), ('22', 663, 151), ('23', 939, 127), ('24', 1178, 114))}     # centre and half width of nu


def table(name):
    with open(os.path.join(DATA, name)) as f:
        return dict(line.rstrip('\n').split('\t', 1) for line in f)


def tag_part(tag):
    return tag[:7]


def lines_of(path):
    if not os.path.exists(path):
        return {}
    with lzma.open(path, 'rt') as f:
        return dict(line.rstrip('\n').split(' ', 1) for line in f)


class Tables:
    def __init__(self):
        self.rows, self.joined, self.sums, self.starts = table('rows.tsv'), table('joined.tsv'), table('sums.tsv'), {}
        with open(os.path.join(DATA, 'first_form.txt')) as f:
            self.first = set(f.read().split())
        with open(os.path.join(DATA, 'own_numbers.txt')) as f:      # cell, then the solutions with other than the usual shortening: 17s 23f
            self.how = {c[0]: {int(w[:-1]): w[-1] for w in c[1:]} for c in map(str.split, f)}
        self.cells = table('cells_of_files.tsv')                    # files whose cells do not follow the rule of row_files.groups
        with open(os.path.join(DATA, 'further_starts.txt')) as f:   # solutions that only a file S0SL.* carries, not the file of the cell
            self.further = {c[0]: c[1:] for c in map(str.split, f)}
        self.whole = {}                                             # cells without a file of their own, as in starts/
        self.of_whole = {}                                          # for these cells: a solution, the test that excludes it and the numbers of the test
        self.file_of = {}

    def leaves(self, name):
        """the leaves of a file"""
        return self.joined[name].split() if name.startswith(JOINED) else [name[len(SINGLE):-len(END)]]

    def box(self, tag):
        """the cell of a leaf: S0S_r06c10_r3_R2_n013 = row of cells, range of nu, root, and one digit for every halving of both sides"""
        row, r, root, path = tag.rsplit('_', 3)
        a0, a1, t0, t1 = map(Fraction, self.rows[row].split())
        a, ra, t, rt = (a0 + a1) / 2, (a1 - a0) / 2, (t0 + t1) / 2, (t1 - t0) / 2
        for d in path[1:].replace('T', ''):
            ra, rt = ra / 2, rt / 2
            a, t = a + (ra if int(d) & 1 else -ra), t + (rt if int(d) & 2 else -rt)
        return NU[r[1:]] + (a, ra, t, rt), root[1:]

    def reader(self, name):
        """the cells that a file S0SL.<row>_R<root>.b<k> reads, and the files that hold them"""
        group, k = name[len(ROWS):].rsplit('.b', 1)
        if not self.file_of:
            self.file_of = {t: m for m, tags in self.joined.items() for t in tags.split()}
        self.start(group + '_nT', False)
        if name in self.cells:
            words = [w.partition(':') for w in self.cells[name].split()]
            cells, only = [group + '_' + w[0] for w in words], [set(map(int, w[2].split(','))) if w[2] else None for w in words]
        else:
            lines = {t: s for d in (self.starts, self.whole) for t, s in d[tag_part(group)].items() if t.startswith(group + '_n')}
            cells = row_files.groups(lines, {t: len(s.split()) - 1 for t, s in lines.items()})[int(k)]
            only = [None] * len(cells)
        return group, cells, only, [self.file_of.get(t, SINGLE + t + END) for t in cells if t not in self.whole[tag_part(t)]]

    def tests(self, tag):
        """the tests of a cell without a file: number of a solution -> words; a solution that is not named has the fifth test"""
        return {int(n): w for n, w in (x.split(':') for x in self.of_whole[tag_part(tag)].get(tag, '').split())}

    def start(self, tag, parsed=True, further=False):
        """u2, u3 at the centre, and for every class its number, the exponents and the scaled centre"""
        part = tag_part(tag)
        if part not in self.starts:
            self.starts, self.whole, self.of_whole = ({part: lines_of(os.path.join(DATA, d, part + '.txt.xz'))} for d in ('starts', 'whole', 'tests'))
        if not parsed:
            return None
        root, *classes = (self.starts[part].get(tag) or self.whole[part][tag]).split()
        if further:
            classes = sorted(classes + self.further.get(tag, []))           # the first two digits are the number
        out = []
        for c in classes:
            v = struct.unpack('>11b10d', bytes.fromhex(c))
            out.append((v[0], list(v[1:6]), list(v[6:11]), [complex(a, b) for a, b in zip(v[11::2], v[12::2])]))
        a = struct.unpack('>4d', bytes.fromhex(root))
        return [complex(a[0], a[1]), complex(a[2], a[3])], out


TABLES = Tables()
WORK = []


def text(name):
    if not WORK:
        WORK.append(leaf.Work())
    if name.startswith(ROWS):
        group, tags, only, modules = TABLES.reader(name)
        a0, a1, t0, t1 = map(Fraction, TABLES.rows[group.rsplit('_', 2)[0]].split())
        row, parts = ((a0 + a1) / 2, (a1 - a0) / 2, (t0 + t1) / 2, (t1 - t0) / 2), []
        for t, numbers in zip(tags, only):
            root, classes = TABLES.start(t, further=True)
            classes = [c for c in classes if numbers is None or c[0] in numbers]
            absent = {int(c[:2], 16) for c in TABLES.further.get(t, ())}
            parts.append(row_files.cell_text(WORK[0], group, t, row, TABLES.box(t)[0], root, classes, t in TABLES.first, TABLES.how.get(t, {}), absent,
                                             t in TABLES.whole[tag_part(t)], TABLES.tests(t)))
        return row_files.file_text(name, group, tags, parts, modules)
    tags, parts = TABLES.leaves(name), []
    for tag in tags:
        box, root = TABLES.box(tag)
        parts.append(leaf.text(leaf.compute(WORK[0], box, *TABLES.start(tag), first=tag in TABLES.first), tag, root))
    return leaf.joined(name, tags, parts) if name.startswith(JOINED) else parts[0]


def write(name):
    t0 = time.time()
    try:
        s = text(name)
    except ArithmeticError as x:
        return name, 'FAILED: %s' % x, time.time() - t0
    p = os.path.join(OUT, *name.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.%d' % os.getpid(), 'w', encoding='utf-8') as f:
        f.write(s)
    os.replace(p + '.%d' % os.getpid(), p)
    good = hashlib.sha256(s.encode()).hexdigest() == TABLES.sums[name]
    return name, 'right' if good else 'other last digits than the published file', time.time() - t0


if __name__ == '__main__':
    what, OUT, processes = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 1
    names = sorted(TABLES.sums) if what == 'all' else open(what[1:]).read().split() if what[0] == '@' else [what]
    unknown = [n for n in names if n not in TABLES.sums]
    if unknown:
        sys.exit('no such file in this folder: ' + ' '.join(unknown[:5]))
    os.makedirs(OUT, exist_ok=True)
    bad = 0
    pool = multiprocessing.get_context('fork').Pool(processes) if processes > 1 else None
    for name, state, seconds in (pool.imap_unordered(write, names) if pool else map(write, names)):
        bad += state != 'right'
        print(name, state, '%.0f s' % seconds, flush=True)
    print('%d files, %d right' % (len(names), len(names) - bad))
    sys.exit(3 if bad else 0)
