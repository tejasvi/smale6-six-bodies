"""make_texts.py NAME OUT | @LIST OUT LANES | all OUT LANES: Lean files C143CORNU.CPData.*, each held against its SHA-256"""
import hashlib
import lzma
import multiprocessing
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
data = os.path.join(os.path.dirname(here), 'data')

import chart
import lean_text

MOST = 128            # leaves in one file
sheets = {}


class Sheet:
    """the tree over one solution: which boxes are cut (s; r: cut later than the others), the six radii of every leaf, and which files there are"""
    def __init__(self, k):
        with lzma.open(os.path.join(data, 'sheet%d.txt.xz' % k), 'rt') as f:
            shape = f.readline().strip()
            self.radii = f.read().split('\n')
        self.name, self.shape, self.first, self.count = 'C143CORNU.CPData.S%d' % k, {}, {}, {}
        letters = iter(shape)
        leaves = 0

        def read(path):
            nonlocal leaves
            self.first[path] = leaves
            self.shape[path] = letter = next(letters)
            if letter != 'l':
                for d in '0123':
                    read(path + d)
            else:
                leaves += 1
            self.count[path] = leaves - self.first[path]
        read('')
        self.files = {}

        def share(path):
            if self.count[path] <= MOST:
                self.files['L' + (path or 'root')] = path
                return
            self.files['C' + (path or 'root')] = path
            for d in '0123':
                share(path + d)
        share('')
        self.files['Top'] = None

    def part(self, path):
        return '%s.%s%s' % (self.name, 'L' if self.count[path] <= MOST else 'C', path or 'root')

    def write(self, short):
        path, name = self.files[short], '%s.%s' % (self.name, short)
        if path is None:
            return lean_text.last_file(name + '', self.part(''))
        if short[0] == 'C':
            return lean_text.join_file(name, path, chart.box_at(path), [self.part(path + d) for d in '0123'])
        rows, base = [], self.first[path]

        def go(p, box, y, later=False):
            if self.shape[p] == 'r':
                y, later = chart.middle(box, y), True
            if self.shape[p] != 'l':
                return [go(p + str(k), *chart.step(box, y, k, (8,) if later else (1, 4)), later) for k in range(4)]
            polynomial, inverse = chart.leaf(box, y, later)
            radii = [int(x, 16) for x in self.radii[base + len(rows)].split()]
            rows.append(polynomial + radii + inverse)
            return len(rows) - 1
        box, y = chart.root_at(int(self.name[-1]), path)
        return lean_text.leaf_file(name, path, box, go(path, box, y), rows)


def sheet(k):
    if k not in sheets:
        sheets[k] = Sheet(k)
    return sheets[k]


def split(name):
    p = name.split('.')
    if len(p) != 4 or p[:2] != ['C143CORNU', 'CPData'] or p[2] not in ('S0', 'S1', 'S2', 'S3', 'S4') or p[3] not in sheet(int(p[2][1])).files:
        sys.exit('no file of this folder: ' + name)
    return int(p[2][1]), p[3]


def write(job):
    out, name = job
    k, short = split(name)
    text = sheet(k).write(short).encode()
    path = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open('%s.part%d' % (path, os.getpid()), 'wb') as f:
        f.write(text)
    os.replace('%s.part%d' % (path, os.getpid()), path)
    return name, hashlib.sha256(text).hexdigest()


def main():
    what, out = sys.argv[1:3]
    lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    chart.load()
    if what == 'all':
        names = ['C143CORNU.CPData.S%d.%s' % (k, f) for k in range(5) for f in sheet(k).files]
    else:
        names = open(what[1:]).read().split() if what[0] == '@' else [what]
    for n in names:
        split(n)
    sums = dict(line.split()[:2] for line in lzma.open(os.path.join(data, 'sums.tsv.xz'), 'rt'))
    right = 0
    with multiprocessing.get_context('fork').Pool(lanes) as pool:
        for name, got in pool.imap_unordered(write, [(out, n) for n in names]):
            right += got == sums.get(name)
            if got != sums.get(name):
                print('another sum: ' + name, flush=True)
    print('%d files written, %d as published, %d other' % (len(names), right, len(names) - right))
    sys.exit(0 if right == len(names) else 1)


if __name__ == '__main__':
    main()
