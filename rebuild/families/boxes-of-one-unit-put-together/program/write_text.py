#!/usr/bin/env python3
"""write_text.py MODULE OUT              writes the Lean text of one module to OUT/<module>.lean
write_text.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

Every text is held against its SHA-256 in data/new_sums.tsv; if one differs, its name is printed and the program ends with 1."""
import hashlib
import json
import lzma
import os
import sys
from multiprocessing import Pool

import closing_text
import unit_text

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
CHARTS = [z.rstrip('\n').split('\t') for z in open(os.path.join(DATA, 'charts.tsv'))]


def one(job):
    """writes one text in one step; the name of the module if it is not the published text"""
    module, line, out, want = job
    if line.startswith('['): text = closing_text.text(*json.loads(line)[1:]).encode()
    else:
        _, files, box, charts, word, *other = line.split('\t'); other = [x.split(' ') for x in other] or [[], []]
        text = unit_text.text(module, int(files), [int(x) for x in box.split(' ')], [CHARTS[int(c)] for c in charts.split(' ')], word, *other).encode()
    os.makedirs(out, exist_ok=True); part = os.path.join(out, '.%s.part%d' % (module, os.getpid()))
    with open(part, 'wb') as f: f.write(text)
    os.replace(part, os.path.join(out, module + '.lean'))
    return '' if hashlib.sha256(text).hexdigest() == want else module


def main(a):
    if len(a) == 2 and a[0] != '--all': names, out, jobs = [a[0]], a[1], 1
    elif len(a) in (3, 4) and a[0] == '--all': names, out, jobs = [z.strip() for z in open(a[1]) if z.strip()], a[2], int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    sums = {z.split('\t')[0]: z.split('\t')[1] for z in open(os.path.join(DATA, 'new_sums.tsv'))}; want = set(names); unknown = sorted(want - set(sums))
    if unknown: sys.exit('no module of this folder: ' + unknown[0])
    work = []
    for table, first, end in (('units.txt.xz', 0, '\t'), ('closings.txt.xz', 2, '"')):         # a line begins with the name of the module, or with [" and the name
        if any(m.startswith('X1CertU_') != (first > 0) for m in want):
            with lzma.open(os.path.join(DATA, table), 'rt') as f:
                for z in f:
                    m = z[first:z.index(end, first)]
                    if m in want: work.append((m, z.rstrip('\n'), out, sums[m]))
    if jobs > 1 and len(work) > 1:
        with Pool(jobs) as pool: bad = [m for m in pool.imap_unordered(one, work) if m]
    else: bad = [m for m in map(one, work) if m]
    for m in bad: print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr)
    return 1 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
