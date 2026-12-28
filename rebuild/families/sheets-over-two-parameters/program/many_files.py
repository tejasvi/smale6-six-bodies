#!/usr/bin/env python3
"""python3 -I -B many_files.py NAMES OUT [N]: the texts of all modules named in the file NAMES, one a line, on N processes (N not given: all processors)"""
import bisect
import multiprocessing
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sheet_text as W  # noqa: E402


def write(job):
    root, k, mods, out = job
    S = W.systems(root)
    head, line, texts = W.read_table(os.path.join(root, 'data', 'tables', '%04d.xz' % k))
    done = []
    for i, m in enumerate(head['names']):
        if m in mods:
            with open(os.path.join(out, m + '.lean'), 'w', encoding='ascii', newline='\n') as f:
                f.write(W.one_text(S, head, line, texts, i))
            done.append(m)
    return done


def main():
    a = sys.argv[1:]
    if len(a) not in (2, 3):
        raise SystemExit('usage: many_files.py NAMES OUT [N]')
    root = os.path.dirname(W.HERE)
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(root, 'data', 'index.tsv')) if not l.startswith('#')]
    first = [r[1] for r in rows]
    mods = set(open(a[0]).read().split())
    tables = {}
    for m in mods:
        k = bisect.bisect_right(first, m) - 1
        if k >= 0:
            tables.setdefault(int(rows[k][0]), set()).add(m)
    os.makedirs(a[1], exist_ok=True)
    jobs = [(root, k, z, a[1]) for k, z in sorted(tables.items())]
    done = set()
    if jobs:
        with multiprocessing.Pool(min(int(a[2]) if len(a) == 3 else os.cpu_count(), len(jobs))) as pool:
            for r in pool.imap_unordered(write, jobs, 1):
                done.update(r)
    left = sorted(mods - done)
    if left:
        raise SystemExit('%d of these names are not in the tables, the first is %s' % (len(left), left[0]))


if __name__ == '__main__':
    main()
