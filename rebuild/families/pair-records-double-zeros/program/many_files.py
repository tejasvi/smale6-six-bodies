#!/usr/bin/env python3
"""python3 -I -B many_files.py NAMES OUT [N]: the texts of all modules named in the file NAMES, one a line, on N processes (N not given: all processors)"""
import multiprocessing
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pair_record as R  # noqa: E402

PART = 100                             # names for one call of a process


def write(job):
    root, cell, mods, out = job
    prog, rows_txt = R.start(root)
    head, line = R.read_cell(os.path.join(root, 'data', 'cells', cell + '.xz'))
    done = []
    for i, rec in enumerate(head['records']):
        m = R.name_of(cell, rec)
        if m in mods:
            R.put(out, m, R.one_text(prog, rows_txt, head, line, i))
            done.append(m)
    return done


def main():
    a = sys.argv[1:]
    if len(a) not in (2, 3):
        raise SystemExit('usage: many_files.py NAMES OUT [N]')
    root = os.path.dirname(R.HERE)
    mods = set(open(a[0]).read().split())
    cells = {}
    for m in sorted(mods):
        p = m.split('.')
        if m.startswith('NPMP1.SP.') and len(p) == 4 and os.path.isfile(os.path.join(root, 'data', 'cells', p[2] + '.xz')):
            cells.setdefault(p[2], []).append(m)
    jobs = [(root, c, set(z[k:k + PART]), a[1]) for c, z in sorted(cells.items()) for k in range(0, len(z), PART)]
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
