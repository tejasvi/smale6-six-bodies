#!/usr/bin/env python3
"""print_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, check (no text is written, every sum is compared; OUT/made_sums.tsv) or check@FILE
DATA/index.tsv.xz: module TAB part TAB 0 TAB SHA-256 of its text.  DATA/part_NNN.xz: the stored forms (records.py), \\x05 module, end of line, form.
In the environment: ROOTS = the compiled program roots.cpp."""
import hashlib
import lzma
import os
import sys
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import records  # noqa: E402

DATA, OUT, INDEX, PARTS, SOLVER = None, None, {}, {}, None


def begin(data, out):
    global DATA, OUT, SOLVER
    DATA, OUT = data, out
    SOLVER = records.Solver(os.environ['ROOTS'])
    if not INDEX:
        for l in lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt').read().split('\n'):
            if l:
                m, k, n, s = l.split('\t')
                INDEX[m] = int(k), int(n), s


def stored(m):
    k = INDEX[m][0]
    if k not in PARTS:
        while len(PARTS) > 1:
            PARTS.pop(next(iter(PARTS)))
        PARTS[k] = dict(x.split(b'\n', 1) for x in lzma.open(os.path.join(DATA, 'part_%03d.xz' % k)).read().split(b'\x05')[1:])
    return PARTS[k][m.encode()].decode('utf-8')


def some(a):
    write, modules = a
    r = []
    for m in modules:
        b = records.decode(stored(m), SOLVER).encode('utf-8')
        if write:
            p = os.path.join(OUT, *m.split('.')) + '.lean'
            os.makedirs(os.path.dirname(p), exist_ok=True)
            q = '%s.%d' % (p, os.getpid())
            with open(q, 'wb') as g:
                g.write(b)
            os.replace(q, p)
        r.append((m, hashlib.sha256(b).hexdigest()))
    return r


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    check = what.startswith('check')
    os.makedirs(out, exist_ok=True)
    begin(data, out)
    want = list(INDEX)
    if '@' in what:
        want = list(dict.fromkeys(l.split()[0] for l in open(what.split('@', 1)[1]) if l.strip()))
    elif what not in ('all', 'check'):
        want = [what]
    absent = [m for m in want if m not in INDEX]
    jobs, n = [], 99
    for m in sorted((m for m in want if m in INDEX), key=lambda m: INDEX[m][0]):        # up to 100 files at a time, one part after the other
        if n >= 32 or len(jobs[-1][1]) >= 100 or INDEX[jobs[-1][1][-1]][0] != INDEX[m][0]:
            jobs.append((not check, []))
            n = 0
        jobs[-1][1].append(m)
        n += INDEX[m][1]
    right = wrong = 0
    made = open(os.path.join(out, 'made_sums.tsv'), 'w') if check else None
    if lanes > 1:
        pool = ProcessPoolExecutor(lanes, initializer=begin, initargs=(data, out))
        results = pool.map(some, jobs)
    else:
        results = map(some, jobs)
    for r in results:
        for m, s in r:
            if made:
                made.write('%s\t%s\n' % (m, s))
            if INDEX[m][2] == s:
                right += 1
            else:
                wrong += 1
                print('OTHER SUM', m, file=sys.stderr)
    if made:
        made.close()
    for m in absent[:20]:
        print('NOT IN THE TABLES', m, file=sys.stderr)
    print('texts right %d, other sum %d, asked for and not in the tables %d' % (right, wrong, len(absent)))
    sys.exit(0 if wrong == 0 and not absent else 1)


if __name__ == '__main__':
    main()
