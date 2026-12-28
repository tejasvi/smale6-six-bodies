#!/usr/bin/env python3
"""texts.py: writes the Lean texts R3CKD.. , DKPC.. , KZE3BZ.. and KZP.. : cells of certified tubes under three tests, and the files that use such cells.

    python3 texts.py MODULE OUT                 writes OUT/<path of MODULE>.lean
    python3 texts.py --list NAMES OUT [LANES]   every name in the file NAMES (one a line)
    python3 texts.py --all OUT [LANES]          all 31,148 texts, on LANES processors
    python3 texts.py --sums OUT [LANES]         module TAB SHA-256 of its text; writes nothing, OUT holds the texts that are read
    python3 texts.py --names                    the names of all modules

The tables hold the texts as they are, with one exception: the list `st` of a text (the centre polynomials of its cell, 20 long whole numbers) is the list `cenSt` of a cell of the
text that it imports, OUT/R3CKS/..lean or OUT/C147E/..lean, with every number in decimal digits.  In the tables stands only the name of that cell, @C7@, and the list is read out of
the imported text, which must lie in OUT already (INPUTS.tsv names the folders that write it).  Nothing is computed.  Every text is held against its published checksum.

Tables: data/texts-<k>.xz = blocks, each an xz stream with texts one behind the other; data/index.tsv.xz = one line `B, file, begin, length` for each block, then for each of its
texts: module, number of bytes in the block, SHA-256 of the whole text.  Python 3.8 or later, nothing but its standard library."""
import hashlib
import lzma
import multiprocessing
import os
import re
import sys
sys.dont_write_bytecode = True
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
READ = re.compile(r'^import ((?:R3CKS|C147E)\.\S+)$', re.M)
MARK = re.compile(r'@(\w+)@')
CELL = r'^namespace %s\n.*?def cenSt : List \(List \(ℕ × ℕ\)\) := (.*?)\n\n'
PAIR = re.compile(r'\((?:nat_lit )?(\w+), (?:nat_lit )?(\w+)\)')


def path(out, module): return os.path.join(out, *module.split('.')) + '.lean'


def blocks():
    """for each block: file, begin, length, and its texts (module, bytes, checksum)"""
    r = []
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt') as f:
        for l in f:
            a = l.rstrip('\n').split('\t')
            if a[0] == 'B': r.append((a[1], int(a[2]), int(a[3]), []))
            else: r[-1][3].append((a[0], int(a[1]), a[2]))
    return r


class Missing(Exception): pass


class Read:
    """the text that was read last: the files of one block mostly import the same few"""
    name = text = None

    @classmethod
    def cell(cls, out, module, name, cell):
        if cls.name != (out, name):
            p = path(out, name)
            if not os.path.exists(p): raise Missing('%s takes the numbers of a cell out of the text %s; please write that one first, to %s (INPUTS.tsv)' % (module, name, p))
            with open(p, encoding='utf-8') as f: cls.name, cls.text = (out, name), f.read()
        m = re.search(CELL % cell, cls.text, re.M | re.S)
        if not m: raise Missing('no cell %s in the text %s, which %s reads' % (cell, name, module))
        return '[' + ',\n  '.join('(%d, %d)' % (int(a, 0), int(b, 0)) for a, b in PAIR.findall(m[1])) + ']'


def some(job):
    """texts of one block, written to OUT or only summed: list of (module, checksum, '' or what is wrong)"""
    (name, begin, length, texts), want, out, write = job
    with open(os.path.join(DATA, name), 'rb') as f:
        f.seek(begin)
        raw = lzma.decompress(f.read(length))
    r, at = [], 0
    for module, n, sha in texts:
        frame, at = raw[at:at + n], at + n
        if want is not None and module not in want: continue
        t = frame.decode('utf-8')
        try:
            if '@' in t: t = MARK.sub(lambda m: Read.cell(out, module, READ.search(t)[1], m[1]), t)
        except Missing as e:
            r.append((module, '', str(e)))
            continue
        b = t.encode('utf-8')
        s = hashlib.sha256(b).hexdigest()
        r.append((module, s, '' if s == sha else 'other checksum than published: %s' % module))
        if write and s == sha:
            p = path(out, module)
            q = '%s.%d' % (p, os.getpid())
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(q, 'wb') as f: f.write(b)
            os.replace(q, p)
    return r


def run(want, out, lanes, write):
    jobs, found = [], set()
    for b in blocks():
        names = {t[0] for t in b[3]}
        if want is None or names & want: jobs.append((b, want, out, write))
        found |= names
    bad = [] if want is None else ['not in the tables: %s' % m for m in sorted(want - found)]
    n = 0
    if lanes > 1 and len(jobs) > 1: pool = multiprocessing.Pool(min(lanes, len(jobs)))
    for r in pool.imap(some, jobs) if lanes > 1 and len(jobs) > 1 else map(some, jobs):
        for module, s, wrong in r:
            if wrong: bad.append(wrong)
            else: n += 1
            if not write and s: print('%s\t%s' % (module, s))
    for l in bad[:20]: print('texts.py: ' + l, file=sys.stderr)
    if len(bad) > 20: print('texts.py: and %d more' % (len(bad) - 20), file=sys.stderr)
    if write and want is None or len(jobs) > 1: print('%d texts' % n, file=sys.stderr)
    return 3 if bad else 0


def main(a):
    lanes = lambda i: int(a[i]) if len(a) > i else 1
    if a[:1] == ['--names']:
        for b in blocks():
            for t in b[3]: print(t[0])
        return 0
    if a[:1] == ['--all'] and len(a) > 1: return run(None, a[1], lanes(2), True)
    if a[:1] == ['--sums'] and len(a) > 1: return run(None, a[1], lanes(2), False)
    if a[:1] == ['--list'] and len(a) > 2:
        with open(a[1]) as f: return run({l.split()[0] for l in f if l.strip()}, a[2], lanes(3), True)
    if len(a) == 2 and not a[0].startswith('-'): return run({a[0]}, a[1], 1, True)
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
