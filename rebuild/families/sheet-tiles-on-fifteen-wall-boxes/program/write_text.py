#!/usr/bin/env python3
"""write_text.py MODULE OUT      writes the Lean text of one module AL2FK_<wall>_<number> to OUT/<module>.lean
write_text.py all OUT [JOBS]   writes all texts, JOBS at a time (without a number: one for each processor)

Python alone, no other library. Every text is held against its SHA-256 in data/sums.tsv.xz; if one differs, its name is printed and the program ends with 1."""
import hashlib, lzma, multiprocessing as mp, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import tiles as T
DATA = os.path.join(HERE, '..', 'data')
def sums():
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: return dict(l.rstrip('\n').split('\t') for l in f)
def lines(wall):
    with lzma.open(os.path.join(DATA, 'tiles', wall + '.xz'), 'rt', encoding='ascii') as f: yield from f
def write(a):
    line, want, out = a; m = line[:line.index('\t')]; t = T.decode(line).encode(); os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, m + '.lean'), 'wb') as f: f.write(t)
    ok = hashlib.sha256(t).hexdigest() == want
    if not ok: print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr)
    return ok
def main(a):
    if len(a) >= 2 and a[0] == 'all':
        S = sums(); n = bad = 0; J = ((l, S[l[:l.index('\t')]], a[1]) for w in sorted(f[:-3] for f in os.listdir(os.path.join(DATA, 'tiles'))) for l in lines(w))
        with mp.Pool(int(a[2]) if len(a) > 2 else None) as P:
            for ok in P.imap_unordered(write, J, 1): n += 1; bad += not ok
        print(n, 'files written,', bad, 'with another sum'); return 1 if bad else 0
    if len(a) != 2: sys.exit(__doc__)
    q = re.fullmatch(r'AL2FK_([a-z0-9]+)_\d{4}', a[0])
    if not q or not os.path.exists(os.path.join(DATA, 'tiles', q[1] + '.xz')): sys.exit('no module of this folder: ' + a[0])
    for l in lines(q[1]):
        if l.startswith(a[0] + '\t'): return 0 if write((l, sums()[a[0]], a[1])) else 1
    sys.exit('no module of this folder: ' + a[0])
if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
