"""make.py MODULE OUT: writes the Lean text of MODULE to OUT/<path>.lean;  make.py all OUT: all texts, on all processors."""
import hashlib
import multiprocessing as mp
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'program'))
sys.dont_write_bytecode = True
import fields

DATA = os.path.join(HERE, 'data')


def index():
    """module -> (file, place, length, SHA-256 of the text)"""
    s = subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'index.tsv.zst')], check=True, capture_output=True, text=True).stdout
    return {a: (b, int(c), int(d), h) for a, b, c, d, h in (l.split('\t') for l in s.split('\n') if l)}


def write(a):
    m, (f, at, n, h), out = a
    with open(os.path.join(DATA, f), 'rb') as r:
        r.seek(at)
        t = fields.unpack(subprocess.run(['zstd', '-dcq'], input=r.read(n), check=True, capture_output=True).stdout).encode()
    if hashlib.sha256(t).hexdigest() != h:
        sys.exit('damaged data: ' + m)
    p = os.path.join(out, m.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'wb') as w:
        w.write(t)


if __name__ == '__main__':
    what, out = sys.argv[1], os.path.abspath(sys.argv[2])
    ix = index()
    if what == 'all':
        with mp.Pool() as P:
            print(sum(1 for _ in P.imap_unordered(write, [(m, x, out) for m, x in sorted(ix.items())], 4)), 'files written')
    elif what in ix:
        write((what, ix[what], out))
    else:
        sys.exit('no such module: ' + what)
