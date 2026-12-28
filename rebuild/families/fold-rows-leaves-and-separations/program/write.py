"""Writes the Lean texts of this folder out of its tables.

    python3 -I -B program/write.py MODULE OUT          one text, to OUT/<path of the module>.lean
    python3 -I -B program/write.py all OUT [LANES]     all texts
    python3 -I -B program/write.py check - [LANES]     makes every text in memory and holds it against its sum, writes nothing

data/index.tsv.zst has one line a module: name, number of the table, place and length in it, SHA-256 of the text.
data/numbers-<number>.zst is a row of packed pieces, one for each module (each piece can be unpacked alone); what a piece holds
is said in fields.py. Needs Python 3.8 or later without further packages, and the program zstd."""
import hashlib, os, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import fields
DATA = os.path.join(os.path.dirname(HERE), 'data')

def unzip(b): return subprocess.run(['zstd', '-dcq'], input=b, stdout=subprocess.PIPE, check=True).stdout

def index():
    t = unzip(open(os.path.join(DATA, 'index.tsv.zst'), 'rb').read()).decode()
    return [(m, int(k), int(o), int(n), s) for m, k, o, n, s in (l.split('\t') for l in t.splitlines())]

def text(row):
    m, k, o, n, s = row
    t = os.path.join(DATA, 'numbers-%02d.zst' % k)
    if not os.path.exists(t): sys.exit('the table data/numbers-%02d.zst is not here, DATA.tsv says its size and its sum' % k)
    with open(t, 'rb') as f: f.seek(o); b = f.read(n)
    d = fields.unpack(unzip(b)).encode()
    if hashlib.sha256(d).hexdigest() != s: sys.exit('the text of %s has another sum' % m)
    return d

def write(a):
    row, out = a; d = text(row)
    if out != '-':
        p = os.path.join(out, row[0].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'wb') as f: f.write(d)
    return len(d)

if __name__ == '__main__':
    what, out = sys.argv[1:3]; I = index()
    if what in ('all', 'check'):
        with ProcessPoolExecutor(int(sys.argv[3]) if len(sys.argv) > 3 else 4) as p: r = list(p.map(write, [(x, '-' if what == 'check' else out) for x in I], chunksize=8))
        print('texts', len(r), 'bytes', sum(r), 'all sums right')
    else:
        r = [x for x in I if x[0] == what]
        if not r: sys.exit('no module of this name here: ' + what)
        write((r[0], out))
