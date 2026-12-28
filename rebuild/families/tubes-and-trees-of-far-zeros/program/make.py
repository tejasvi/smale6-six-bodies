"""make.py MODULE OUT: writes the Lean text of one module FARB1.* to OUT/<path>.lean.
make.py short OUT / certificates OUT / all OUT: all files of that kind, on all processors."""
import json
import multiprocessing as mp
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'program'))
sys.dont_write_bytecode = True
import fill

CERT, SHORT = os.path.join(HERE, 'data', 'certificates'), os.path.join(HERE, 'data', 'short')


def program(out):
    """program/tubecert.cpp, built once for this output folder"""
    p = os.path.join(out, '.program', 'tubecert')
    if not os.path.isfile(p):
        cc = os.environ.get('CXX') or shutil.which('c++') or shutil.which('g++') or shutil.which('clang++') or sys.exit('a C++ compiler is needed (c++, g++ or clang++)')
        os.makedirs(os.path.dirname(p), exist_ok=True)
        subprocess.run([cc, '-O2', '-std=c++17', '-ffp-contract=off', '-o', p + '.new%d' % os.getpid(), os.path.join(HERE, 'program', 'tubecert.cpp')], check=True)
        os.replace(p + '.new%d' % os.getpid(), p)
    return p


def index():
    """certificate module -> (file, place, length)"""
    s = subprocess.run(['zstd', '-dcq', os.path.join(CERT, 'index.tsv.zst')], check=True, capture_output=True, text=True).stdout
    return {a: (b, int(c), int(d)) for a, b, c, d in (l.split('\t') for l in s.split('\n') if l)}


def certificate(a):
    m, (f, at, n), p, out = a
    with open(os.path.join(CERT, f), 'rb') as h:
        h.seek(at)
        r = subprocess.run(['zstd', '-dcq'], input=h.read(n), check=True, capture_output=True).stdout      # the record as hexadecimal digits
    t = subprocess.run([p, 'dec'], input=bytes.fromhex(r.decode()), check=True, capture_output=True).stdout
    fill.write(out, m, t.decode())


def layer(a):
    f, out = a
    n = 0
    for t, L, H, C in fill.blocks(os.path.join(SHORT, f)):
        parts = fill.PLACE.split(t)
        for i, l in enumerate(L):
            m = H[i] + '.' + l
            fill.write(out, m, fill.fill(parts, m, [q[i] for q in C]))
            n += 1
    return n


if __name__ == '__main__':
    what, out = sys.argv[1], os.path.abspath(sys.argv[2])
    if what in ('short', 'certificates', 'all'):
        n = 0
        with mp.Pool() as P:
            if what != 'certificates':
                n += sum(P.imap_unordered(layer, [(f, out) for f in sorted(set(json.load(open(SHORT + '/index.json')).values()))]))
            if what != 'short':
                p = program(out)
                n += sum(1 for _ in P.imap_unordered(certificate, [(m, x, p, out) for m, x in sorted(index().items())], 16))
        print(n, 'files written')
    elif what.startswith('FARB1.C.'):
        x = index().get(what) or sys.exit('no such module: ' + what)
        certificate((what, x, program(out), out))
    else:
        sys.argv = ['fill.py', SHORT, what, out]
        fill.main()
