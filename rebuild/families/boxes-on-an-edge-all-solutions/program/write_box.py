#!/usr/bin/env python3
"""write_box.py MODULE OUT      the Lean text of a module and of the 15 other modules of its box (two to three minutes)
write_box.py --all OUT        all boxes, one process a box (env WORKERS, default: all processors); a box whose files stand there is not done again
write_box.py --boxes          the boxes: name, centre and half width in x, centre and half width in |t|, sign of t

The numbers of a box stand in its name T0Box.BN<x>w<w>T<t>h<h><m or p> or C41T0Box.BN..: x from -(x+w)/8192 to -(x-w)/8192, |t| from (t-h)/8192 to (t+h)/8192, t negative (m) or positive (p)."""
import concurrent.futures, os, re, subprocess, sys, tempfile
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); PARTS = ['DataV1', 'BaseV1'] + ['P%02dV1' % j for j in range(12)] + ['PairsV1', 'FinalV1']


def boxes():
    with open(os.path.join(os.path.dirname(HERE), 'data', 'boxes.tsv')) as f: return [l.strip() for l in f if l.strip() and l[0] != '#']


def numbers(name):
    x, w, t, h, sign = re.fullmatch(r'(?:C41)?T0Box\.BN(\d+)w(\d+)T(\d+)h(\d+)([mp])', name).groups()
    return [str(F(int(a), 8192)) for a in ('-' + x, w, t, h)] + ['1' if sign == 'p' else '-1']


def write(module, out):
    m = re.fullmatch(r'((?:C41)?T0Box\.BN\w+?[mp])(%s)' % '|'.join(PARTS), module)
    if not m or m[1] not in boxes(): sys.exit('no such module here: ' + module)
    pkg, name = m[1].split('.'); d = os.path.join(out, pkg); os.makedirs(d, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=d) as tmp:      # several calls may write into the same OUT: write aside, then rename
        subprocess.run([sys.executable, '-B', os.path.join(HERE, 't0_box.py'), *numbers(m[1]), tmp, name[1:], pkg], check=True)
        for p in PARTS: os.replace(os.path.join(tmp, name + p + '.lean'), os.path.join(d, name + p + '.lean'))


def one(job):
    name, out = job
    if all(os.path.exists(os.path.join(out, *(name + p).split('.')) + '.lean') for p in PARTS): return 0
    return subprocess.run([sys.executable, '-B', os.path.abspath(__file__), name + 'FinalV1', out]).returncode


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--boxes']:
        for n in boxes(): print(n, *numbers(n), sep='\t')
    elif len(a) == 2 and a[0] == '--all':
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS') or os.cpu_count())) as ex: bad = sum(c != 0 for c in ex.map(one, [(n, a[1]) for n in boxes()]))
        print('boxes that failed: %d' % bad); sys.exit(1 if bad else 0)
    elif len(a) == 2: write(*a)
    else: sys.exit(__doc__)
