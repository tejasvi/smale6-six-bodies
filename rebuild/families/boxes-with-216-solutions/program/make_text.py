"""make_text.py MODULE OUT           writes the Lean file of MODULE to OUT/<its path>.lean
make_text.py LIST OUT [LANES]     every module named in the file LIST, LANES at a time (a box takes one to two minutes)

A box begins from the 216 solutions at the centre of another box, its seed (data/seeds.tsv, data/seeds.bin.zst). They are carried from centre to centre: first to the box
where the search began (data/boxes.tsv names its level), then down the halving grid to the box itself. The last digits of a file depend on this way, so the table keeps it.
Every written text is held against data/sums.xz; NOT THE PUBLISHED TEXT and code 1 mean: a damaged copy, or a system that changes last digits."""
import hashlib
import lzma
import os
import re
import subprocess
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import exact
import floating
import search
from grid import box_of
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
N = 216 * 5 + 2                      # numbers of one seed: five coordinates of each solution, then the two roots u
GROUP = [k // 108 for k in range(216)]
ID = re.compile(r'k(\d+)_(\d+)_(\d+)')
_s = {}


def setup():
    if not _s:
        _s['check'] = exact.BoxChecker(exact.Lib(DATA + '/library'))
        _s['float'] = floating.FloatSys(_s['check'])
        _s['boxes'] = {r[0]: r[1:] for r in (l.split() for l in open(DATA + '/boxes.tsv') if not l.startswith('#'))}
        with lzma.open(DATA + '/sums.xz', 'rt') as f:
            _s['sums'] = dict(l.split() for l in f)
        _s['seeds'] = [l.split()[1] for l in open(DATA + '/seeds.tsv') if not l.startswith('#')]
        raw = subprocess.run(['zstd', '-q', '-dc', '--long=27', DATA + '/seeds.bin.zst'], stdout=subprocess.PIPE, check=True).stdout
        _s['values'] = np.frombuffer(raw, dtype='<c16').reshape(-1, N)
        assert len(_s['values']) == len(_s['seeds'])
    return _s


def centre(b):
    bx = box_of(*map(int, ID.fullmatch(b).groups()))
    return bx, (bx['m1c'] / 2.0 ** 30, bx['m2c'] / 2.0 ** 30)


def above(b):
    """the box of the halving grid whose part b is: its centre has odd numbers"""
    L, i, j = map(int, ID.fullmatch(b).groups())
    odd = lambda x: (x - 1) // 2 if ((x - 1) // 2) % 2 else (x + 1) // 2
    return 'k%d_%d_%d' % (L - 1, odd(i), odd(j))


def text(b):
    s = setup()
    seed, level, driver = (int(x) for x in s['boxes'][b])
    v = s['values'][seed]
    X, u = [[v[5 * j + k] for k in range(5)] for j in range(216)], [v[N - 2], v[N - 1]]
    here = centre(s['seeds'][seed])[1]
    way = [b]
    while int(ID.fullmatch(way[-1]).group(1)) > level:
        way.append(above(way[-1]))
    for c in reversed(way):
        bx, there = centre(c)
        if here != there:
            Y, w, ok = search.track_path(s['float'], X, None, u, GROUP, here, there, nsteps=32)
            if not all(ok):
                continue             # the search went on from the values above
            if abs(w[0]) < abs(w[1]):
                Y, w = Y[108:] + Y[:108], [w[1], w[0]]
            X, u, here = Y, w, there
        if driver == 2 and c != b:   # the second driver handed plain Python numbers down the grid; these divide in another way than numpy's
            X, u = [[complex(z) for z in x] for x in X], [complex(z) for z in u]
    head, records, info = search.make_box(s['check'], s['float'], bx, X, GROUP, u, lambda m: None)
    if records is None:
        raise SystemExit('no certificate for %s: %s' % (b, info['fails'][:3]))
    return search.box_module(b, head, records)


def one(name, out):
    m = re.fullmatch(r'PTMBoxV4\.(k\d+_\d+_\d+)', name)
    if not m or m[1] not in setup()['boxes']:
        raise SystemExit('this program writes no file ' + name)
    t = text(m[1])
    f = os.path.join(out, 'PTMBoxV4', m[1] + '.lean')
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f + '.part%d' % os.getpid(), 'w', encoding='utf-8', newline='\n') as o:
        o.write(t)
    os.replace(f + '.part%d' % os.getpid(), f)
    if hashlib.sha256(t.encode()).hexdigest() != setup()['sums'].get(name):
        print('NOT THE PUBLISHED TEXT', name, flush=True)
        return 1
    return 0


if __name__ == '__main__':
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    if os.path.isfile(sys.argv[1]):
        from concurrent.futures import ProcessPoolExecutor
        L = open(sys.argv[1]).read().split()
        with ProcessPoolExecutor(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as p:
            sys.exit(sum(p.map(one, L, [sys.argv[2]] * len(L))) > 0)
    else:
        sys.exit(one(sys.argv[1], sys.argv[2]))
