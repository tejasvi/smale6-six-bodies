"""make_text.py: the Lean files of the lattices from data/lattices.tsv.

    make_text.py MODULE OUT               one file, OUT/C143NRE1K/E1KB/<name>/<file>.lean
    make_text.py --lattice NAME OUT       all files of one lattice (one of its modules or its name)
    make_text.py --all OUT [PROCESSES]    all files of all lattices
    make_text.py --list                   the names of all files
NUMBERS names the compiled numbers.c (make.sh compiles it).  The files K and W of one lattice stand as texts in data/texts: their proof uses a lemma of its own."""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lattice  # noqa: E402
import texts  # noqa: E402

DATA = os.path.join(HERE, '..', 'data')


def lines():
    with open(os.path.join(DATA, 'lattices.tsv'), encoding='utf-8') as f:
        for l in f:
            if not l.startswith('#'):
                yield l.rstrip('\n').split('\t')


def names(f):
    """all files of a line of the table"""
    n = (int(f[6]) + int(f[7]) - 1) // int(f[7])
    return ['L'] + ['P%d' % k for k in range(n)] + (['S'] if f[1] == '2' else []) + ['A2', 'K', 'W', 'PD'] + (['SA'] if f[12] != '-' else [])


def record(f):
    """the lattice of a line of the table"""
    box = tuple(int(x) for x in f[11].split(' '))
    m2, m3 = (box[0] / 2 ** 60, box[2] / 2 ** 60) if f[9] == '-' else (float(x) for x in f[9].split(' '))
    y = [complex(float(a), float(b)) for a, b in (z.split(':') for z in f[10].split(' '))]
    r = lattice.lattice(int(f[1]), int(f[2]), float(f[4]), float(f[5]), int(f[3]), m2, m3, y, box)
    if len(r['packed']) != int(f[6]):
        raise ArithmeticError('%d cells and not %s' % (len(r['packed']), f[6]))
    return r


def stored(f, k):
    """a file that stands as a text, else None"""
    p = os.path.join(DATA, 'texts', '%s%s.%s.lean' % (texts.PACKAGE, f[0], k))
    if os.path.exists(p):
        with open(p, encoding='utf-8') as g:
            return g.read()


def files(f, only=None, place=None, r=None):
    """name of the file -> text"""
    want = only or names(f)
    done = {k: stored(f, k) for k in want}
    todo = [k for k in want if done[k] is None]
    if todo:
        point = None if f[12] == '-' else tuple(int(x) for x in f[12].split(' '))
        boxes = [(t.split(' ')[0], [int(x) for x in t.split(' ')[1:]]) for t in f[13].split('|')] if f[13] != '-' else []
        done.update(texts.files(r or record(f), f[0], int(f[7]), f[8] == '1', point, boxes, place, todo, f[14] if len(f) > 14 else None))
    return done


def write(f, out, only=None):
    d = os.path.join(out, *texts.PACKAGE.strip('.').split('.'), f[0])
    os.makedirs(d, exist_ok=True)
    for k, t in files(f, only).items():
        w = os.path.join(d, k + '.lean')
        with open('%s.%d' % (w, os.getpid()), 'w', encoding='utf-8', newline='\n') as o:
            o.write(t)
        os.replace('%s.%d' % (w, os.getpid()), w)
    return f[0]


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for f in lines():
            for k in names(f):
                print(texts.PACKAGE + f[0] + '.' + k)
        return
    if len(a) in (2, 3) and a[0] == '--all':
        with ProcessPoolExecutor(int(a[2]) if len(a) == 3 else os.cpu_count()) as p:
            for n in p.map(write, sorted(lines(), key=lambda f: -int(f[6])), [a[1]] * 10000):
                print(n, flush=True)
        return
    if len(a) == 3 and a[0] == '--lattice':
        name, one = (a[1].split('.') + ['', ''])[2 if a[1].startswith(texts.PACKAGE) else 0], None
    elif len(a) == 2 and a[0].startswith(texts.PACKAGE) and a[0].count('.') == 3:
        name, one = a[0].split('.')[2:]
    else:
        raise SystemExit(__doc__)
    f = next((f for f in lines() if f[0] == name), None)
    if f is None or one and one not in names(f):
        raise SystemExit('no such file: ' + a[-2])
    write(f, a[-1], one and [one])


if __name__ == '__main__':
    main()
