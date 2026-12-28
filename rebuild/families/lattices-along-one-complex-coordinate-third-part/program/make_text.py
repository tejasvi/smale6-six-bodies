"""make_text.py: the Lean files of the lattices from data/lattices.tsv.

    make_text.py MODULE OUT               one file, OUT/<path of the module>.lean
    make_text.py --lattice NAME OUT       all files of one lattice (K45ESC.Box.KP068; the name of any of its files will do)
    make_text.py --all OUT [PROCESSES]    all files of all lattices
    make_text.py --list                   the names of all files
NUMBERS names the compiled numbers.c (make.sh compiles it)."""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lattice  # noqa: E402
import texts  # noqa: E402

TABLE = os.path.join(HERE, '..', 'data', 'lattices.tsv')


def lines():
    """the table: a line as words by the names of the columns"""
    with open(TABLE, encoding='utf-8') as f:
        head = f.readline().rstrip('\n').lstrip('# ').split('\t')
        for l in f:
            yield dict(zip(head, l.rstrip('\n').split('\t')))


def record(f):
    """the lattice of a line of the table"""
    if f['part of'] != '-':
        whole, cells = f['part of'].split(' ')
        keep = texts.numbers(cells)
        return lattice.part(record(next(g for g in lines() if g['lattice'] == whole)), keep, tuple(int(x) for x in f['box'].split(' ')))
    y = [complex(float(a), float(b)) for a, b in (z.split(':') for z in f['start value'].split(' '))]
    m2, m3 = (float(x) for x in f['its masses'].split(' '))
    more = [tuple(int(x) for x in c.split(',')) for c in f['more cells'].split(' ')] if f['more cells'] != '-' else []
    r = lattice.lattice(int(f['chart']), int(f['form']), float(f['cap']), float(f['tolerance']), int(f['1/h']), m2, m3, y, tuple(int(x) for x in f['box'].split(' ')), f['as it is'] == '0', more, float(f['floor']))
    if len(r['packed']) != int(f['cells']):
        raise ArithmeticError('%d cells and not %s' % (len(r['packed']), f['cells']))
    return r


def write(f, out, only=None):
    for m, make in texts.writers(f, record(f)).items():
        if only is None or m == only:
            w = os.path.join(out, *m.split('.')) + '.lean'
            os.makedirs(os.path.dirname(w), exist_ok=True)
            with open('%s.%d' % (w, os.getpid()), 'w', encoding='utf-8', newline='\n') as o:
                o.write(make())
            os.replace('%s.%d' % (w, os.getpid()), w)
    return f['lattice']


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for f in lines():
            print('\n'.join(texts.writers(f)))
        return
    if len(a) in (2, 3) and a[0] == '--all':
        with ProcessPoolExecutor(int(a[2]) if len(a) == 3 else os.cpu_count()) as p:
            for n in p.map(write, sorted(lines(), key=lambda f: -int(f['cells'])), [a[1]] * 10000):
                print(n, flush=True)
        return
    if len(a) == 3 and a[0] == '--lattice':
        name, one = a[1], None
    elif len(a) == 2 and not a[0].startswith('-'):
        name = one = a[0]
    else:
        raise SystemExit(__doc__)
    f = next((f for f in lines() if f['lattice'] == name or name in texts.writers(f)), None)
    if f is None:
        raise SystemExit('no such file: ' + name)
    write(f, a[-1], one)


if __name__ == '__main__':
    main()
