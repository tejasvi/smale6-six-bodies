"""make.py MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
make.py --list            the names of all files that this folder writes
Every file is made from the tables in data/ alone, with whole numbers; the same call gives the same bytes on every machine."""
import lzma, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); RUNS = 'FE1p FE1r FE1rx RE1p RE1r'.split()
def lines(run): return (l.rstrip('\n').split(' ') for l in lzma.open('%s/../data/%s.txt.xz' % (HERE, run), 'rt', encoding='ascii'))
def value(s): m, _, k = s.partition('p'); return int(m, 16) << int(k or 0)          # hexadecimal; p5 behind it: times 2^5


def make(m):
    """a table has lines  M module | T tile, box, target | U the same, a tile that was not finished: each of its leaves stands for itself | path and numbers of a leaf"""
    p = m.split('.'); run = p[1] if len(p) == 3 and p[0] == 'DblQS' and p[1] in RUNS else None; tiles = []; on = False
    if run is None: raise SystemExit('not a file of this folder: ' + m)
    import text, cert
    for a in lines(run):
        if a[0] == 'M':
            if on: break
            on = a[1] == m
        elif not on: continue
        elif a[0] in 'TU':
            v = [value(x) + cert.OFF for x in a[2:]]; tile = text.Tile(a[1], v[:6], v[6:]); single = a[0] == 'U'
            if not single: tiles.append(tile)
        else:
            l = text.Leaf(tile, a[0].strip('-'), [value(x) for x in a[1:]], run[3] == 'p')
            if single: t = text.Tile(l.id, l.box, tile.target); t.leaves.append(l); tiles.append(t)
            else: tile.leaves.append(l)
    if not on: raise SystemExit('not a file of this folder: ' + m)
    return text.module(m, tiles, run[3] == 'p')


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for r in RUNS: print('\n'.join(l[1] for l in lines(r) if l[0] == 'M'))
    elif len(a) == 2 and a[0][0] != '-':
        s = make(a[0]); f = '%s/%s.lean' % (a[1], a[0].replace('.', '/')); os.makedirs(os.path.dirname(f), exist_ok=True)
        with open(f + '.part', 'w', encoding='utf-8', newline='\n') as o: o.write(s)
        os.replace(f + '.part', f)
    else: raise SystemExit(__doc__)
