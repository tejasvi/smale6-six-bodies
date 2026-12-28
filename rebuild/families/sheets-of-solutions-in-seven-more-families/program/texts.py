"""texts.py: writes the Lean texts of the seven families from the tables in data/ .
python3 texts.py MODULE OUT                      one text, at OUT/<its path>.lean
python3 texts.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3 (3.13 or later is ten times faster), no other package, any machine."""
import collections, hashlib, lzma, multiprocessing, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import folds, tiles
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
PLACE = 'def D : List Nat := []'


def table(name):
    with lzma.open(os.path.join(DATA, name)) as f:
        return f.read()


def index():
    """name -> block"""
    return {a: int(b) for a, b in (l.split('\t') for l in table('index.xz').decode().splitlines())}


def spread(name, kind, a, b):
    """kind t: the text a as it stands. S, H: a list of tiles in the usual text (tiles.py computes them; S and H are the two kinds of last digits).
    s, h: the same list inside of another text, which is a. f: a list of folds, stored as it is, inside of the text a."""
    if kind == 't':
        return a
    if kind in 'SH':
        return tiles.decode(name + '\t' + b.decode(), kind == 'S')
    if kind == 'f':
        t = ',\n  '.join('0x%x' % x for x in folds.get(b))
    else:
        t = tiles.decode('X\t0\t' + b.decode(), kind == 's'); t = t[t.index(' := [') + 5:t.index(']\n')]
    x, y = a.split(PLACE)
    return x + PLACE[:-1] + t + ']' + y


class Family:
    def __init__(self):
        self.where = index(); self.have = (None, None)

    def block(self, n):
        """a block of data/: name -> kind and its two parts"""
        if self.have[0] != n:
            w, c, f = [table('%03d_%s.xz' % (n, k)) for k in ('texts', 'tiles', 'folds')]; r = {}; head, w = w.split(b'\n\n', 1); p = q = s = 0
            for x in head.decode().split('\n'):
                m, kind, i, j = x.split(' '); i, j = int(i), int(j); a = w[p:p + i].decode('utf-8'); p += i
                if kind == 'f': b = f[s:s + j]; s += j
                else: b = c[q:q + j]; q += j
                r[m] = (kind, a, b)
            self.have = (n, r)
        return self.have[1]

    def text(self, n):
        if n not in self.where:
            raise SystemExit('no such module: ' + n)
        return spread(n, *self.block(self.where[n])[n])


FAMILY = None


def one(a):
    global FAMILY
    names, out = a
    if FAMILY is None:
        FAMILY = Family()
    r = []
    for n in names:
        t = FAMILY.text(n).encode('utf-8'); r.append('%s\t%s' % (n, hashlib.sha256(t).hexdigest()))
        if out != '-':
            p = os.path.join(out, n.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
            with open(q, 'wb') as f:
                f.write(t)
            os.replace(q, p)                                        # whole or not there, also when several calls write side by side
    return r


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0] != '-l':
        one(([a[0]], a[1])); return
    if len(a) != 4 or a[0] != '-l':
        raise SystemExit(__doc__)
    where = index(); names = list(where) if a[1] == 'all' else open(a[1]).read().split(); jobs = collections.defaultdict(list)
    for n in names:
        if n not in where:
            raise SystemExit('no such module: ' + n)
        jobs[where[n]].append(n)                                 # one block of data/ after the other
    J = [(x[i:i + 16], a[2]) for b, x in sorted(jobs.items()) for i in range(0, len(x), 16)]
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, J):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
