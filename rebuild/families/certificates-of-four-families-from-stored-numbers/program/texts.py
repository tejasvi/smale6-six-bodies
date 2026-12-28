"""texts.py: writes the Lean texts of the four families from the tables in data/ .
python3 texts.py MODULE OUT                      one text, at OUT/<its path>.lean
python3 texts.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3.8 or later, no other package, any machine."""
import collections, hashlib, lzma, multiprocessing, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import streams
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')


def table(name):
    with lzma.open(os.path.join(DATA, name)) as f:
        return f.read()


def index():
    """name -> block"""
    return {a: int(b) for a, b in (l.split('\t') for l in table('index.xz').decode().splitlines())}


class Family:
    def __init__(self):
        self.where = index(); self.have = (None, None)

    def block(self, b):
        """a block of data/: name -> its three streams"""
        if self.have[0] != b:
            w, c, s = [table('%03d_%s.xz' % (b, k)) for k in ('words', 'codes', 'signs')]; w = w.decode('utf-8'); c = c.decode(); r = {}; p = q = 0
            for x in ('\n' + w[:-1]).split('\n@@ ')[1:]:
                h, x = x.split('\n', 1); n, i, j = h.split(' '); i, j = int(i), int(j); r[n] = (x, c[p:p + i], s[q:q + j]); p += i; q += j
            self.have = (b, r)
        return self.have[1]

    def text(self, n):
        if n not in self.where:
            raise SystemExit('no such module: ' + n)
        return streams.spread(*self.block(self.where[n])[n])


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
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, [(x, a[2]) for x in sorted(jobs.values(), key=len, reverse=True)]):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
