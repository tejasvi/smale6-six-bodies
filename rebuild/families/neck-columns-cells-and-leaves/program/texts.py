"""texts.py: writes the Lean texts of the family from the tables in data/ .
python3 texts.py MODULE OUT                      one text, at OUT/<its path>.lean
python3 texts.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text of the family); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3.8 or later, no other package, any machine."""
import collections, hashlib, lzma, multiprocessing, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lists, streams
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data'); IMPORT = re.compile(r'^import (CellUnion1\.OL\.\S+)$', re.M)


def table(name):
    with lzma.open(os.path.join(DATA, name)) as f:
        return f.read()


def index():
    """name -> block, cell to which it belongs (a long cell is cut into several texts)"""
    r = {}
    for l in table('index.xz').decode().splitlines():
        a = l.split('\t'); r[a[0]] = (int(a[1]), a[2] if len(a) > 2 else a[0])
    return r


class Few(collections.OrderedDict):
    """the last few values of a function"""
    def __init__(self, f, n):
        super().__init__(); self.f, self.n = f, n

    def __call__(self, k):
        if k in self:
            self.move_to_end(k)
        else:
            self[k] = self.f(k)
            if len(self) > self.n:
                self.popitem(last=False)
        return self[k]


class Family:
    def __init__(self):
        self.where = index(); self.unit = collections.defaultdict(list)
        for n, (_, u) in self.where.items():
            self.unit[u].append(n)
        self.block, self.plain, self.records, self.cell = Few(self.read, 2), Few(self.unpack, 12), Few(lambda n: lists.leaves(self.plain(n)), 24), Few(self.make, 1)

    def read(self, b):
        """a block of data/: name -> its three streams"""
        w, c, s = [table('%03d_%s.xz' % (b, k)) for k in ('words', 'codes', 'signs')]; w = w.decode('utf-8'); c = c.decode(); r = {}; p = q = 0
        for x in ('\n' + w[:-1]).split('\n@@ ')[1:]:
            h, x = x.split('\n', 1); n, i, j = h.split(' '); i, j = int(i), int(j); r[n] = (x, c[p:p + i], s[q:q + j]); p += i; q += j
        return r

    def unpack(self, n):
        return streams.spread(*self.block(self.where[n][0])[n])

    def make(self, u):
        """the numbers of a cell: its texts, and the records of every leaf file that it imports"""
        t = '\n'.join(self.plain(n) for n in self.unit[u]); r, seen, new = {}, set(self.unit[u]), IMPORT.findall(t)
        while new:
            n = new.pop()
            if n in self.where and n not in seen:
                seen.add(n); r.update(self.records(n)); new += IMPORT.findall(self.plain(n))
        for n in self.unit[u]:
            r.update(self.records(n))
        return lists.Cell(t, r)

    def text(self, n):
        if n not in self.where:
            raise SystemExit('no such module: ' + n)
        t = self.plain(n)
        return lists.fill(t, self.cell(self.where[n][1])) if '«' in t else t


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
        jobs[where[n][0]].append(n)                                 # one block of data/ after the other
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, [(x, a[2]) for x in sorted(jobs.values(), key=len, reverse=True)]):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
