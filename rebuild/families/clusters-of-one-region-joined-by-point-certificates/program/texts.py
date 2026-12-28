"""texts.py: writes the Lean texts of the family from the tables in data/ .
python3 texts.py MODULE OUT                      one text, at OUT/<its path>.lean
python3 texts.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text of the family); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3.9 or later, no other package, any machine."""
import hashlib, lzma, multiprocessing, os, re, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certificates
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
MASS = re.compile(r'^noncomputable def (\w+) : Fin 3 → ℚ := !\[\((-?\d+) / (\d+) : ℚ\), \((-?\d+) / (\d+) : ℚ\), \((-?\d+) / (\d+) : ℚ\)\]$', re.M)
CERT = re.compile(r'^(?:noncomputable )?def (\w+) : PTJ\.PZ := «([ce] [^»]*)»$', re.M)
row = lambda v: '[' + ', '.join(map(str, v)) + ']'


def table(name):
    with lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8') as f:
        return f.read()


class Tables:
    def __init__(self):
        self.file = dict(l.split('\t') for l in table('index.xz').splitlines()); self.have = (None, None)
        self.charts = {}
        for l in open(os.path.join(DATA, 'charts.tsv')):
            n, v = l.rstrip('\n').split('\t'); v = [int(x) for x in v.split()]; self.charts[n] = [v[i:i + 3] for i in range(0, len(v), 3)]

    def text(self, name):
        if name not in self.file:
            raise SystemExit('no such module: ' + name)
        f = self.file[name]
        if self.have[0] != f:
            self.have = (f, dict(p.split('\n', 1) for p in ('\n' + table(f)[:-1]).split('\n@@ ')[1:]))
        t = self.have[1][name]
        masses = {m.group(1): [Fraction(int(a), int(b)) for a, b in zip(m.groups()[1::2], m.groups()[2::2])] for m in MASS.finditer(t)}; known = {}

        named = dict(CERT.findall(t)); show = lambda g: '⟨%s, %s, %s, %s, %s, [%s], [%s]⟩' % (*[row(y) for y in g[:5]], ', '.join(map(row, g[5])), ', '.join(map(row, g[6])))

        def certificate(mark):                                      # c, e: mass, radius, then twenty rough numbers; e: the inverse with many digits
            if mark not in known:
                kind, x, r, *start = mark.split(); known[mark] = certificates.certificate(masses[x], start, int(r), kind == 'e')
            return known[mark]

        def put(m):
            kind, x, *v = m.group(1).split(' ', 2)
            if kind in 'ce':
                return show(certificate(m.group(1)))
            if kind == 'n':                                         # the mirror image of another certificate of this text
                return show(certificates.mirror(certificate(named[x])))
            if (x, v[0]) not in known:                              # p, s, q: the point and the scales of a chart, products of powers of the masses
                known[x, v[0]] = ['⟨%d, 0, 2⟩' % certificates.power(masses[x], e) for e in self.charts[v[0]]]
            w = known[x, v[0]]; return '[' + ', '.join(w[:3] if kind == 'p' else w[3:] if kind == 's' else w) + ']'
        return re.sub('«([^»]*)»', put, t)


TABLES = None


def one(a):
    global TABLES
    names, out = a
    if TABLES is None:
        TABLES = Tables()
    r = []
    for n in names:
        t = TABLES.text(n).encode('utf-8'); r.append('%s\t%s' % (n, hashlib.sha256(t).hexdigest()))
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
    where = dict(l.split('\t') for l in table('index.xz').splitlines()); names = list(where) if a[1] == 'all' else open(a[1]).read().split(); jobs = []
    for n in names:
        if n not in where:
            raise SystemExit('no such module: ' + n)
    for n in sorted(names, key=lambda n: where[n]):                 # neighbours in one file of data/ go together
        if jobs and where[jobs[-1][0]] == where[n] and len(jobs[-1]) < 64:
            jobs[-1].append(n)
        else:
            jobs.append([n])
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, [(j, a[2]) for j in jobs]):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
