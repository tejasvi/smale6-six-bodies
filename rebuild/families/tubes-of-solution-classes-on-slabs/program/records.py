"""records.py: writes the two Lean texts of a record from the tables in data/ .
python3 records.py MODULE OUT                      the texts L.. and B.. of the record, at OUT/PTMPdlS1/Box/
python3 records.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text of the family); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3.9 or later and a C++17 compiler for a 64-bit processor (CXX, default g++); no other package. The compiled program is kept in the folder for temporary files."""
import array, bisect, hashlib, lzma, math, multiprocessing, os, re, subprocess, sys, tempfile
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
NAME = re.compile(r'PTMPdlS1\.Box\.([LB])(N3B_\w+)$')
KEPT = [(a, b, c) for a in range(7) for b in range(7 - a) for c in range(7 - a - b)]                                                 # the order of the coefficients in a packed number
PLACE = [[(a, b, d - a - b) for d in range(7) for a in range(d, -1, -1) for b in range(d - a, -1, -1)].index(e) for e in KEPT]      # its place in the order by degree


def compiled():
    """the program tubes, compiled once"""
    src = os.path.join(HERE, 'tubes.cpp'); p = os.path.join(tempfile.gettempdir(), 'tubes_%s_%d' % (hashlib.sha256(open(src, 'rb').read()).hexdigest()[:16], os.getuid()))
    if not os.access(p, os.X_OK):
        try:
            wide = ['-mavx2'] if ' avx2 ' in open('/proc/cpuinfo').read().replace('\n', ' ') else []                                     # faster, the numbers stay the same
        except OSError:
            wide = []
        t = '%s.%d' % (p, os.getpid())
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17', '-ffp-contract=off', '-w'] + wide + ['-o', t, src], check=True)
        os.rename(t, p)
    return p


nat = lambda x: '(nat_lit %d)' % x if x < 1 << 64 else '(nathex%% "%x")' % x
pint = lambda x: '(Int.ofNat %s)' % nat(x) if x >= 0 else '(Int.negSucc %s)' % nat(-x - 1)
num = lambda x: '%d' % x if x < 1 << 64 else nat(x)
row = lambda v, f=str: ', '.join(f(x) for x in v)
li = lambda v: '[%s]' % row(v)
fill = lambda t, d: re.sub('«(\\w+)»', lambda q: d[q.group(1)], t)


def packed(co):
    """the coefficients by degree in one whole number: width, count, then the numbers with an offset"""
    v = [co[p] if p < len(co) else 0 for p in PLACE]; c = max([t + 1 for t, x in enumerate(v) if x] + [0]); m = max(map(abs, v)); w = m.bit_length() + 1 if m else 1
    n = c.bit_length(); x = 0; off = 1 << (w - 1)
    for t in range(c - 1, -1, -1):
        x = x << w | (v[t] + off)
    return w | (n | (c | x << n) << 7) << 7


def pair(p):
    return '(%s, %s)' % (nat(packed(p[0])), nat(packed(p[1])))


class Tables:
    def __init__(self):
        t = '\n' + open(os.path.join(DATA, 'forms.txt'), encoding='utf-8').read()
        self.F = {p.split('\n', 1)[0]: p.split('\n', 1)[1].rstrip('\n') + '\n' for p in t.split('\n@@ ')[1:]}
        self.index = [l.split('\t') for l in open(os.path.join(DATA, 'index.tsv')).read().splitlines()]                                # first record, file, number of records
        self.first = [l[0] for l in self.index]; self.have = (None, {}); self.p = None

    def record(self, sid):
        f = self.index[max(0, bisect.bisect_right(self.first, sid) - 1)][1]
        if self.have[0] != f:
            with lzma.open(os.path.join(DATA, f), 'rt', encoding='utf-8') as z:
                self.have = (f, {l.split('\t', 1)[0]: l.rstrip('\n') for l in z})
        if sid not in self.have[1]:
            raise SystemExit('no such record: ' + sid)
        return self.have[1][sid].split('\t')

    def texts(self, sid):
        """the numbers of the record by the program tubes, the stored differences added, and the two texts"""
        _, box, kinds, which, rad, atoms, starts, deg, numbers, routes, level, discs, changes = self.record(sid)
        part = lambda s: [v.split() for v in s.split(';')]
        box = [int(v) << 30 for v in box.split()]; c, h = box[:3], box[3:]; kinds = [(v[:5], v[5:]) for v in part(kinds)]; which = [int(v) for v in which.split()]; rad = part(rad); starts = part(starts); K = len(which) - 1; deg = deg.split() or ['2'] * (K + 1)
        q = ['US', 'CS'] + ['%d' % v for v in box] + starts[0] + [deg[0], str(K)]
        for k in range(1, K + 1):
            q += kinds[which[k] - 1][0] + kinds[which[k] - 1][1] + starts[k] + [deg[k]]
        if self.p is None:
            self.p = subprocess.Popen([compiled(), os.path.join(DATA, 'systems.txt'), 'text'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.p.stdin.write((' '.join(q) + '\n').encode()); self.p.stdin.flush(); ch = changes.split(); x = array.array('d'); b = self.p.stdout.read(8 * len(ch))
        if len(b) != 8 * len(ch):
            raise SystemExit('the program tubes ended without an answer')
        x.frombytes(b); v = [int(a) + (int(d[1:]) if d[0] == 'x' else int(d) * max(1, int(math.ulp(a)))) for a, d in zip(x, ch)]
        F, L, B, T, at = self.F, 'PTMPdlS1.Box.L' + sid, 'PTMPdlS1.Box.B' + sid, [], 0
        m = re.match(r'(N3B_s\d+o128_r\d+_\d+)_(s\d+o128_r\d+_b\d+)(\w*)$', sid); ident, parent = '%s:%s%s' % m.groups(), 'N3BRecs.%s.%s' % m.group(1, 2)
        for i in range(K + 1):
            m = 2 if i == 0 else 5; n = {'2': 10, '6': 84}[deg[i]]; P = []
            for terms in [84] * m + [n] * (m * m):
                P.append((v[at:at + terms], v[at + terms:at + 2 * terms])); at += 2 * terms
            T.append('noncomputable def R%d : TubeC := ⟨%d, [%s], [%s], [%s], [], %s, []⟩' % (i, which[i], row(P[:m], pair), row([int(r) for r in rad[i]], num), row(['[%s]' % row(P[m + m * k:2 * m + m * k], pair) for k in range(m)]), F['atoms ' + atoms.split()[i]].rstrip('\n')))
        chain = 'c%d' % K
        for a in range(K - 1, -1, -1):
            chain = 'chunkBD_cat c%d (%s)' % (a, chain)
        numbers, routes, level, discs = numbers.split(), routes.split(), level.split(), [[int(x) for x in d] for d in part(discs)]; every = lambda f: row([f % k for k in range(1, K + 1)])
        d = {'L': L, 'B': B, 'id': ident, 'parent': parent, 'K': str(K), 'K1': str(K + 1), 'cs': row(c, pint), 'hs': row(h, nat), 'kinds': row(['(pdlKindSc %s %s)' % (li(a), li(b)) for a, b in kinds]), 'tubes': '\n'.join(T), 'names': row(['R%d' % i for i in range(K + 1)]),
             'parents': row(['(some 0)'] * K), 'checks': '\n'.join(fill(F['check'].rstrip('\n'), {'a': str(a)}) for a in range(K + 1)), 'chain': chain}
        left = fill(F['L'], d); C = []
        for k in range(K):
            er, ec = kinds[which[k + 1] - 1]; C.append(fill(F['class'].rstrip('\n'), {'L': L, 'c': numbers[k], 'i': str(k + 1), 'k': str(k), 'route': routes[k], 'er': li(er), 'ec': li(ec), 'l': level[k]}))
        d.update(numbers=row(numbers), routes=row(routes, repr), box=row(['%s, ((%s : Nat) : Int)' % (pint(a), nat(b)) for a, b in zip(c, h)]), ecs=row([li(kinds[w - 1][1]) for w in which[1:]]), discs=row(['(%s, %s, %s)' % (pint(a), pint(b), nat(r)) for a, b, r in discs]),
                 classes='\n'.join(C), clsl=every('cls%d'), hcenl=every('hcen%d j'), hDl=every('hD%d'))
        return {L: left, B: fill(F['B'], d)}


TABLES = None


def one(a):
    global TABLES
    sid, want, out = a
    if TABLES is None:
        TABLES = Tables()
    r = []
    for n, t in TABLES.texts(sid).items():
        t = t.encode('utf-8')
        if want is None or n in want:
            r.append('%s\t%s' % (n, hashlib.sha256(t).hexdigest()))
        if out != '-':
            p = os.path.join(out, n.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
            with open(q, 'wb') as f:
                f.write(t)
            os.replace(q, p)                                        # whole or not there, also when several calls write side by side
    return r


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0] != '-l':
        m = NAME.match(a[0])
        if not m:
            raise SystemExit('no name of this family: ' + a[0])
        one((m.group(2), None, a[1])); return
    if len(a) != 4 or a[0] != '-l':
        raise SystemExit(__doc__)
    if a[1] == 'all':
        want = {l.split('\t', 1)[0]: None for f in [l.split('\t')[1] for l in open(os.path.join(DATA, 'index.tsv'))] for l in lzma.open(os.path.join(DATA, f), 'rt', encoding='utf-8')}
    else:
        want = {}
        for n in open(a[1]).read().split():
            m = NAME.match(n)
            if not m:
                raise SystemExit('no name of this family: ' + n)
            want.setdefault(m.group(2), set()).add(n)
    compiled()
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, [(s, want[s], a[2]) for s in sorted(want)], chunksize=16):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
