"""leaf.py: writes the Lean texts of the family from the tables in data/ .
python3 leaf.py MODULE OUT                      one text, at OUT/<its path>.lean
python3 leaf.py -l NAMES OUT PROCESSES          the texts of a list of names, one a line (NAMES = all: every text of the family); prints name and SHA-256 of each; OUT = - : no text is written
Needs Python 3.9 or later and a C++17 compiler for x86-64 (CXX, default g++); no other package, any processor. The compiled program is kept in the folder for temporary files."""
import collections, hashlib, lzma, multiprocessing, os, re, subprocess, sys, tempfile
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
NAME = re.compile(r'K1RE1\.([A-Z0-9]+)\.(E[23])([A-Z]+1[23][A-Z]*)(K[235])L(\d+)$')


def table(name):
    with lzma.open(os.path.join(DATA, name + '.xz'), 'rt', encoding='utf-8') as f:
        return f.read()


def compiled():
    """the program ring, compiled once"""
    src = os.path.join(HERE, 'ring.cpp'); tmp = tempfile.gettempdir()
    p = os.path.join(tmp, 'ring_%s_%d' % (hashlib.sha256(open(src, 'rb').read()).hexdigest()[:16], os.getuid()))
    if not os.access(p, os.X_OK):
        try:
            wide = ['-mavx2'] if ' avx2 ' in open('/proc/cpuinfo').read().replace('\n', ' ') else []       # faster, the numbers stay the same
        except OSError:
            wide = []
        t = '%s.%d' % (p, os.getpid())
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17', '-ffp-contract=off', '-w'] + wide + ['-o', t, src], check=True)
        os.rename(t, p)
    return p


class Ring:
    """the program that computes the numbers of a record, with the systems of equations"""
    def __init__(self, program):
        f = tempfile.NamedTemporaryFile('w', prefix='systems_'); f.write(table('systems')); f.flush()
        self.f = f; self.p = subprocess.Popen([program, f.name, 'text'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, line):
        self.p.stdin.write(line.encode() + b'\n'); self.p.stdin.flush()
        r = [self.p.stdout.readline().decode()[:-1] for _ in range(5)]
        if not r[4]:
            raise SystemExit('the program ring ended without an answer')
        return r


nat = lambda x: '(nat_lit %d)' % x if x < 1 << 64 else '(nathex%% "%x")' % x
pint = lambda x: '(Int.ofNat %s)' % nat(x) if x >= 0 else '(Int.negSucc %s)' % nat(-x - 1)
nats = lambda v: '[' + ', '.join('%d' % x if x < 1 << 64 else nat(x) for x in v) + ']'


class Family:
    def __init__(self):
        self.forms = collections.defaultdict(dict)                  # head, note, theorems, atoms, end: number -> text
        for part in table('forms').split('\n@@ ')[1:]:
            k, t = part.split('\n', 1); a, b = k.split(); self.forms[a][int(b)] = t
        self.kinds = {}
        for l in table('kinds').splitlines():
            k, j, s, p, g = l.split('\t'); self.kinds[k, int(j)] = (s, p, g)
        self.have = {}
        self.ring = None

    def leaves(self, key):
        """the lines of one file of data/ by the number of the leaf"""
        if key not in self.have:
            if len(self.have) > 3:
                self.have.clear()
            d = {}
            for l in table(key).splitlines():
                if l[0] == '>':
                    n, h, a = l[1:].split(); d[n] = (int(h), int(a), []); r = d[n][2]
                else:
                    r.append(l)
            self.have[key] = d
        return self.have[key]

    def atoms(self, form, v):
        v = iter(v)

        def one(q):
            x = int(next(v))
            if q.group(0) == '{q}':                                 # a fraction over 2^40 in lowest terms
                g = min(40, (x & -x).bit_length() - 1) if x else 40; return '%d %d' % (x >> g, 1 << (40 - g))
            return '%d' % x
        return re.sub(r'\{[dq]\}', one, self.forms['atoms'][form])

    def text(self, name):
        q = NAME.match(name)
        if not q:
            raise SystemExit('no name of this family: ' + name)
        g, e, i, k, n = q.groups(); F = e + i + k; key = g + '.' + F
        try:
            head, a, recs = self.leaves(key)[n]
        except (FileNotFoundError, KeyError):
            raise SystemExit('no such module: ' + name)
        if self.ring is None:
            self.ring = Ring(compiled())
        put = {'g': g, 'F': F, 'f': F + 'L' + n, 'n': str(len(recs)), 'a': str(a), 'b': str(a + len(recs) - 1)}
        out = [re.sub(r'\{([gFfnab])\}', lambda q: put[q.group(1)], self.forms['head'][head])]
        for r, l in enumerate(recs):
            no, cl, kind, thm, box, start, mem, rad, disc, form, atoms, drops, steps, changes = l.split('\t')
            system, pattern, groups = self.kinds[key, int(kind)]; r = str(r)
            c = [int(v) << 30 for v in box.split()] if box[0] != '=' else [int(v) for v in box[1:].split()]; rad, disc, drops, steps, changes = (v.split() for v in (rad, disc, drops, steps, changes))
            lists = re.findall(r'\[([\d, ]+)\]', groups); mem = mem.split()
            two = [x for p in zip(steps, changes) for x in p]
            PC, PG, cen, Y, keys = self.ring.ask(' '.join([system] + ['%d' % v for v in c] + [start, str(len(mem) // 2)] + mem + [str(len(lists))] + ['%d %s' % (v.count(',') + 1, v.replace(',', '')) for v in lists] + rad + disc + [str(len(drops) // 2)] + drops + [str(len(steps))] + two))
            out += ['-- %s %s %s line %s class %s pattern %s groups %s' % (e, i, k, no, cl, pattern, groups),
                    'noncomputable def CS%s : List Int := [%s]' % (r, ', '.join(map(pint, c[:3]))),
                    'noncomputable def HS%s : List Nat := [%s]' % (r, ', '.join(map(nat, c[3:]))),
                    'noncomputable def PC%s : List (Nat × Nat) := %s' % (r, PC),
                    'noncomputable def PG%s : List (Nat × Nat) := %s' % (r, PG),
                    'noncomputable def XR%s : List Nat := %s' % (r, nats(map(int, disc))),
                    'noncomputable def R%s : TubeC := ⟨%s, %s, %s, %s, [], %s, %s⟩' % (r, kind, cen, nats(map(int, rad)), Y, self.atoms(int(form), atoms.split()), keys),
                    self.forms['theorems'][int(thm)].replace('#', r), '']
        return '\n'.join(out + ['end %s\n' % name])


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
            p = os.path.join(out, n.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
            q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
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
    if a[1] == 'all':
        names = ['K1RE1.%sL%s' % (f[:-3], n) for f in sorted(os.listdir(DATA)) if re.match(r'[A-Z0-9]+\.E[23]', f) for n in re.findall(r'^>(\d+) ', table(f[:-3]), re.M)]
    else:
        names = open(a[1]).read().split()
    names.sort(); compiled(); jobs = []
    for n in names:                                                 # neighbours in one file of data/ go together, sixteen at a time
        k = n.split('L')[0] if 'L' in n else n
        if jobs and jobs[-1][0] == k and len(jobs[-1][1]) < 16:
            jobs[-1][1].append(n)
        else:
            jobs.append((k, [n]))
    with multiprocessing.Pool(int(a[3])) as P:
        for r in P.imap_unordered(one, [(j[1], a[2]) for j in jobs]):
            print('\n'.join(r), flush=True)


if __name__ == '__main__':
    main()
