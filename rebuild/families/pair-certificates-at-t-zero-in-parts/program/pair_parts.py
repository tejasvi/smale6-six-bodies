"""pair_parts.py MODULE OUT              writes the Lean text of MODULE (TPKL.., TPKM.., TPKP.., TPKQ.., DHTP..) below OUT
pair_parts.py all OUT [PART PARTS]     every text of the table, or one of PARTS equal shares

A certificate of two solutions is proved in parts, each part on a tree of smaller boxes. Two kinds of lines make up nearly the whole volume of the texts, and only they are computed again; everything else stands in data/frames.
1. TREES. On many boxes of a part the two solutions are treated one by one: for each a tree of still smaller boxes is wanted, on whose leaves a rule on masses, sizes or a program box decides. A search program (C++, engine/) covers the box from the numbers of the
   box and of the enclosure of the solution, which stand in the text, always with the same settings (ROOT and PASS below); kt_libG.py prints its row. A line `@@ <box> <A|B> <parts>` marks the place (x+ stands for the definition x and its check xb; A2, B2: the tree of the second setting).
2. RECORDS. On other boxes a new certificate is made: 2052 numbers from Newton's method, the inverse of the matrix of derivatives and its derivatives. The check `theorem i<record>` names the parent and the box; engine/records.cpp computes the numbers, records.py prints them.
   A line `@R <record> <kinds>` marks the definitions, a single @ the weights in the check of uniqueness.
A text is written only when the first 16 digits of its SHA-256 are those of the table."""
import sys, os, re, subprocess, hashlib, tempfile, shutil, collections, json
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); ENG = HERE + '/engine'; sys.dont_write_bytecode = True; sys.path.insert(0, HERE); sys.setrecursionlimit(100000); os.environ['NDIR'] = '384'
import kt_libG as K, records as R
ROOT = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 top=.97 dep=60 aff=3 verb=2 siz=1 rdep=16 hv=1 hvp=20 crat=.4 spv=1 gv=2 lvp=1 mrk=1 mir=1 pbud=20000'.split(); PASS = {'': ['rsv=.03', 'mgn=1.1'], '2': ['rsv=.012', 'mgn=1.06']}
SETTING = dict(NDIR='384', AR='w', AB1='1', NCR='.05', NMG='.5', ZE='1000', KF1=ENG + '/m1k0.fcx', KF3=ENG + '/m3k0.fcx', OMP_NUM_THREADS='1', OMP_STACKSIZE='256M')
part_of = lambda m: re.sub(r'((?:p|TP)\d+(?:_\d+)*)[a-z]\d*$', r'\1', m)          # TPKM.A0086p0h01 -> TPKM.A0086p0, DHTP.TP23_01g59 -> DHTP.TP23_01


def program(name, out):
    exe = os.path.join(os.environ.get('PAIR_ENGINE') or os.path.join(out, '.engine'), name)
    if not os.path.exists(exe):
        r = subprocess.run(['bash', ENG + '/build.sh', name, exe], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if r.returncode: sys.exit('the program %s was not built:\n%s' % (name, r.stdout[-2000:]))
    return exe


class Part:
    """the files of one part of a certificate: X their frames in one text, trees and records computed so far"""
    def __init__(s, name, F, out): s.name = name; s.out = out; s.X = '\n'.join(x for m, (q, x) in F.items() if part_of(m) == name); s.cls = '1' if 'HDP1.Ch.m1k0.ch' in s.X else '2'; s.T = {}; s.R = {}; s.N = None

    def box(s, k, r):
        """the numbers of box k: position, half widths, polynomials of solution r (A or B)"""
        li = lambda n: re.search(r'(?m)^noncomputable def %s%s : List ℤ := \[(.*)\]$' % (n, k), s.X)[1].replace(',', '').split(); c = re.search(r'(?ms)^noncomputable def c%s%s : List KL2\.CP := (.*?⟩\])\n' % (r, k), s.X)[1]; z = li('pc') + li('h') + ['-1'] * 3 + ['1'] * 3
        for a, b, q, u in R.CP.findall(c): z += [str(v) for v in R.num(a) + R.num(b)] + [q, u]
        return z

    def tree(s, k, r, way):
        """{name: line} of the tree of solution r over box k"""
        if (k, r) in s.T: return s.T[k, r]          # one box has one tree in all files of its part
        wd = tempfile.mkdtemp(prefix='pair.')
        try:
            with open(wd + '/in', 'w') as f: f.write(' '.join(['x#%s%s' % (k, r), k[0], s.cls, '6', '0', '0'] + s.box(k, r)) + '\n')
            q = subprocess.run(['bash', '-c', 'ulimit -s unlimited 2>/dev/null || ulimit -s 1000000; exec "$0" "$@"', program('search', s.out), ENG + '/k_charts.txt', os.devnull, wd + '/out', 'cert=' + wd + '/in'] + ROOT + PASS[way], env=dict(os.environ, NOUT=wd + '/nc', **SETTING), cwd=wd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, errors='replace')
            if q.returncode or not os.path.exists(wd + '/out'): sys.exit('the search program did not run (code %d): %s' % (q.returncode, q.stderr[-1000:].strip()))
            with open(wd + '/out', encoding='latin-1') as f: w = f.read().rstrip('\n').split('\t')
        finally: shutil.rmtree(wd, ignore_errors=True)
        if len(w) < 6 or w[4] != 'closed': raise RuntimeError('box %s, solution %s: the search left something open' % (k, r))
        X = 'HDP1.Ch.m%sk0.ch' % ('1' if s.cls == '1' else '3'); sg = 'true' if k[0] == 'S' else 'false'; n = k + r; sw, t = K.tree(w[-1].split(), collections.Counter()); o = []
        K.split(sw, t, 'q' + n, '(rwK %s pc%s h%s)' % (X, k, k), 'c%s%s' % (r, k), 'U0AK.G1.tstM arZ pt5 ptM (%s).mx1 %s pc%s h%s' % (X, sg, k, k), 'zvK (%s).mx1 %s pc%s h%s' % (X, sg, k, k), o)
        d = s.T[k, r] = {re.match(r'(?:noncomputable def|theorem) (\S+)', l)[1]: l for l in o}; return d

    def top(s):
        """the certificate that the part starts from: class, position, half widths, cubic polynomials"""
        t = next(v[1] for v in s.N.values() if not v[1].startswith('pc'))[:-3]; c = {l.split('\t')[0]: l.rstrip('\n').split('\t')[1:] for l in open(DATA + '/certificates.tsv')}
        if t in c: z = c[t][0].split() + c[t][1].split()
        else: z = [str(v) for n in ('pc', 'h') for v in R.num(re.search(r'(?m)^noncomputable def %s_%s : List ℤ := \[(.*)\]$' % (t, n), s.X)[1])]
        for a, b, q, u in R.CP.findall(re.search(r'(?ms)^noncomputable def p0 : List KL2\.CP := (.*?⟩\])\n', s.X)[1]): z += [str(v) for v in R.num(a) + R.num(b)] + [q, u]
        return ' '.join(['T', 'top', s.cls] + z)

    def records(s, want):
        """computes the records `want` and those that they come from"""
        if not want: return
        if s.N is None: s.N = {m[1]: ('N' if m[2].startswith('newB') else 'A', m[4], R.num(m[5]) + R.num(m[6]), int(m[3] or 0)) for m in R.LINE.finditer(s.X)}
        up = lambda k: s.N[k][1][2:] if s.N[k][1].startswith('pc') else 'top'; todo = [k for k in want if k not in s.R]; o = []; seen = {'top'}
        if not todo: return
        for k in todo:
            c = []
            while k not in seen: seen.add(k); c.append(k); k = up(k)
            o += reversed(c)
        f = tempfile.TemporaryFile('w+'); f.write('\n'.join([s.top()] + [' '.join([s.N[k][0], k, up(k)] + [str(v) for v in s.N[k][2]]) for k in o]) + '\n')
        f.flush(); f.seek(0); q = subprocess.Popen([program('records', s.out), ENG + '/m1k0.fcx', ENG + '/m3k0.fcx'], stdin=f, stdout=subprocess.PIPE, text=True); need = set(todo)
        for l in q.stdout:
            w = l.rstrip('\n').split('\t'); k = w[0]
            if w[1] == 'none': raise RuntimeError('record %s was not found' % k)
            if k not in need: continue
            if s.N[k][0] == 'A': s.R[k] = R.lines(k, 0, [int(v) for v in w[1].split()])
            else: a, b = json.loads(w[1])['D'], json.loads(w[2])['D']; s.R[k] = R.lines(k, s.N[k][3], R.fields(a), R.fields(b), [int(v) for v in b.get('s', [])])
        q.stdout.close(); f.close()
        if q.wait() or need - set(s.R): sys.exit('the record program did not run (code %d)' % q.returncode)


WEIGHT = re.compile(r'theorem w([SN]\d+_\d+) : .*nat_lit (@)\)')


def text(m, want, x, P):
    L = x.split('\n'); o = []; P.records(list(dict.fromkeys([l.split(' ')[1] for l in L if l.startswith('@R ')] + [w[1] for w in map(WEIGHT.match, L) if w])))
    for l in L:
        if l.startswith('@R '): _, k, *v = l.split(' '); o += [P.R[k][y] for y in v]
        elif l.startswith('@@ '):
            _, k, r, *v = l.split(' '); d = P.tree(k, r[0], r[1:])
            for y in v: o += [d['q%s%s%s' % (k, r[0], n)] for n in ([y[:-1], y[:-1] + 'b'] if y.endswith('+') else ['' if y == '.' else y])]
        else: w = WEIGHT.match(l); o.append(l[:w.start(2)] + P.R[w[1]]['w'] + l[w.end(2):] if w else l)
    t = '\n'.join(o)
    if hashlib.sha256(t.encode()).hexdigest()[:16] != want: raise RuntimeError('another checksum, not written')
    return t


def blocks(want=None):
    """{module: (16 digits, frame)} of each block of the table, or of the one that holds the module; blocks.tsv: part, block"""
    B = [l.rstrip('\n').split('\t') for l in open(DATA + '/blocks.tsv')]
    for b in dict.fromkeys(b for p, b in B if want is None or p == part_of(want)):
        t = subprocess.run(['zstd', '-dcq', '--long=27', DATA + '/frames/' + b], stdout=subprocess.PIPE, check=True).stdout.decode(); F = {}
        for r in t.split('\n@@@ ')[1:]: h, x = r.split('\n', 1); m, s = h.split(); F[m] = (s, x)
        yield F


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2]); part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); n = bad = 0; seen = {}
    for F in blocks(None if what == 'all' else what):
        if what != 'all' and what not in F: break
        P = None
        for m in (sorted(F, key=lambda m: (part_of(m), m)) if what == 'all' else [what]):
            p = part_of(m)
            if what == 'all' and seen.setdefault(p, len(seen)) % parts != part: continue
            if P is None or P.name != p: P = Part(p, F, out)
            try: t = text(m, F[m][0], F[m][1], P)
            except RuntimeError as e: print(m, e, file=sys.stderr, flush=True); bad += 1; continue
            f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); g = f + '.part%d' % os.getpid()
            with open(g, 'w', encoding='utf-8') as h: h.write(t)
            os.replace(g, f); n += 1
    if what != 'all' and not n and not bad: sys.exit('not in the table: ' + what)
    print('texts written', n, 'not right', bad); sys.exit(1 if bad or not n else 0)


if __name__ == '__main__': main()
