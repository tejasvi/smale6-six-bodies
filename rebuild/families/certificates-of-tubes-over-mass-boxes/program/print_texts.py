#!/usr/bin/env python3
"""print_texts.py: the Lean texts of the certificate files, out of the tables in data/ and the numbers that program/numbers computes.
  print_texts.py MODULE OUT          one text, written to OUT/<path of the module>.lean
  print_texts.py --all OUT LANES     all texts
  print_texts.py --sums LANES        no texts, only the SHA-256 of each (module TAB sum), to standard output
  print_texts.py --list              the names of all modules
Some small files stand as they are in data/kept.zst.  Only the standard library is used; `zstd` is called to unpack the tables. Every text is held against the sum in the index; if a text has another sum
(another C library or compiler can give other last digits), a line says so and the exit code is 3."""
import sys, os, json, struct, subprocess, hashlib, multiprocessing
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'
sys.set_int_max_str_digits(20000)
IN = struct.Struct('<43i4x29d'); NOUT = 20 + 4 + 20 * 84 + 200 * 10; OUT = struct.Struct('<q%dd' % NOUT)
WIDTH = [12 if s <= 1 else 10 for s in range(7) for a in range(s + 1) for b in range(s - a + 1)]   # bytes of a coefficient in a packed polynomial: 96 binary digits up to degree 1, 80 above
def unpack(name): return subprocess.run(['zstd', '-dcq', '--long=27', D + name], stdout=subprocess.PIPE, check=True).stdout
FORMS = json.load(open(D + 'forms.json'))
class Book:
    """one table: a line of JSON (columns and their lengths), then the columns one behind the other: files and few as text, the others as hexadecimal digits"""
    def __init__(self, k):
        b = unpack('book%03d.zst' % k); i = b.index(b'\n'); h = json.loads(b[:i]); self.n, self.m = h['certificates'], h['corrected']; o = i + 1; self.c = {}
        for name, size in h['columns']: v = b[o:o + size]; self.c[name] = v if name in ('files', 'few') else bytes.fromhex(v.decode()); o += size
        self.files = [l.split('\t') for l in bytes(self.c['files']).decode().splitlines()]; self.cor = {}
        for j in range(self.m): self.cor[int.from_bytes(self.c['which'][4 * j:4 * j + 4], 'little')] = j
        self.few = {}
        for i, k, d in json.loads(bytes(self.c['few'])): self.few.setdefault(i, []).append((k, d))
    def number(self, col, planes, fields, i, f):   # field f of certificate i: the bytes of a number lie in as many planes, lowest first
        c, n = self.c[col], self.n; return bytes(c[(p * fields + f) * n + i] for p in range(planes))
    def certificate(self, i):
        g = lambda col, planes, f, q: self.number(col, planes, f, i, q); s8 = lambda v: v - 256 if v > 127 else v
        box = [int.from_bytes(g('box', 10, 6, q), 'little') for q in range(6)]
        return dict(lo=box[:3], hi=box[3:], E=[s8(self.c['E'][q * self.n + i]) for q in range(30)], kP=[self.c['kP'][q * self.n + i] for q in range(6)], way=self.c['way'][i], degY=self.c['degY'][i],
                    zero=int.from_bytes(g('zero', 2, 1, 0), 'little'), y=[struct.unpack('<d', g('y', 8, 20, q))[0] for q in range(20)],
                    rd=[int.from_bytes(g('rd', 8, 10, q), 'little') for q in range(10)], ell=[int.from_bytes(g('ell', 8, 10, q), 'little') for q in range(10)])
    def corrections(self, i):
        r = list(self.few.get(i, ())); j = self.cor.get(i)
        if j is not None:
            c, m = self.c['corrections'], self.m
            for k in range(1680):
                v = c[k * m + j] | c[(1680 + k) * m + j] << 8 | c[(3360 + k) * m + j] << 16
                if v: r.append((24 + k, -(v >> 1) - 1 if v & 1 else v >> 1))
        return r
class Numbers:
    def __init__(self):
        exe = H + '/numbers'; self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    def __call__(self, G, rho, c):
        x = lambda v: [float(z) / 18446744073709551616.0 for z in v]
        self.p.stdin.write(IN.pack(c['way'], c['degY'] or 1, c['zero'], 0, *G, *c['E'], *x(rho), *x(c['lo']), *x(c['hi']), *c['y'])); self.p.stdin.flush()
        r = OUT.unpack(self.p.stdout.read(OUT.size))
        if r[0] != 1: raise ValueError('the solution was not followed to all points of the grid')
        return [int(z) for z in r[1:]]
def packed(v, w): return int.from_bytes(b''.join((2 * abs(z) + (z < 0)).to_bytes(q, 'little') for z, q in zip(v, w)), 'little')
def text(book, line, numbers):
    """the text of one file: opening, and for every certificate its fields between the two halves of its form"""
    mod, op, G, rho, nodes, first, tree = line; G = [int(z) for z in G.split()]; rho = [int(z) for z in rho.split()]; nodes = [z.split(':') for z in nodes.split()]
    show = lambda v: '[' + ', '.join(map(str, v)) + ']'; opening, end = FORMS['openings'][int(op)]; r = [opening.replace('\x01', mod).replace('\x05', str(len(nodes))).replace('\x02', tree)]
    for i, (node, form) in enumerate(nodes, int(first)):
        a, b, keys = FORMS['forms'][int(form)]; c = book.certificate(i); N = numbers(G, rho, c)
        for k, d in book.corrections(i): N[k] += d
        ny = 10 if c['degY'] == 2 else 4
        v = dict(G=G, E=c['E'], rhoC=rho, ucR=N[:10], ucI=N[10:20], xA=[(p + q) // 2 for p, q in zip(c['lo'], c['hi'])], xB=[(q - p) // 2 for p, q in zip(c['lo'], c['hi'])], lam=N[20:24], rd=c['rd'], ell=c['ell'],
                 uPolys=[packed(N[24 + 84 * j:108 + 84 * j], WIDTH) for j in range(20)], ys=[packed(N[1704 + 10 * j:1704 + 10 * j + ny], [8] * ny) for j in range(200)], kP=c['kP'])
        r.append(a.replace('\x02', tree).replace('\x04', node)); r += ['  %s := %s\n' % (k, '6' if k == 'degUsed' else str(c['degY']) if k == 'degY' else show(v[k])) for k in keys.split()]; r.append(b.replace('\x02', tree).replace('\x04', node))
    r.append(end.replace('\x06', ''.join('#print axioms %s.%s.cert_ok\n' % (tree, n) for n, f in nodes))); return ''.join(r)
def index(): return [l.split('\t') for l in unpack('index.tsv.zst').decode().splitlines()]   # module, table, first 16 digits of the SHA-256 of its text
OTHER = 'other last digits than the published text (C library, compiler or processor): '
def kept():
    """the texts that are not computed: a line of JSON (names and lengths), then the texts one behind the other"""
    b = unpack('kept.zst'); o = b.index(b'\n') + 1; r = {}
    for m, n in json.loads(b[:o]): r[m] = b[o:o + n].decode(); o += n
    return r
def write(out, mod, t):
    p = out + '/' + mod.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.part%d' % (p, os.getpid())   # written under a name of its own, then renamed in one step
    with open(q, 'w') as f: f.write(t)
    os.replace(q, p)
def whole(a):
    k, out = a; r = []
    if k == 'kept':
        for m, t in kept().items():
            r.append((m, hashlib.sha256(t.encode()).hexdigest()))
            if out: write(out, m, t)
        return r
    b = Book(int(k)); q = Numbers()
    for line in b.files:
        t = text(b, line, q); r.append((line[0], hashlib.sha256(t.encode()).hexdigest()))
        if out: write(out, line[0], t)
    q.p.stdin.close(); q.p.wait(); return r
def main(a):
    ix = index() if a else []; sums = {m: s for m, k, s in ix}; bad = 0
    if a[:1] == ['--list']: print('\n'.join(sums)); return
    if a[:1] in (['--all'], ['--sums']):
        out = a[1] if a[0] == '--all' else None; books = sorted({k for m, k, s in ix}, key=lambda k: 0 if k == 'kept' else -os.path.getsize(D + 'book%03d.zst' % int(k))); n = 0
        with multiprocessing.get_context('fork').Pool(int(a[-1])) as P:
            for r in P.imap_unordered(whole, [(k, out) for k in books]):
                n += len(r); w = [m for m, s in r if s[:16] != sums[m]]; bad += len(w); print(''.join(OTHER + m + '\n' for m in w), end='', file=sys.stderr, flush=True)
                if not out: print('\n'.join('%s\t%s' % x for x in r), flush=True)
        print(n, 'texts,', bad, 'with another sum', file=sys.stderr); sys.exit(3 if bad else 0)
    if len(a) != 2: sys.exit(__doc__)
    k = {m: k for m, k, s in ix}.get(a[0])
    if k is None: sys.exit('no such module here: ' + a[0])
    if k == 'kept': t = kept()[a[0]]
    else: b = Book(int(k)); t = text(b, next(l for l in b.files if l[0] == a[0]), Numbers())
    write(a[1], a[0], t)
    if hashlib.sha256(t.encode()).hexdigest()[:16] != sums[a[0]]: print(OTHER + a[0], file=sys.stderr); sys.exit(3)
if __name__ == '__main__': main(sys.argv[1:])
