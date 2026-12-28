#!/usr/bin/env python3
"""print_texts.py: the Lean texts of the certificate files, out of the tables in data/ and the numbers that program/numbers computes.
  print_texts.py MODULE OUT          one text, written to OUT/<path of the module>.lean
  print_texts.py --all OUT LANES     all texts
  print_texts.py --sums LANES        no texts, only the SHA-256 of each (module TAB sum), to standard output
  print_texts.py --list              the names of all modules
Only the standard library is used; `zstd` is called to unpack the tables."""
import sys, os, json, struct, subprocess, hashlib, multiprocessing
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'
sys.set_int_max_str_digits(20000)
IN = struct.Struct('<43i4x29d'); NOUT = 20 + 4 + 20 * 84 + 200 * 10; OUT = struct.Struct('<q%dd' % NOUT)
WIDTH = [12 if s <= 1 else 10 for s in range(7) for a in range(s + 1) for b in range(s - a + 1)]   # bytes of a coefficient in a packed polynomial: 96 binary digits up to degree 1, 80 above
def unpack(name): return subprocess.run(['zstd', '-dcq', '--long=27', D + name], stdout=subprocess.PIPE, check=True).stdout
FORMS = json.load(open(D + 'forms.json'))
class Book:
    """one table: a line of JSON (columns and their lengths), then the columns one behind the other, numbers as hexadecimal digits"""
    def __init__(self, k):
        b = unpack('book%03d.zst' % k); i = b.index(b'\n'); h = json.loads(b[:i]); self.n, self.m = h['certificates'], h['corrected']; o = i + 1; self.c = {}
        for name, size in h['columns']: self.c[name] = b[o:o + size] if name in ('files', 'few', 'frames') else bytes.fromhex(b[o:o + size].decode()); o += size
        self.files = [l.split('\t') for l in self.c['files'].decode().splitlines()]; self.cor = {}
        for j in range(self.m): self.cor[int.from_bytes(self.c['which'][4 * j:4 * j + 4], 'little')] = j
        self.few = {}; self.frames = json.loads(self.c['frames'])
        for i, k, d in json.loads(self.c['few']): self.few.setdefault(i, []).append((k, d))
    def number(self, col, planes, fields, i, f):   # field f of certificate i: the bytes of a number lie in as many planes, lowest first
        c, n = self.c[col], self.n; return bytes(c[(p * fields + f) * n + i] for p in range(planes))
    def certificate(self, i):
        g = lambda col, planes, f, q: self.number(col, planes, f, i, q); s8 = lambda v: v - 256 if v > 127 else v
        box = [int.from_bytes(g('box', 10, 6, q), 'little') for q in range(6)]
        return dict(lo=box[:3], hi=box[3:], E=[s8(self.c['E'][q * self.n + i]) for q in range(30)], kP=[self.c['kP'][q * self.n + i] for q in range(6)], way=self.c['way'][i], degY=self.c['degY'][i], deg=self.c['deg'][i],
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
        self.p.stdin.write(IN.pack(c['way'], c['degY'] or 1, c['zero'], 4 if c['deg'] == 4 else 0, *G, *c['E'], *x(rho), *x(c['lo']), *x(c['hi']), *c['y'])); self.p.stdin.flush()
        r = OUT.unpack(self.p.stdout.read(OUT.size))
        if r[0] != 1: raise ValueError('the solution was not followed to all points of the grid')
        return [int(z) for z in r[1:]]
def packed(v, w): return int.from_bytes(b''.join((2 * abs(z) + (z < 0)).to_bytes(q, 'little') for z, q in zip(v, w)), 'little')
def text(book, line, numbers):
    """the text of one file: opening, and for every certificate its fields between the two halves of its form"""
    mod, op, charts, nodes, first, tree = line; nodes = [z.split(':') for z in nodes.split()]; tree = tree or mod.rsplit('.', 1)[0]; charts = [[[int(z) for z in x.split()] for x in y.split('|')] for y in charts.split(';')]
    show = lambda v: '[' + ', '.join(map(str, v)) + ']'; free = book.frames[mod] if op == '-' else None
    if not free: opening, end = FORMS['openings'][int(op)]
    r = [free[0] if free else opening.replace('\x01', mod).replace('\x05', str(len(nodes)))]
    for t, (node, form, chart) in enumerate(nodes):
        i = int(first) + t; a, b, keys = FORMS['forms'][int(form)]; G, rho = charts[int(chart)]; c = book.certificate(i); N = numbers(G, rho, c); size = WIDTH[:35] if c['deg'] == 4 else WIDTH
        for k, d in book.corrections(i): N[k] += d
        ny = 10 if c['degY'] == 2 else 4
        v = dict(G=G, E=c['E'], rhoC=rho, ucR=N[:10], ucI=N[10:20], xA=[(p + q) // 2 for p, q in zip(c['lo'], c['hi'])], xB=[(q - p) // 2 for p, q in zip(c['lo'], c['hi'])], lam=N[20:24], rd=c['rd'], ell=c['ell'],
                 uPolys=[packed(N[24 + 84 * j:24 + 84 * j + len(size)], size) for j in range(20)], ys=[packed(N[1704 + 10 * j:1704 + 10 * j + ny], [8] * ny) for j in range(200)], kP=c['kP'])
        if not free: r.append(a.replace('\x02', tree).replace('\x04', node))
        r += ['  %s := %s\n' % (k, str(c['deg']) if k == 'degUsed' else str(c['degY']) if k == 'degY' else show(v[k])) for k in keys.split()]
        r.append(free[t + 1] if free else b.replace('\x02', tree).replace('\x04', node))
    if free: return ''.join(r)
    r.append(end.replace('\x06', ''.join('#print axioms %s.%s.cert_ok\n' % (tree, n) for n, f, h in nodes))); return ''.join(r)
def index(): return [l.split('\t') for l in unpack('index.tsv.zst').decode().splitlines()]
def write(out, mod, t):
    p = out + '/' + mod.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.part%d' % (p, os.getpid())   # the same bytes in every country: UTF-8, line ends as they are
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(t)
    os.replace(q, p)
def whole(a):
    k, out = a; b = Book(k); q = Numbers(); r = []
    for line in b.files:
        t = text(b, line, q); r.append((line[0], hashlib.sha256(t.encode()).hexdigest()))
        if out: write(out, line[0], t)
    q.p.stdin.close(); q.p.wait(); return r
def main(a):
    if a[:1] == ['--list']: print('\n'.join(m for m, k in index())); return
    if a[:1] in (['--all'], ['--sums']):
        out = a[1] if a[0] == '--all' else None; books = sorted({int(k) for m, k in index()}, key=lambda k: -os.path.getsize(D + 'book%03d.zst' % k)); n = 0
        with multiprocessing.get_context('fork').Pool(int(a[-1])) as P:
            for r in P.imap_unordered(whole, [(k, out) for k in books]):
                n += len(r)
                if not out: print('\n'.join('%s\t%s' % x for x in r), flush=True)
        print(n, 'texts', file=sys.stderr); return
    if len(a) != 2: sys.exit(__doc__)
    k = dict(index()).get(a[0])
    if k is None: sys.exit('no such module here: ' + a[0])
    b = Book(int(k)); write(a[1], a[0], text(b, next(l for l in b.files if l[0] == a[0]), Numbers()))
if __name__ == '__main__': main(sys.argv[1:])
