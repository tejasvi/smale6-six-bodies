"""slabs.py MODULE OUT              writes the Lean text of MODULE (B0SC..) below OUT
slabs.py all OUT [PART PARTS]     every text of the table, or one of PARTS equal shares

A file B0SC.G<slab>.R<root>C<part>, B0SC.P<slab>.R<root> or B0SC.W<slab>.R<root> holds certificates for one solution over a row of boxes in two parameters. data/frames holds the texts with marks. In front of such a file stand five lines:
  @N ..           the number of its certificates
  @kind ..        a number for each of them (the way in which the smaller boxes are excluded, kept as it is), k*n = n times k
  @box ..         centre and half width of the boxes, whole numbers at 2^-80. i:c,h = from the i-th box on, along s; the others along d: l/h = left end and half width; without l/ the box begins where the one before it ends, = is the half width before
  @start ..       i:.. = a start for the 12 real numbers of the solution over the i-th box, each as m.e = m 2^e (the other boxes start from the solution over the nearest box before them, carried along its slopes)
  @radii ..       12 radii a certificate, whole numbers at 2^-80, each less twice the one before it plus the one before that
@Ds and @Es stand for the two lists of packed certificates (records.py), @C for the lines of the single tests and @tree for the proof that puts them together. A text is written only when the first 16 digits of its SHA-256 are those of the table."""
import sys, os, subprocess, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import records as C


def tree(x, y):
    if y - x == 1: return '(forall_lt_one %d c%d)' % (x, x)
    m = (x + y) // 2; return '(forall_lt_split %d %d %d %s %s)' % (x, m, y, tree(x, m), tree(m, y))


def pack(v, W): return sum((a + (1 << (W - 1))) << (W * i) for i, a in enumerate(v))
def guess(g, done): b = min(reversed(done), key=lambda q: max(abs(g[0] - q[0]) / q[2], abs(g[1] - q[1]) / q[3])); return [b[4 + j] + (b[28 + 2 * j] * (g[0] - b[0]) + b[29 + 2 * j] * (g[1] - b[1]) >> 80) for j in range(12)]


def boxes(t):
    e = 0; h = 0
    for a in t.split(' '):
        if ':' in a: c, w = map(int, a.split(':')[1].split(',')); continue
        if '/' in a: l, a = a.split('/'); e = int(l)
        if a != '=': h = int(a)
        yield [c, e + h, w, h]; e += 2 * h


def certificates(T, name, W1, W2, S, out):
    """the packed numbers of a file"""
    eq, link, k = C.CHARTS[name]; EQ = __import__('equations_' + eq); kind = [int(a) for p in T['kind'].split(' ') for a, b in [p.split('*')] for _ in range(int(b))]; R = [int(v) for v in T['radii'].split(' ')]; z = [0] * 12; done = []; Ds, Es = [], []
    st = {int(a): [int(m) << int(e) for m, e in (v.split('.') for v in b.split(','))] for a, b in (p.split(':') for p in T['start'].split(' '))}
    for i, g in enumerate(boxes(T['box'])):
        r = [u + 2 * v - t for u, v, t in zip(R[12 * i:12 * i + 12], done[-1][16:28] if i else z, done[-2][16:28] if i > 1 else z)]; g, y = C.certificate(EQ, g[:2], g[2:], st.get(i) or guess(g, done), r, 0, out); done.append(g)
        Ds.append(pack([kind[i]] + g, W1) | pack([v >> S for v in y], W2) << (53 * W1)); e = link(g); assert len(e) == k; Es.append(pack(e, W1))
    assert len(Ds) == int(T['N']); return Ds, Es


def text(m, want, x, out):
    if x.startswith('@N '):
        Y = x.split('\n'); T = dict(l[1:].split(' ', 1) for l in Y[:5]); o = []; n = int(T['N']); q = next(l for l in Y if l.startswith('@C ')).split(' '); name, W = q[1], tuple(map(int, q[2:])); L = dict(zip(('@Ds', '@Es'), certificates(T, name, *W, out)))
        for l in Y[5:]:
            if l in L: o.append('noncomputable def %s : List Nat := [\n  ' % l[1:] + ',\n  '.join(map(str, L[l])) + ']')
            elif l == '@tree': o.append('  ' + tree(0, n))
            elif l.startswith('@C '): o += ['set_option maxHeartbeats 0 in\ntheorem c%d : %s %d %d %d (Ds.getD %d 0) (Es.getD %d 0) = true := by decide +kernel\n' % (j, name, *W, j, j) for j in range(n)]
            else: o.append(l)
        x = '\n'.join(o)
    if hashlib.sha256(x.encode()).hexdigest()[:16] != want: raise RuntimeError('another checksum, not written')
    return x


def block(m): p = m.split('.')[1]; return p if p[0] in 'GVK' and (p[1:].isdigit() or p[:2] == 'VT' and p != 'VTightV1' or p == 'K') else 'P_W' if p[0] in 'PW' and p[1:].isdigit() else 'rest'


def blocks(want=None):
    """{module: (16 digits, frame)} of each block of the table, or of the one that holds the module"""
    for b in sorted(f[:-4] for f in os.listdir(DATA + '/frames')) if want is None else [block(want)]:
        t = subprocess.run(['zstd', '-dcq', '--long=27', DATA + '/frames/' + b + '.zst'], stdout=subprocess.PIPE, check=True).stdout.decode(); F = {}
        for r in t.split('\n@@@ ')[1:]: h, x = r.split('\n', 1); m, s = h.split(); F[m] = (s, x)
        yield F


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2]); part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); n = bad = k = 0
    for F in blocks(None if what == 'all' or '.' not in what else what):
        if what != 'all' and what not in F: continue
        for m in (F if what == 'all' else [what]):
            k += 1
            if what == 'all' and k % parts != part: continue
            try: t = text(m, *F[m], os.path.join(out, '.library'))
            except RuntimeError as e: print(m, e, file=sys.stderr, flush=True); bad += 1; continue
            f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); g = f + '.part%d' % os.getpid()
            with open(g, 'w', encoding='utf-8') as h: h.write(t)
            os.replace(g, f); n += 1
    if what != 'all' and not n and not bad: sys.exit('not in the table: ' + what)
    print('texts written', n, 'not right', bad); sys.exit(1 if bad or not n else 0)


if __name__ == '__main__': main()
