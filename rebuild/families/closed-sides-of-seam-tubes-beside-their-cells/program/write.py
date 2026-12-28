"""write.py MODULE OUT      writes the Lean text of MODULE to OUT/<path>.lean
write.py all OUT [PROCESSES]   writes every text of this folder
write.py many NAMES OUT [PROCESSES]   writes the texts whose modules stand in the file NAMES, one a line
write.py needs MODULE   prints the modules of another folder whose texts have to stand below OUT first

A text of this folder is a test beside certified cells: it imports the texts of its cells and writes their numbers once more. data/texts/<n>.xz holds the texts without what follows from the cells
and from the trees of cuts, two lines a text: "F <module>", then the text as a JSON string with these signs in it:
  \\u0001 i \\u0002      the i-th whole number of nine digits or more in the texts of its cells (in the order of the imports; each number is counted where it stands first)
  \\u0001 i:k \\u0002    the lower 96 k bits of this number: a packed list of whole numbers of 96 bits, cut after k of them
  \\u0003 t|L|h \\u0002          the leaf lines of the tree t: a theorem L0, L1, .. for each leaf, with the way of halvings (h) that leads to it
  \\u0004 t|L|n|f \\u0002        the proof term that puts these leaves together (n at a cut, f at a leaf)
  \\u0005 a \\u0002          the list dls: the centres of the finished tube on this part of its box, less those of the part's cell (a, b, c: three ways to print it)
A line "T <name>" before them, and twelve lists of whole numbers in the next line: the centres of a finished tube (real parts, then imaginary parts), for the texts of this file that need it
data/index.tsv has the first module of every file data/texts/<n>.xz (the modules in the order of their letters)."""
import sys, os, re, json, lzma, math, hashlib, bisect
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
NUM = re.compile(r'(?<![0-9A-Za-z_])[0-9]{9,}(?![0-9A-Za-z_])'); IMP = re.compile(r'^import ([A-Za-z0-9]+\.M[A-Z]\.\S+)$', re.M)
def place(out, module): return os.path.join(out, *module.split('.')) + '.lean'
def numbers(c):
    D = {}
    for x in NUM.findall(c): D.setdefault(x, len(D))
    return list(D)
def parse(s):
    """a tree (.nd axis left right) with leaves (.lf code), as nested tuples"""
    p = 0
    def f():
        nonlocal p
        b = s[p] == '('; p += b
        if s.startswith('.lf ', p):
            q = p + 4
            while q < len(s) and s[q].isdigit(): q += 1
            r = int(s[p + 4:q]); p = q
        else: a = int(s[p + 4]); p += 6; l = f(); p += 1; r = (a, l, f())
        p += b; return r
    return f()
TREE = re.compile(r'^def (\S+) : Ct := (.*)$', re.M)
def leaves(t, half):
    """way and code of each leaf, from left to right"""
    o = []; st = [(t, 'rootB')]
    while st:
        t, w = st.pop()
        if isinstance(t, int): o.append((w, t)); continue
        v = w if w == 'rootB' else '(%s)' % w; st.append((t[2], '%s %s %d true' % (half, v, t[0]))); st.append((t[1], '%s %s %d false' % (half, v, t[0])))
    return o
def lines(L, pre, t, half): return ''.join('theorem %s%d : %s %d %s = true := by decide +kernel\n' % (L, i, pre, c, w if w == 'rootB' else '(%s)' % w) for i, (w, c) in enumerate(leaves(t, half)))
def proof(t, L, nd, lf):
    k = 0
    def f(t):
        nonlocal k
        if isinstance(t, int): k += 1; return '(%s (by decide +kernel) %s%d)' % (lf, L, k - 1)
        return '(%s (by decide +kernel) %s %s)' % (nd, f(t[1]), f(t[2]))
    return f(t)
def okline(s, tree, at=0): return re.compile(r'^theorem \S+ : chkT \((.*)\) %s rootB = true := (.*)$' % re.escape(tree), re.M).search(s, at)
def trees(s):
    """leaf lines and proof terms written out from the trees; a sign belongs to the last tree of its name before it"""
    if '\x03' not in s and '\x04' not in s: return s
    T = {}
    for m in TREE.finditer(s): T.setdefault(m.group(1), []).append((m.start(), m.group(2)))
    def f(m):
        a = (m.group(1) or m.group(2)).split('|'); t = parse([x for i, x in T[a[0]] if i < m.start()][-1])
        return lines(a[1], okline(s, a[0], m.start()).group(1), t, a[2]) if m.group(1) else proof(t, *a[1:])
    return re.sub('\x03([^\x02]*)\x02\n|\x04([^\x02]*)\x02', f, s)
# the differences dls: the polynomials of the finished tube in the coordinates of the part, less those of the part's cell
DLS = re.compile(r'^((?:noncomputable )?def dls(\S*) : List \(List ℤ\) := )(.*)$', re.M); TD8 = re.compile(r'^(?:noncomputable )?def T8(\S*) : TD := .*? ts := \[(.*?)\], cen := (.*?), rin := .*$', re.M); TUBE = re.compile(r'^(?:noncomputable abbrev D : \S+ := \S+\.(\S+)\.td|namespace [A-Za-z0-9]+\.M[A-Z]\.(\S+))$', re.M)
CUT = re.compile(r'C1XL\.Ext\.cutB \S+ \S+ \S+ \(\(\((-?\d+)\), (\d+)\), \(\((-?\d+)\), (\d+)\), \(\((-?\d+)\), (\d+)\)\) (\d+) (\S+)\.wd \S+ \S+ \S+ 6 \S+ \S+ \S+ \S+ dls(\S*) = true')
def unpack(st, n, b=96): return [(-(f >> 1) if f & 1 else f >> 1) for f in ((st >> (b * i)) & ((1 << b) - 1) for i in range(n))]
def pack(cs, b=96): return sum((2 * abs(v) + (v < 0)) << (b * n) for n, v in enumerate(cs))
def move(cs, ts, m, D):
    """a polynomial in the coordinates of a part, times 2^(D (e0 + e1 + e2)); the part is b = c + M g, h = g 2^e in every direction, m = its three pairs (M, e)"""
    P = dict(zip(ts, cs))
    for a in range(3):
        M, e = m[a]
        if e == 0: continue
        R = {}
        for t, v in P.items():
            for b in range(t[a] + 1): u = t[:a] + (b,) + t[a + 1:]; R[u] = R.get(u, 0) + v * 2 ** (e * (D - t[a])) * math.comb(t[a], b) * M ** (t[a] - b)
        P = R
    return P
def parts(s):
    """for every list dls (its ending and its number among those of the same ending): name of the finished tube, place of the part, terms and coefficients of its cell"""
    def count(L):
        N = {}
        for x in L: N[x[0]] = N.get(x[0], 0) + 1; yield (x[0], N[x[0]]), x
    C = {n: ([(int(x[1 + 2 * a]), int(x[2 + 2 * a])) for a in range(3)], int(x[7]), x[8]) for n, x in count([(x[8],) + x[:8] for x in CUT.findall(s)])}; q = [a or b for a, b in TUBE.findall(s)]; R = {}
    for n, (_, ts, cen) in count(TD8.findall(s)):
        if n in C: ts = [tuple(map(int, x.split(', '))) for x in ts[1:-1].split('), (')]; m, D, f = C[n]; v = [unpack(int(x), len(ts)) for x in re.findall(r'[0-9]+', cen)]; R[n] = (q[-1] if f == 'D' and q else f, m, D, ts, v)
    return R
def show(L, form):
    if form == 'a': return '[%s]' % ', '.join('[%s]' % ', '.join(map(str, l)) for l in L)
    if form == 'b': return '[%s]' % ', '.join('[%s]' % ', '.join('(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1) for v in l) for l in L)
    return ', '.join(str(pack(l, 256)) for l in L)
def differences(s, tubes):
    """the lists dls, from the polynomials of the finished tubes (tubes: name -> twelve lists)"""
    if '\x05' not in s: return s
    P = parts(s); N = {}
    def f(m):
        n = m.group(2); N[n] = N.get(n, 0) + 1; n = n, N[n]
        if '\x05' not in m.group(3): return m.group()
        k, pl, D, ts, v = P[n]; kk = D * sum(e for _, e in pl); O = tubes[k]; L = []
        for p in (0, 1):
            for j in range(6): X = move(O[6 * p + j], ts, pl, D); L.append([X.get(t, 0) - (c << kk) for t, c in zip(ts, v[2 * j + p])])
        return m.group(1) + re.sub('\x05(.)\x02', lambda q: show(L, q.group(1)), m.group(3))
    return DLS.sub(f, s)
def fill(s, c, tubes):
    """the text s with signs, filled from the texts c of its cells and from its trees"""
    I = numbers(c) if '\x01' in s else []
    def sign(m): i, _, k = m.group(1).partition(':'); return I[int(i)] if not k else str(int(I[int(i)]) & ((1 << 96 * int(k)) - 1))
    s = re.sub('\x01([0-9:]+)\x02', sign, s)
    return trees(differences(s, tubes))
def index(): return [l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'index.tsv'))]
class Tubes(dict):
    """the finished tubes of a file: their lines are read when they are asked for"""
    def __getitem__(self, k):
        v = dict.__getitem__(self, k)
        if isinstance(v, str): v = json.loads(v); self[k] = v
        return v
def read(f, only):
    """the texts with signs of one file, all or those of the set `only`"""
    T = Tubes()
    with lzma.open(os.path.join(DATA, 'texts', f + '.xz'), 'rt', encoding='utf-8', newline='\n') as h:
        for l in h:
            m = l[2:].rstrip('\n'); t = h.readline()
            if l[0] == 'T': T[m] = t
            elif only is None or m in only: yield m, json.loads(t), T
def sources(s): return [x for x in IMP.findall(s)] if '\x01' in s else []
CACHE = {}
def made(m, out):
    """the text of one module; a source that belongs to this folder is made too, any other has to stand below OUT"""
    f = where(m)
    if f not in CACHE:
        if len(CACHE) > 3: CACHE.pop(next(iter(CACHE)))
        CACHE[f] = {k: (s, T) for k, s, T in read(f, None)}
    s, T = CACHE[f][m]; c = []
    for x in sources(s):
        if x in SUMS: c.append(made(x, out)); continue
        p = place(out, x)
        if not os.path.exists(p): raise FileNotFoundError('a text of another folder is not there (INPUTS.tsv): ' + p)
        with open(p, encoding='utf-8') as h: c.append(h.read())
    return fill(s, '\n'.join(c), T)
def job(a):
    names, out = a; good = 0; bad = []
    for m in names:
        try: b = made(m, out).encode()
        except FileNotFoundError as e: bad.append('%s: %s' % (m, e)); continue
        if hashlib.sha256(b).hexdigest() != SUMS[m]: bad.append('another sum: ' + m); continue
        p = place(out, m); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
        with open(q, 'wb') as h: h.write(b)
        os.replace(q, p); good += 1
    return good, bad
def needs(m):
    """the texts of other folders that a module reads, through its sources of this folder too"""
    s = next(s for k, s, T in read(where(m), {m})); return sorted({y for x in sources(s) for y in (needs(x) if x in SUMS else [x])})
if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    X = index(); first = [x[0] for x in X]; where = lambda m: X[max(0, bisect.bisect_right(first, m) - 1)][1]; SUMS = W = {}
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        for l in f: a = l.rstrip('\n').split('\t'); W[a[0]] = a[-1]
    if sys.argv[1] == 'needs':
        if sys.argv[2] not in W: raise SystemExit('no such module: ' + sys.argv[2])
        print('\n'.join(needs(sys.argv[2])) or 'nothing'); sys.exit(0)
    if sys.argv[1] not in ('all', 'many'):
        m, out = sys.argv[1:3]
        if m not in W: raise SystemExit('no such module: ' + m)
        good, bad = job(([m], out))
        if not good: print('\n'.join(bad) or 'not found: ' + m, file=sys.stderr); sys.exit(3)
        sys.exit(0)
    import multiprocessing as mp
    many = sys.argv[1] == 'many'; A = sys.argv[3:] if many else sys.argv[2:]; out = A[0]; n = int(A[1]) if len(A) > 1 else len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
    N = {l.strip() for l in open(sys.argv[2]) if l.strip()} if many else set(W); bad = ['no such module: ' + m for m in sorted(N - set(W))]; N &= set(W); G = {}; good = 0
    for m in sorted(N): G.setdefault(where(m), []).append(m)
    J = [(L[i:i + 40], out) for f, L in sorted(G.items()) for i in range(0, len(L), 40)]
    with mp.get_context('fork').Pool(n) as pool:
        for g, b in pool.imap_unordered(job, J, chunksize=1): good += g; bad += b
    for b in bad[:20]: print(b, file=sys.stderr)
    print('%d of %d texts written, each with the sum of data/sums.tsv.xz' % (good, len(N))); sys.exit(0 if good == len(N) and not bad else 3)
