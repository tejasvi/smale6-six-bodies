"""write.py: the Lean texts of this folder, byte for byte.

    python3 write.py OUT MODULE [MODULE ..]        writes OUT/<path of the module>.lean
    python3 write.py OUT --list FILE [LANES]       the modules named in FILE, one a line (first column)
    python3 write.py OUT --package NAME [LANES]    a whole package (first part of the module names)
    python3 write.py OUT --all [LANES]             all of them
    python3 write.py --names                       the names of all modules
    python3 write.py --check SUMS [LANES] [EVERY]  writes nothing: builds the texts and compares their SHA-256 with the table SUMS (module TAB sum); EVERY = 20: one block in twenty

A text is a frame with marks (tables data/<package>.xz) and, for a file with records, a row of numbers for each record: 14 doubles of the root, 14 radii, 14 small numbers.
Everything else in a record is computed: see branch.py and series.c. The records were made with matrix routines whose last digits depend on the kind of processor: a text carries S (AVX-512) or H (AVX2 only), or one such letter for each of its records.
series.c writes both kinds out step by step, so every processor gives the same bytes."""
import sys, os, re, json, lzma, bisect, hashlib, itertools, functools
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import numpy as np
import forms, branch
I = int.from_bytes; REF = re.compile(r'^@=(\d+)$', re.M)
INDEX = json.load(open(DATA + '/index.json')); FIRST = {p: [b[0] for b in q] for p, q in INDEX.items()}


@functools.lru_cache(1)
def lines(): return lzma.open(DATA + '/lines.xz', 'rt', encoding='utf-8').read().split('\n')


@functools.lru_cache(1)
def equations(): return json.load(lzma.open(DATA + '/equations.json.xz', 'rt'))


def wide(b, n, w, size=16):
    """14 whole numbers a record, stored as planes of bytes"""
    a = np.zeros((n, 14, size), np.uint8)
    if w: a[:, :, :w] = np.frombuffer(b, np.uint8).reshape(14, w, n).transpose(2, 0, 1)
    return a


@functools.lru_cache(4)
def block(package, k):
    """one block: module -> (frame, form, setting, rows), rows = list of (root, radii, small numbers, bounds ell, corrections, small numbers of the lower half-widths where they are others)"""
    _, at, size, n = INDEX[package][k]                     # size: the seven parts (head, frames, roots, radii, small numbers, ell, corrections), each an xz stream of its own
    with open('%s/%s.xz' % (DATA, package), 'rb') as f: f.seek(at); b = f.read(sum(size))
    p = 0; S = []
    for x in size: S.append(lzma.decompress(b[p:p + x]) if x else b''); p += x
    h = json.loads(S[0]); N = sum(h['records']); wr, wd, we = h['width']; z = np.frombuffer(wide(S[2], N, 8, 8).tobytes(), '<f8').reshape(N, 14) if N else None; r, d = [wide(S[3], N, wr).tobytes(), wide(S[4], N, wd).tobytes()] if N else [b'', b'']; ne = len(S[5]) // (14 * we) if we else 0; e = wide(S[5], ne, we).tobytes(); fx = S[6].decode().split('\n')
    row = lambda q, i: [I(q[224 * i + 16 * a:224 * i + 16 * a + 16], 'little') for a in range(14)]; o = {}; t = i = j = 0
    for m, form, st, c, l, f in zip(h['texts'], h['form'], h['setting'], h['records'], h['length'], fx):
        R = []; f = json.loads(f) if f else {}
        for u in range(c): R.append((z[i], row(r, i), [(v >> 1) ^ -(v & 1) for v in row(d, i)], row(e, j) if form in 'BMX' else None, f.get(str(u)), f.get('l%d' % u))); i += 1; j += form in 'BMX'
        o[m] = (S[1][t:t + l], form, st, R); t += l
    return o


def place(m): p = m.split('.')[0]; return p, bisect.bisect_right(FIRST.get(p, []), m) - 1


def entry(m):
    p, k = place(m); b = block(p, k) if k >= 0 else {}
    if m not in b: raise KeyError('no such text here: ' + m)
    return b[m]


def frame(m): return REF.sub(lambda k: lines()[int(k[1])], entry(m)[0].decode())


CHART = {}


def compute(st, name, rows, k, pc, h, z, third):
    if name not in CHART:
        if len(CHART) > 300: CHART.clear()
        CHART[name] = branch.Chart(rows, k)
    f = lambda q: np.array([[x / forms.SC for x in v] for v in q]); return branch.numbers(CHART[name], f(pc), f(h), np.array(z), third, st == 'S')


def texts(mods):
    """module -> text for a list of modules; the records of one system and one setting are computed together"""
    T = {}; G = {}; J = {}
    for m in mods:
        t = frame(m); _, form, st, R = entry(m)
        if form == '-': T[m] = t; continue
        K = forms.places(form, t, lambda x: frame(x or m.rsplit('.', 1)[0] + '.LU')); assert len(K) == len(R), m; J[m] = [t, form, K, R, [None] * len(R)]
        for i, (key, pc, h) in enumerate(K): G.setdefault((st if len(st) == 1 else st[i], form, key), []).append((m, i))
    for (st, form, key), Q in G.items():
        rows, k = (forms.rows_of(key), 3) if key[0] == '[' else equations()[key][::-1]
        for c in range(0, len(Q), 400):
            q = Q[c:c + 400]; X = compute(st, key, rows, k, [J[m][2][i][1] for m, i in q], [J[m][2][i][2] for m, i in q], [J[m][3][i][0] for m, i in q], form != 'R')
            for (m, i), n in zip(q, forms.nums(form, *X)): J[m][4][i] = n
    for m, (t, form, K, R, N) in J.items():
        W = []
        for (key, pc, h), (z, r, d, ell, fix, low), n in zip(K, R, N):
            if fix: n.correct(fix)
            H = L = None
            if form != 'R': y = forms.half_widths(n.F, r, h); H = [a + b for a, b in zip(y, d)]; L = [a + b for a, b in zip(y, low)] if low else None
            W.append(forms.words(form, n, r, H, ell, pc, L))
        T[m] = forms.fill(form, t, W)
    return T


def put(out, m, t):
    f = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w', encoding='utf-8', newline='').write(t)


def some(a):
    out, mods, sums = a; n = bad = 0; w = []
    for i in range(0, len(mods), 60):
        T = texts(mods[i:i + 60])
        for m, t in T.items():
            n += 1
            if out: put(out, m, t)
            if sums and hashlib.sha256(t.encode()).hexdigest() != sums[m]: bad += 1; w.append(m)
    return n, bad, w


def many(out, mods, lanes, sums=None):
    import multiprocessing as mp
    mods = sorted(mods); J = []
    for _, g in itertools.groupby(mods, key=lambda m: (m.split('.')[0], bisect.bisect_right(FIRST[m.split('.')[0]], m))):
        g = list(g); J += [(out, g[i:i + 300], {m: sums[m] for m in g[i:i + 300]} if sums else None) for i in range(0, len(g), 300)]
    n = bad = 0; W = []; branch.library(3)
    with mp.get_context('fork').Pool(lanes) as p:
        for x, y, w in p.imap_unordered(some, J): n += x; bad += y; W += w; (n // 20000 != (n - x) // 20000) and print(n, 'texts', bad, 'with another sum', flush=True)
    print('texts', n, 'with another sum', bad, *W[:20]); return bad


def names(package=None): return [m for p in ([package] if package else INDEX) for k in range(len(INDEX[p])) for m in block(p, k)]


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) >= 2 and a[0] == '--check':
        S = dict(l.split()[:2] for l in open(a[1])); e = int(a[3]) if len(a) > 3 else 1; M = [m for m in S if (sum(map(ord, place(m)[0])) + place(m)[1]) % e == 0]; sys.exit(1 if many(None, M, int(a[2]) if len(a) > 2 else 4, S) else 0)
    if a == ['--names']: print('\n'.join(names())); sys.exit(0)
    if len(a) < 2: sys.exit(__doc__)
    if a[1] == '--list': many(a[0], [l.split()[0] for l in open(a[2]) if l.strip()], int(a[3]) if len(a) > 3 else 4)
    elif a[1] == '--package': many(a[0], names(a[2]), int(a[3]) if len(a) > 3 else 4)
    elif a[1] == '--all': many(a[0], names(), int(a[2]) if len(a) > 2 else 4)
    else:
        for m, t in texts(a[1:]).items(): put(a[0], m, t)
