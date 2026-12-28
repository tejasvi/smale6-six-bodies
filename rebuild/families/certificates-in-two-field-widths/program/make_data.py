"""make_data.py TEXTS SUMS DATA [LANES [ONLY]]   how the tables of this folder were made.
TEXTS: a folder with the texts below their module paths;  SUMS: one line a text, module TAB SHA-256;  DATA: where the books and
index.tsv.xz go;  ONLY: a pattern, to make the books of some names alone.
Every text is held against its sum first.  Where a comment names a file with its whole path, the path is cut down to the name of
the file; where it names a clock time, the time is left out.  Nothing else changes, not even the number of lines; these texts are
listed in new_sums.tsv (module TAB SHA-256 of the published text TAB SHA-256 of the text as it is written now).  Every book is
read back and compared before it counts.
Standard library only."""
import hashlib, lzma, os, re, sys, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import tables
TEXTS, SUMS, DATA = sys.argv[1:4]; LANES = int(sys.argv[4]) if len(sys.argv) > 4 else 1; ONLY = re.compile(sys.argv[5]) if len(sys.argv) > 5 else None; MOST, BYTES = 256, 48 << 20
RULES = [(re.compile(r'(?<![A-Za-z0-9_.])/(?:[A-Za-z0-9_.+-]+/)+(?=[A-Za-z0-9_.+-])'), ''),   # /a/b/c.txt -> c.txt
         (re.compile(r'(?<![A-Za-z0-9_./+-])(?:[A-Za-z0-9_.+-]+/){3,}(?=[A-Za-z0-9_+-]+\.[a-z]{2,5}\b)'), ''),   # a/b/c/d.txt -> d.txt
         (re.compile(r'(\d{4}-\d{2}-\d{2})T\d{2}:\d{2}(?::\d{2})?Z'), r'\1'),   # the day stays, the hour goes
         (re.compile(r' at \d{1,2}:\d{2}(?::\d{2})?Z'), '')]
SIGNS = re.compile(r'/-|-/|--|"(?:[^"\\\n]|\\.)*"|\n')
path = lambda m: os.path.join(TEXTS, *m.split('.')) + '.lean'
key = lambda m: [(0, int(x), '') if x.isdigit() else (1, 0, x) for x in re.split(r'(\d+)', m)]
sha = lambda t: hashlib.sha256(t.encode('utf-8')).hexdigest()


def comments(t):
    """(from, to) of the comments of a Lean text: from -- to the end of the line, and /- .. -/ with those inside of them"""
    depth = 0; line = None; at = 0
    for x in SIGNS.finditer(t):
        w = x.group()
        if line is not None:
            if w == '\n': yield line, x.start(); line = None
        elif w == '/-':
            if depth == 0: at = x.start()
            depth += 1
        elif w == '-/':
            if depth: depth -= 1
            if depth == 0 and at is not None: yield at, x.end(); at = None
        elif w == '--' and depth == 0: line = x.start()
    if line is not None: yield line, len(t)


def neutral(t):
    """the text with whole paths and clock times taken out of its comments"""
    if not any(r.search(t) for r, _ in RULES): return t
    out = []; p = 0
    for a, b in comments(t):
        c = t[a:b]
        for r, w in RULES: c = r.sub(w, c)
        out.append(t[p:a]); out.append(c); p = b
    return ''.join(out) + t[p:]


def _told(f):
    """a stop inside a worker reaches the main process: a pool passes on errors, but not SystemExit"""
    def g(*a):
        try: return f(*a)
        except SystemExit as e: raise RuntimeError(e.code) from None
    g.__name__, g.__qualname__, g.__module__, g.__doc__ = f.__name__, f.__qualname__, f.__module__, f.__doc__; return g


@_told
def book(a):
    name, L = a; it = []; sums = []; changed = []
    for m, h in L:
        b = open(path(m), 'rb').read()
        if hashlib.sha256(b).hexdigest() != h: raise SystemExit('another sum: ' + m)
        t = b.decode('utf-8'); u = neutral(t)
        if u != t:
            if u.count('\n') != t.count('\n'): raise SystemExit('lines changed: ' + m)
            changed.append((m, h, sha(u))); h = sha(u)
        it.append((m, u)); sums.append((m, h))
    tables.write_book(os.path.join(DATA, name), it)
    if list(tables.read_book(os.path.join(DATA, name))) != it: raise SystemExit('not the same after reading back: ' + name)
    return name, len(it), sum(len(t) for _, t in it), os.path.getsize(os.path.join(DATA, name)), sums, changed


def main():
    os.makedirs(DATA, exist_ok=True); S = dict(l.rstrip('\n').split('\t')[:2] for l in open(SUMS)); kinds = {}
    if ONLY: S = {m: h for m, h in S.items() if ONLY.match(m)}
    for m in S: a = m.split('.'); kinds.setdefault(('-'.join(a[:2]) if len(a) > 2 else a[0] + '-kit').lower(), []).append(m)
    J = []
    for k, M in sorted(kinds.items()):
        M.sort(key=key); cur = []; size = 0; no = 0
        for m in M + [None]:
            s = os.path.getsize(path(m)) if m else 0
            if cur and (m is None or len(cur) >= MOST or size + s > BYTES): no += 1; J.append(('%s-%03d.book.xz' % (k, no), cur)); cur = []; size = 0
            if m: cur.append((m, S[m])); size += s
    print('texts', len(S), 'books', len(J), flush=True); n = plain = packed = 0; R = {}; C = []
    with mp.Pool(LANES) as p:
        for i, (b, c, t, q, s, ch) in enumerate(p.imap_unordered(book, J, chunksize=1)):
            n += c; plain += t; packed += q; R[b] = s; C += ch
            if i % 25 == 24: print(i + 1, 'books, texts', n, 'plain', plain, 'packed', packed, flush=True)
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'wt', preset=9) as f:
        for b, _ in J:
            for m, h in R[b]: f.write('%s\t%s\t%s\n' % (m, b, h))
    with open(os.path.join(DATA, 'new_sums.tsv'), 'w') as f:
        for r in sorted(C): f.write('\t'.join(r) + '\n')
    print('WHOLE texts', n, 'of', len(S), 'books', len(J), 'plain', plain, 'packed', packed, 'comments changed', len(C))


if __name__ == '__main__': main()
