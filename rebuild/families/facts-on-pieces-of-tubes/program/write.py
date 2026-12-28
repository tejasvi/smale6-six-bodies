"""write.py MODULE OUT      writes the Lean text of MODULE to OUT/<path>.lean
write.py all OUT [PROCESSES]   writes every text of this folder
write.py many NAMES OUT [PROCESSES]   writes the texts whose modules stand in the file NAMES, one a line
write.py needs MODULE          names the texts of other folders that MODULE takes numbers from

Two kinds of files. (1) Short files: a template and a row of a table (program/fill.py, data/short/). (2) Files that carry long numbers, each number
one packed piece of a tube. Nearly all of these numbers stand already in files of other folders. For such a file data/lists/<group>.xz holds the
text without its long numbers and, in their order, where each number stands. A group file has these lines:
  S <module> <module> ..      the files that numbers are taken from, counted from 0
  N <number> <number> ..      the numbers that stand in no other file, hexadecimal without 0x, counted from 0
  F <module> <run> <run> ..   one file of this folder; a run is a:b:c = the c numbers from number b on in file a of line S, or n:b:c = c numbers of line N
  the next line               its text as a JSON string, \\u0001 in the place of every long number
A long number is a number of 40 or more digits, decimal or hexadecimal (0x..). The files of line S have to stand below OUT before."""
import sys, os, re, json, lzma, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import fill as FL
HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); LISTS, SHORT = os.path.join(HOME, 'data', 'lists'), os.path.join(HOME, 'data', 'short')
LONG = re.compile(rb'(?<![0-9A-Za-z_\x80-\xff])(?:0x[0-9a-fA-F]{40,}|[0-9]{40,}(?![0-9A-Za-z_\x80-\xff]))')
class Missing(Exception): pass      # a source text is not there
class Wrong(Exception): pass        # the data and a source text do not fit together
def place(out, module): return os.path.join(out, *module.split('.')) + '.lean'
def group(module): return '.'.join(module.split('.')[:3 if module.startswith('C143ONRA.') else 2])
def sums():
    """module -> SHA-256 of the text as it is written here"""
    R = {}
    with lzma.open(os.path.join(HOME, 'data', 'sums.tsv.xz'), 'rt') as f:
        for l in f:
            a = l.rstrip('\n').split('\t'); R[a[0]] = a[-1]
    return R
def index(): return json.load(open(os.path.join(SHORT, 'index.json')))
def short(module, idx):
    """the text of a short file, or None"""
    f = idx.get(FL.layer(module)); last = module.split('.')[-1]; first = module[:-len(last) - 1]
    if f:
        for t, L, H, C in FL.blocks(os.path.join(SHORT, f)):
            for i, l in enumerate(L):
                if l == last and H[i] == first: return FL.fill(FL.PLACE.split(t), module, [q[i] for q in C]).encode()
def read_group(g, only=None):
    """S, N and the files of a group: (module, runs, text without its long numbers)"""
    p = os.path.join(LISTS, g + '.xz')
    if not os.path.exists(p): return None
    S = N = None; R = []
    with lzma.open(p, 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            k, _, r = l.rstrip('\n').partition(' ')
            if k == 'S': S = r.split()
            elif k == 'N': N = r.split()
            elif k == 'F':
                m, _, r = r.partition(' '); t = f.readline()
                if only is None or m == only: R.append((m, r, t))
    return S, N, R
class Numbers:
    """the long numbers of the source files, read out of the texts below OUT; the last files, up to 200 MB, stay in memory"""
    def __init__(s, out, idx): s.out, s.idx, s.d, s.size = out, idx, {}, {}
    def of(s, module):
        if module in s.d: return s.d[module]
        p = place(s.out, module); b = open(p, 'rb').read() if os.path.exists(p) else short(module, s.idx)      # a file of this folder is made on the way
        if b is None: raise Missing(module)
        while s.d and sum(s.size.values()) + len(b) > 2e8: k = next(iter(s.d)); del s.d[k], s.size[k]
        s.d[module] = LONG.findall(b); s.size[module] = len(b); return s.d[module]
def runs(r):
    for x in r.split(): a, b, c = x.split(':'); yield a, int(b), int(c)
def heavy(S, N, r, t, numbers):
    q = []
    for a, b, c in runs(r):
        L = [b'0x' + x.encode() for x in N[b:b + c]] if a == 'n' else numbers.of(S[int(a)])[b:b + c]
        if len(L) != c: raise Wrong('the file %s has other numbers than this folder expects' % S[int(a)])
        q += L
    P = json.loads(t).encode().split(b'\x01')
    if len(P) != len(q) + 1: raise Wrong('the data do not fit together')
    o = [P[0]]
    for x, y in zip(q, P[1:]): o.append(x); o.append(y)
    return b''.join(o)
def lay(out, module, b, want):
    if hashlib.sha256(b).hexdigest() != want.get(module): return False
    p = place(out, module); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'wb') as f: f.write(b)
    os.replace(q, p); return True
def say_missing(module, e): return '%s needs the text of %s, which another folder of this package writes or holds (INPUTS.tsv); it has to stand at OUT/%s first' % (module, e, place('', str(e)).lstrip('/'))
def one(module, out):
    want = sums(); idx = index()
    if module not in want: raise SystemExit('no such module: ' + module)
    b = None; G = read_group(group(module), module)
    if G and G[2]:
        try: b = heavy(G[0], G[1], G[2][0][1], G[2][0][2], Numbers(out, idx))
        except Missing as e: print(say_missing(module, e), file=sys.stderr); sys.exit(3)
        except Wrong as e: print('%s: %s' % (module, e), file=sys.stderr); sys.exit(3)
    else: b = short(module, idx)
    if b is None or not lay(out, module, b, want): print('another sum than the published text: ' + module, file=sys.stderr); sys.exit(3)
def job(a):
    """one file of data: its texts below OUT (all, or those of the set ONLY); returns how many were written and what went wrong"""
    kind, f, out, only = a; good = 0; bad = []
    if kind == 'short':
        for t, L, H, C in FL.blocks(os.path.join(SHORT, f)):
            P = FL.PLACE.split(t)
            for i, l in enumerate(L):
                m = H[i] + '.' + l
                if only is not None and m not in only: continue
                if lay(out, m, FL.fill(P, m, [q[i] for q in C]).encode(), WANT): good += 1
                else: bad.append('another sum: ' + m)
    else:
        S, N, R = read_group(f); numbers = Numbers(out, IDX)
        for m, r, t in R:
            if only is not None and m not in only: continue
            try: b = heavy(S, N, r, t, numbers)
            except Missing as e: bad.append(say_missing(m, e)); continue
            except Wrong as e: bad.append('%s: %s' % (m, e)); continue
            if lay(out, m, b, WANT): good += 1
            else: bad.append('another sum: ' + m)
    return good, bad
if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    if sys.argv[1] == 'needs':
        G = read_group(group(sys.argv[2]), sys.argv[2])
        if G and G[2]:
            for i in sorted({int(a) for a, b, c in runs(G[2][0][1]) if a != 'n'}): print(G[0][i])
    elif sys.argv[1] not in ('all', 'many'): one(sys.argv[1], sys.argv[2])
    else:
        import multiprocessing as mp
        WANT = sums(); IDX = index(); many = sys.argv[1] == 'many'; A = sys.argv[3:] if many else sys.argv[2:]; out = A[0]; n = int(A[1]) if len(A) > 1 else os.cpu_count(); good = 0; bad = []
        L = [f[:-3] for f in sorted(os.listdir(LISTS), key=lambda f: -os.path.getsize(os.path.join(LISTS, f)))]
        if many:
            N = {l.strip() for l in open(sys.argv[2]) if l.strip()}; bad += ['no such module: ' + m for m in sorted(N - set(WANT))]; N &= set(WANT); G = {}
            for m in N: G.setdefault(('lists', group(m)), set()).add(m); G.setdefault(('short', IDX.get(FL.layer(m))), set()).add(m)      # a module stands in one of the two; the other passes it over
            J = [('lists', g, out, G['lists', g]) for g in L if ('lists', g) in G] + [('short', f, out, z) for (k, f), z in G.items() if k == 'short' and f]; total = len(N)
        else: J = [('lists', g, out, None) for g in L] + [('short', f, out, None) for f in sorted(set(IDX.values()))]; total = len(WANT)
        with mp.get_context('fork').Pool(n) as pool:
            for g, b in pool.imap_unordered(job, J, chunksize=1): good += g; bad += b
        for b in bad[:20]: print(b, file=sys.stderr)
        print('%d of %d texts written, each with the sum of data/sums.tsv.xz' % (good, total)); sys.exit(0 if good == total and not bad else 3)
