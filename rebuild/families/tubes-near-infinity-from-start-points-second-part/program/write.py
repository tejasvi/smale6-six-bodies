"""write.py MODULE OUT      writes the Lean text of MODULE to OUT/<path>.lean
write.py all OUT [PROCESSES]   writes every text of this folder
write.py many NAMES OUT [PROCESSES]   writes the texts whose modules stand in the file NAMES, one a line

Two kinds of files. (1) Short files: a template and a row of a table (program/fill.py, data/short/). (2) Files that carry long numbers. data/lists/<group>.xz holds for such a file its text without
the long numbers and says which number comes in each place:
  N <number> <number> ..      long numbers that are no pieces, as they stand in the text, counted from 0
  F <module> <run> <run> ..   one file; a run is p:b:c = the c pieces from piece b on, n:b:c = c numbers of line N from place b on
  the next line               its text as a JSON string, \\u0001 in the place of every long number
A piece is a tube around one solution of six equations, packed into one whole number. program/pieces.cpp computes it from a start point and the table data/pieces/ (see there); 128 pieces are a
line of the table, 64 lines a file. data/pieces/stored.xz holds the few pieces whose way could not be followed."""
import sys, os, re, json, lzma, hashlib, subprocess, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import fill as FL
HOME = os.path.dirname(HERE); DATA = os.path.join(HOME, 'data'); LISTS, SHORT, PIECES = (os.path.join(DATA, x) for x in ('lists', 'short', 'pieces')); PER, LINES = 128, 64
def place(out, module): return os.path.join(out, *module.split('.')) + '.lean'
def group(module): p = module.split('.'); return '.'.join(p[:3]) if len(p) > 3 else '.'.join(p[:-1])
def sums():
    """module -> SHA-256 of the text as it is written here"""
    R = {}
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        for l in f: a = l.rstrip('\n').split('\t'); R[a[0]] = a[-1]
    return R
def index(): return json.load(open(os.path.join(SHORT, 'index.json')))
def tool():
    """the compiled program; built once for this user, put into its place in one step; None if there is no compiler (only files with tubes need it)"""
    S = [os.path.join(HERE, f) for f in ('pieces.cpp', 'table.h', 'floats.h', 'equations.h', 'linear6.h', 'circle.h', 'exact.h')]; h = hashlib.sha256(b''.join(open(f, 'rb').read() for f in S)).hexdigest()[:16]
    try: flags = set(open('/proc/cpuinfo').read().split('flags', 1)[1].split('\n', 1)[0].split())
    except Exception: flags = set()
    fused = 'fma' in flags and 'avx' in flags                             # the processor has fused steps; else the C library does them, with the same digits, only slower
    d = os.path.join(tempfile.gettempdir(), 'pieces-of-tubes-%d' % os.getuid()); p = os.path.join(d, 'pieces-' + h + ('-fma' if fused else '')); os.makedirs(d, mode=0o700, exist_ok=True)
    if os.stat(d).st_uid != os.getuid(): raise SystemExit('%s belongs to somebody else; set TMPDIR to a folder of your own' % d)
    if not os.path.exists(p):
        c = os.environ.get('CXX') or shutil.which('g++') or shutil.which('clang++')
        if not c: return None
        q = '%s.part%d' % (p, os.getpid())
        try: r = subprocess.run([c, '-std=c++17', '-O3', '-ffp-contract=off'] + (['-mfma'] if fused else []) + ['-o', q, S[0]], capture_output=True, text=True)
        except OSError as e: print('the C++ compiler does not start: %s' % e, file=sys.stderr); sys.exit(3)
        if r.returncode: print('the C++ program could not be compiled:\n' + r.stderr[-800:], file=sys.stderr); sys.exit(3)
        os.replace(q, p)
    return p
def pieces(want, prog, lanes=1):
    """the pieces with the numbers of the set `want`: number -> text (hexadecimal with 0x); LANES processes at most, a negative number: one for each 1,500 pieces, at most so many"""
    if lanes < 0: lanes = min(-lanes, 1 + len(want) // 1500)
    R = {}; L = {}; B = {}
    if not prog: raise RuntimeError('a C++ compiler is needed (g++ or clang++)')
    for i in want: B.setdefault(i // PER, []).append(i % PER)
    for f in sorted({b // LINES for b in B}):
        with lzma.open(os.path.join(PIECES, '%03d.xz' % f), 'rt') as h:
            for k, l in enumerate(h):
                if f * LINES + k in B: L[f * LINES + k] = l.rstrip('\n')
    J = [(b, sorted(B[b])) for b in sorted(B)]; n = max(1, min(lanes, len(J))); left = []
    P = [(J[k::n], subprocess.Popen([prog, os.path.join(DATA, 'systems.txt'), os.path.join(DATA, 'starts.txt')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)) for k in range(n)]
    import threading
    def feed(j, p):
        try: p.stdin.write(''.join('%s %s\n' % (L[b], ','.join(map(str, q))) for b, q in j)); p.stdin.close()
        except BrokenPipeError: pass
    for j, p in P: threading.Thread(target=feed, args=(j, p), daemon=True).start()
    O = [None] * n; T = [threading.Thread(target=lambda k=k, p=p: O.__setitem__(k, p.stdout.read().split('\n'))) for k, (j, p) in enumerate(P)]; [t.start() for t in T]; [t.join() for t in T]
    for (j, p), o in zip(P, O):
        if p.wait(): raise RuntimeError('the program ended with code %d' % p.returncode)
        o = iter(o)
        for b, q in j:
            for i in q:
                x = next(o)
                if x == '-': left.append(b * PER + i)
                else: R[b * PER + i] = b'0x' + x.encode()
    if left:
        left = set(left)
        with lzma.open(os.path.join(PIECES, 'stored.xz'), 'rt') as h:
            for l in h:
                a, x = l.split()
                if int(a) in left: R[int(a)] = b'0x' + x.encode()
    return R
def short(module, idx):
    """the text of a short file, or None"""
    f = idx.get(FL.layer(module)); last = module.split('.')[-1]; first = module[:-len(last) - 1]
    if f:
        for t, L, H, C in FL.blocks(os.path.join(SHORT, f)):
            for i, l in enumerate(L):
                if l == last and H[i] == first: return FL.fill(FL.PLACE.split(t), module, [q[i] for q in C]).encode()
def read_group(g, only=None):
    """N and the files of a group: (module, runs, text without its long numbers)"""
    p = os.path.join(LISTS, g + '.xz')
    if not os.path.exists(p): return [], []
    N, R = [], []
    with lzma.open(p, 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            k, _, r = l.rstrip('\n').partition(' ')
            if k == 'N': N = r.split()
            else:
                m, _, r = r.partition(' '); t = f.readline()
                if only is None or m in only: R.append((m, [(x[0], *map(int, x[2:].split(':'))) for x in r.split()], t))
    return N, R
def heavy(N, r, t, P):
    q = []
    for a, b, c in r: q += [P[i] for i in range(b, b + c)] if a == 'p' else [x.encode() for x in N[b:b + c]]
    o = json.loads(t).encode().split(b'\x01')
    if len(o) != len(q) + 1: raise RuntimeError('the data do not fit together')
    return b''.join(x + y for x, y in zip(o, q + [b'']))
def lay(out, module, b, want):
    if b is None or hashlib.sha256(b).hexdigest() != want.get(module): return False
    p = place(out, module); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'wb') as f: f.write(b)
    os.replace(q, p); return True
def job(a):
    """one file of data: its texts below OUT (all, or those of the set ONLY); returns how many were written and what went wrong"""
    kind, f, out, only, prog, lanes = a; good = 0; bad = []
    try:
        if kind == 'short':
            for t, L, H, C in FL.blocks(os.path.join(SHORT, f)):
                X = FL.PLACE.split(t)
                for i, l in enumerate(L):
                    m = H[i] + '.' + l
                    if only is not None and m not in only: continue
                    if lay(out, m, FL.fill(X, m, [q[i] for q in C]).encode(), WANT): good += 1
                    else: bad.append('another sum: ' + m)
        else:
            N, R = read_group(f, only); w = {i for m, r, t in R for a, b, c in r if a == 'p' for i in range(b, b + c)}; P = pieces(w, prog or tool(), lanes) if w else {}
            for m, r, t in R:
                if lay(out, m, heavy(N, r, t, P), WANT): good += 1
                else: bad.append('another sum: ' + m)
    except Exception as e: bad.append('%s: %s: %s' % (f, type(e).__name__, e))
    return good, bad
if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    WANT = sums(); IDX = index(); cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
    if sys.argv[1] not in ('all', 'many'):
        module, out = sys.argv[1:3]
        if module not in WANT: raise SystemExit('no such module: ' + module)
        g = group(module); good = 0; bad = []
        if os.path.exists(os.path.join(LISTS, g + '.xz')): good, bad = job(('lists', g, out, {module}, None, cpus))
        if not good and not bad and lay(out, module, short(module, IDX), WANT): good = 1
        if not good: print('\n'.join(bad) or 'another sum: ' + module, file=sys.stderr); sys.exit(3)
        sys.exit(0)
    import multiprocessing as mp
    many = sys.argv[1] == 'many'; A = sys.argv[3:] if many else sys.argv[2:]; out = A[0]; n = int(A[1]) if len(A) > 1 else cpus; good = 0; bad = []; prog = tool()
    L = [f[:-3] for f in sorted(os.listdir(LISTS), key=lambda f: -os.path.getsize(os.path.join(LISTS, f)))]
    if many:
        N = {l.strip() for l in open(sys.argv[2]) if l.strip()}; bad += ['no such module: ' + m for m in sorted(N - set(WANT))]; N &= set(WANT); G = {}
        for m in N: G.setdefault(('lists', group(m)), set()).add(m); G.setdefault(('short', IDX.get(FL.layer(m))), set()).add(m)      # a module stands in one of the two; the other passes it over
        J = [('lists', g, out, G['lists', g], prog, -n) for g in L if ('lists', g) in G] + [('short', f, out, z, prog, 1) for (k, f), z in G.items() if k == 'short' and f]; total = len(N)
    else: J = [('lists', g, out, None, prog, -n) for g in L] + [('short', f, out, None, prog, 1) for f in sorted(set(IDX.values()))]; total = len(WANT)
    with mp.get_context('fork').Pool(n) as pool:
        for g, b in pool.imap_unordered(job, J, chunksize=1): good += g; bad += b
    for b in bad[:20]: print(b, file=sys.stderr)
    print('%d of %d texts written, each with the sum of data/sums.tsv.xz' % (good, total)); sys.exit(0 if good == total and not bad else 3)
