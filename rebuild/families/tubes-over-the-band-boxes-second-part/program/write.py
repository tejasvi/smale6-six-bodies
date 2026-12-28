"""write.py MODULE OUT      writes the Lean text of MODULE to OUT/<path>.lean
write.py all OUT [PROCESSES]   writes every text of this folder
write.py many NAMES OUT [PROCESSES]   writes the texts whose modules stand in the file NAMES, one a line
write.py needs MODULE   prints the modules of another folder whose texts have to stand below OUT first

data/lists/<group>.xz holds the texts of a group without their long numbers and says which number comes in each place:
  N <number> <number> ..      long numbers that are no pieces, as they stand in the text, counted from 0
  S <module> <module> ..      texts of another folder with lists of pieces, counted from 0
  F <module> <run> <run> ..   one file; a run is p:b:c = the c pieces from piece b on, n:b:c = the c numbers of line N from place b on,
                              s:m:b:c:e = the c pieces from place b on of the list in text m of line S, each cut to the edge e of its slab (1 or -1; 0 = as it is)
  the next line               its text as a JSON string, \\u0001 in the place of every long number
A piece is a tube around one solution of six equations, packed into one whole number. program/pieces.cpp computes it from a start point and the table data/pieces/ (see there); 128 pieces are a
line of the table, 64 lines a file. data/pieces/stored.xz holds the few pieces whose way could not be followed."""
import sys, os, re, json, lzma, hashlib, subprocess, tempfile, shutil, threading
HERE = os.path.dirname(os.path.abspath(__file__)); HOME = os.path.dirname(HERE); DATA = os.path.join(HOME, 'data'); LISTS, PIECES = (os.path.join(DATA, x) for x in ('lists', 'pieces')); PER, LINES = 128, 64
LONG = re.compile(rb'0x[0-9a-f]{1000,}')
def place(out, module): return os.path.join(out, *module.split('.')) + '.lean'
def group(module):
    """the first three parts of the name, the third one only as far as the hundreds of its K number"""
    p = module.split('.'); g = '.'.join(p[:3]) if len(p) > 3 else '.'.join(p[:-1]); k = re.match(r'(\w+\.\w+\.\w*?K\d+?)\d\d(?!\d)', g); return k.group(1) if k else g
def sums():
    """module -> SHA-256 of the text as it is written here"""
    R = {}
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        for l in f: a = l.rstrip('\n').split('\t'); R[a[0]] = a[-1]
    return R
def tool():
    """the compiled program; built once for this user, put into its place in one step"""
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
    """the pieces with the numbers of the set `want`: number -> text (hexadecimal with 0x)"""
    R = {}; L = {}; B = {}
    if not prog: raise RuntimeError('a C++ compiler is needed (g++ or clang++)')
    for i in want: B.setdefault(i // PER, []).append(i % PER)
    for f in sorted({b // LINES for b in B}):
        with lzma.open(os.path.join(PIECES, '%03d.xz' % f), 'rt') as h:
            for k, l in enumerate(h):
                if f * LINES + k in B: L[f * LINES + k] = l.rstrip('\n')
    J = [(b, sorted(B[b])) for b in sorted(B)]; n = max(1, min(lanes, len(J))); left = []
    P = [(J[k::n], subprocess.Popen([prog, os.path.join(DATA, 'systems.txt'), os.path.join(DATA, 'starts.txt')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)) for k in range(n)]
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
# a piece is a chain of whole numbers, each as its length in bits (7 bits) and then 2 v or -2 v - 1: 70 numbers of the head, six centre polynomials (rows of pairs), 36 polynomials of the inverse
def number(b, p):
    i = p >> 3; m = (int.from_bytes(b[i:i + 2], 'little') >> (p & 7)) & 127; p += 7; i = p >> 3; z = (int.from_bytes(b[i:i + 18], 'little') >> (p & 7)) & ((1 << m) - 1); return (z >> 1 if z & 1 == 0 else -(z >> 1) - 1), p + m
def cut(x, u):
    """the piece on the edge u = 1 or -1 of its slab: the centre polynomials there, a slab of half width 2^-30 round the edge, everything else as it is"""
    if u == 0: return x
    n = int(x, 16); b = n.to_bytes((n.bit_length() + 7) // 8 + 40, 'little'); p = 0; o = []
    for _ in range(70): v, p = number(b, p); o.append(v)
    o[3] += u * o[4]; o[4] = 1 << 30
    for _ in range(6):
        k, p = number(b, p); R = []
        for _ in range(k):
            l, p = number(b, p); r = []
            for _ in range(2 * l): v, p = number(b, p); r.append(v)
            R.append(r)
        a = [0] * max((len(r) for r in R), default=0)
        for i, r in enumerate(R):
            for j, v in enumerate(r): a[j] += v if u == 1 or i % 2 == 0 else -v
        o.append(k)
        for i, r in enumerate(R): r = r if i else a; o.append(len(r) // 2); o += [v if i == 0 else 0 for v in r]
    m = q = 0
    for v in o: z = 2 * v if v >= 0 else -2 * v - 1; l = z.bit_length(); m |= (l | z << 7) << q; q += 7 + l
    return b'0x%x' % (m | n >> p << q)
def read_group(g, only=None):
    """N, S and the files of a group: (module, runs, text without its long numbers)"""
    p = os.path.join(LISTS, g + '.xz'); N, S, R = [], [], []
    if not os.path.exists(p): return N, S, R
    with lzma.open(p, 'rt', encoding='utf-8', newline='\n') as f:
        for l in f:
            k, _, r = l.rstrip('\n').partition(' ')
            if k == 'N': N = r.split()
            elif k == 'S': S = r.split()
            else:
                m, _, r = r.partition(' '); t = f.readline()
                if only is None or m in only: R.append((m, [(x[0], *map(int, x[2:].split(':'))) for x in r.split()], t))
    return N, S, R
def fill(N, r, t, P, Q):
    q = []
    for a in r:
        if a[0] == 'p': q += [P[i] for i in range(a[1], a[1] + a[2])]
        elif a[0] == 'n': q += [x.encode() for x in N[a[1]:a[1] + a[2]]]
        else: q += [cut(x, a[4]) for x in Q[a[1]][a[2]:a[2] + a[3]]]
    o = json.loads(t).encode().split(b'\x01')
    if len(o) != len(q) + 1: raise RuntimeError('the data do not fit together')
    return b''.join(x + y for x, y in zip(o, q + [b'']))
def lay(out, module, b):
    if hashlib.sha256(b).hexdigest() != WANT.get(module): return False
    p = place(out, module); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'wb') as f: f.write(b)
    os.replace(q, p); return True
def job(a):
    """one group: its texts below OUT (all, or those of the set ONLY); returns how many were written and what went wrong"""
    g, out, only, prog, lanes = a; good = 0; bad = []
    try:
        N, S, R = read_group(g, only); w = {i for m, r, t in R for x in r if x[0] == 'p' for i in range(x[1], x[1] + x[2])}; P = pieces(w, prog or tool(), lanes) if w else {}; Q = {}
        for k in sorted({x[1] for m, r, t in R for x in r if x[0] == 's'}):
            p = place(out, S[k])
            if not os.path.exists(p): raise RuntimeError('a text of another folder is not there (INPUTS.tsv): ' + p)
            Q[k] = LONG.findall(open(p, 'rb').read())
        for m, r, t in R:
            if lay(out, m, fill(N, r, t, P, Q)): good += 1
            else: bad.append('another sum: ' + m)
    except Exception as e: bad.append('%s: %s: %s' % (g, type(e).__name__, e))
    return good, bad
if __name__ == '__main__':
    if len(sys.argv) < 3: sys.exit(__doc__)
    if sys.argv[1] == 'needs':
        N, S, R = read_group(group(sys.argv[2]), {sys.argv[2]}); print('\n'.join(S[k] for k in sorted({x[1] for m, r, t in R for x in r if x[0] == 's'})) or 'nothing'); sys.exit(0)
    WANT = sums(); cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
    if sys.argv[1] not in ('all', 'many'):
        module, out = sys.argv[1:3]
        if module not in WANT: raise SystemExit('no such module: ' + module)
        good, bad = job((group(module), out, {module}, None, cpus))
        if not good: print('\n'.join(bad) or 'another sum: ' + module, file=sys.stderr); sys.exit(3)
        sys.exit(0)
    import multiprocessing as mp
    many = sys.argv[1] == 'many'; A = sys.argv[3:] if many else sys.argv[2:]; out = A[0]; n = int(A[1]) if len(A) > 1 else cpus; good = 0; bad = []; G = {}
    X = {l.strip() for l in open(sys.argv[2]) if l.strip()} if many else set(WANT); bad += ['no such module: ' + m for m in sorted(X - set(WANT))]; X &= set(WANT); prog = tool()
    for m in X: G.setdefault(group(m), set()).add(m)
    J = [(g, out, z, prog, 1) for g, z in sorted(G.items(), key=lambda x: -os.path.getsize(os.path.join(LISTS, x[0] + '.xz')))]
    with mp.get_context('fork').Pool(n) as pool:
        for g, b in pool.imap_unordered(job, J, chunksize=1): good += g; bad += b
    for b in bad[:20]: print(b, file=sys.stderr)
    print('%d of %d texts written, each with the sum of data/sums.tsv.xz' % (good, len(X))); sys.exit(0 if good == len(X) and not bad else 3)
