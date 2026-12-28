"""node_texts.py MODULE OUT              writes the Lean text of MODULE (RTKC..) below OUT
node_texts.py all OUT [PART PARTS]     every text of the table whose certificates are there

For each certificate of a file (one class of solutions over a box in three parameters, or two classes that lie close together) and for its sign partner a tree of small boxes is wanted, on whose leaves a rule on masses or sizes decides.
1. The numbers of the certificate are read out of its own Lean text, FLW494.KS.<name>.M<k>, or FLW494.K.. for two solutions, which another folder of this package writes: at OUT/FLW494/.., else below data/sources (there only for the samples).
2. Its polynomials are computed by whole-number arithmetic (certificates.py).
3. A search program (C++, engines/) covers the two sides, S and N, with boxes and prints one row a side; its settings are named in the table (SEARCH below).
4. writer/ prints the rows as definitions and theorems. Everything else of the text stands in data/frames.
A text is written only when the first 16 digits of its SHA-256 are those of the table."""
import sys, os, re, subprocess, hashlib, itertools, tarfile, tempfile, shutil, collections, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/writer')
DATA = os.path.join(HERE, '..', 'data')
ALL = 'lean=1 uni=0 uk=0 tube=7 pp=1 yown=1 sw=1 dep=60 verb=2 '; BASE = ALL + 'bud=3000 pdep=12 pbud=200000 dep=24 siz=1'; FLOOR = ' spv=0 rsv=.003 top=.97'; WIDE = FLOOR + ' siz=0 hl=1 prz=.3'; SHARP = ' spv=1 rsv=.003 top=.97 siz=0 hl=1 prz=.3'; LONG = ' bud=30000 pdep=18 pbud=1500000 dep=32'
SEARCH = {'7': ('rtk7', ''), '7s': ('rtk7', ' spv=0'), '14': ('rtk14', FLOOR), '15': ('rtk15', FLOOR), '15d': ('rtk15', FLOOR + LONG), '22': ('rtk22', WIDE + ' pj=0'), '22j': ('rtk22', WIDE + ' pj=1'), '22d': ('rtk22', WIDE + LONG + ' pj=0'), '22dj': ('rtk22', WIDE + LONG + ' pj=1'), '22e': ('rtk22', WIDE + LONG + ' dep=40 pj=0'),
          '22p': ('rtk22', SHARP + ' pj=0'), '22pj': ('rtk22', SHARP + ' pj=1'), '22pd': ('rtk22', SHARP + LONG + ' pj=0'), '22pdj': ('rtk22', SHARP + LONG + ' pj=1')}
PAIR = {'10': ('rtk10', 'bud=3000 pbud=150000 dep=24 siz=1 drop=1'), '15': ('rtk15', 'bud=3000 pbud=150000 dep=24 siz=1 drop=1' + FLOOR), '15p': ('rtk15', 'bud=3000 pdep=12 pbud=200000 dep=24 siz=1 drop=1' + FLOOR),
        '22': ('rtk22', 'bud=3000 dep=24' + FLOOR + ' siz=0 hl=1 pj=0 prz=.3 pbud=150000 drop=1')}
MOREP = {'0': ['15', '10', '15p'], 'n': ['15', '15p'], 'w': ['22']}
MORE = {'0': ['7', '7s', '15', '22', '15d'], 'n': ['14', '15', '15d'], 'w': ['22', '15', '15d', '22p', '22j', '22d', '22dj', '22pj', '22pd', '22pdj', '22e', '14', '7', '7s']}


class Missing(Exception): pass


def source(m, out):
    r = m.replace('.', '/') + '.lean'
    for p in (os.path.join(out, r), os.path.join(DATA, 'sources', r)):
        if os.path.exists(p): return open(p).read()
    raise Missing('the text %s is wanted at %s: another folder of this package writes it' % (m, os.path.join(out, r)))


def engine(name, out):
    """builds a search program once. engines/asm.tar.xz holds the assembler text that g++ 15.2.0 made of engines/<name> with the options of engines.tsv, and engines/fixed_digits.c
    the library functions whose last digits hang on the version of the libraries: so every version of gcc gives the digits of our files"""
    d = os.environ.get('NODE_ENGINES') or os.path.join(out, '.engines'); exe = os.path.join(d, name)
    if not os.path.exists(exe):
        os.makedirs(d, exist_ok=True); src = HERE + '/engines'; t = exe + '.%d' % os.getpid()
        with tarfile.open(src + '/asm.tar.xz') as a, open(t + '.s', 'wb') as f: shutil.copyfileobj(a.extractfile(name + '.s'), f)
        for c in (['gcc', '-O2', '-march=x86-64-v3', '-ffp-contract=off', '-c', '-o', t + '.o', src + '/fixed_digits.c'], ['g++', '-fopenmp', '-o', t, t + '.s', t + '.o', '-lm']):
            r = subprocess.run(c, stderr=subprocess.PIPE, text=True)
            if r.returncode: sys.exit('the search program %s was not built:\n%s' % (name, r.stderr[-2000:]))
        os.replace(t, exe); os.remove(t + '.s'); os.remove(t + '.o')
    return exe


def rows(name, cls, c, P, how, out, wd, cell=None):
    """the rows of the sides that are closed; cell: the box of a certificate of two solutions, six whole numbers, and whether the zones of the folds count"""
    e, o = (PAIR if cell else SEARCH)[how]; r0 = [str(v) for v in c['pc'][:3] + c['h'][:3]] + ['-1'] * 3 + ['1'] * 3
    for u in P: r0 += [str(v) for v in u[0] + u[1]] + [str(u[2]), str(u[3])]
    if cell:
        o = (ALL + o).split() + (['zonef=' + DATA + '/zones.txt'] if cell[1] else []) + ['cellf=' + wd + '/cell']; lines = ['%s %s %s 11 0 %d %s' % (name, s, cls, g, ' '.join(r0)) for s in 'SN' for g in (0, 1)]
        with open(wd + '/cell', 'w') as f: f.write('%s %s\n' % (name, cell[0]))
    else:
        o = (BASE + o).split(); m = max(0, round(-math.log2(abs(complex(P[1][0][0], P[1][1][0])) / 2. ** 64))); lines = ['%s %s %s 6 %d 0 %s' % (name, s, cls, m, ' '.join(r0)) for s in 'SN']
    with open(wd + '/in', 'w') as f: f.write('\n'.join(lines) + '\n')
    open(wd + '/none', 'w').close(); open(wd + '/out', 'w').close()
    r = subprocess.run(['bash', '-c', 'ulimit -s unlimited 2>/dev/null || ulimit -s 1000000; exec "$0" "$@"', engine(e, out), DATA + '/charts.txt', wd + '/none', wd + '/out', 'cert=' + wd + '/in'] + o,
                       env=dict(os.environ, OMP_NUM_THREADS='1', OMP_STACKSIZE='256M'), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, errors='replace')
    if r.returncode and not os.path.getsize(wd + '/out'): sys.exit('the search program %s did not run (code %d): %s' % (e, r.returncode, r.stderr[-1000:].strip()))
    R = {}
    for l in open(wd + '/out', encoding='latin-1'):
        w = l.rstrip('\n').split('\t')
        if w[2] not in R and int(w[4]) > 0: R[w[2]] = w
    return R


NAMED = {'c1023': '302231454903657293676544 1197119903407455061671936 1171146887751672012996608 453347182355485940514816 1208925819614629174706176 1208925819614629174706176',
         'c1031': '453347182355485940514816 1197119903407455061671936 1171146887751672012996608 571738385820553842786304 1208925819614629174706176 1208925819614629174706176'}


def bodies(l, note, out, wd, V, Z):
    """a line `@@ <certificate> <class> <label> <search> <boxes a theorem>` of a frame, or `@@2 .. <box of the cell>` for two solutions -> polynomials and trees of the certificate, for every search
    (or two, one for each side) that gives the counts of the rules and the estimate that stand in the comment above it (note), the one of the table first"""
    w = l.split(); two = w[0] == '@@2'; name, cls, i, how, most = w[1:6]; f, k = name.rsplit('.', 1); src = 'FLW494.' + f; c = Z.cert(source(src, out), int(k)); P = Z.polys(c, 11 if two else 6); W = V.GC; I = W.I; seen = set(); ar = os.environ.get('AR') or '0'
    X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; q = '%s.c%s' % (src, k); cell = None
    if two:
        b = w[6]; cell = (NAMED[b], True) if b in NAMED else (b.replace(',', ' '), False)
        C, L = ('WDL1.F.CB.%s.C' % b, 'KL2.fold%s' % cls) if b in NAMED else ('(WDL1.mkBoxW %s)' % ' '.join('(%s)' % v for v in b.split(',')), '([] : List KL2.DB)')
    p = 'noncomputable def p%s : List KL2.CP := [%s]' % (i, ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, s) for a, b, r, s in P))
    more = [x for x in (MOREP if two else MORE)[ar] if x not in how.split('+')]; order = how.split('+') + more; T = {}
    def block(h, k):          # the text of the certificate from the row of side S by the search h and that of side N by the search k, None when the counts are others
        for x in (h, k):
            if x not in T: T[x] = rows(name, cls, c, P, x, out, wd, cell)
        if 'S' not in T[h] or 'N' not in T[k]: return None
        R = {'S': T[h]['S'], 'N': T[k]['N']}; cnt = collections.Counter()
        try: tx = [V.dtree(R[s][-1].split(), cnt) if two else W.ctree(R[s][-1].split(), cnt, int(most)) for s in 'SN']
        except (W.RU.Unread, AssertionError): return None
        K = sum(float(x[2:]) for s in 'SN' for x in R[s] if x.startswith('K='))
        if note != '/-! certificate %s: %s; estimate %.0f s -/' % (name, ' '.join('%s %d' % x for x in sorted(cnt.items())), K): return None
        return '\n'.join([p] + [x for u, s in zip(tx, 'SN') for x in (V.side(u, i, s, X, q, C, L, float(most)) if two else W.side(u, i, s, X, q))[0]])
    one = [(how.split('+')[0], how.split('+')[-1])]          # a name like 22+22j: side S by the first, side N by the second
    for h, k in one + [(x, x) for x in order if (x, x) not in one] + [(x, y) for x in order for y in order if x != y and (x, y) not in one]:
        t = block(h, k)
        if t is not None and t not in seen: seen.add(t); yield h if h == k else h + '+' + k, t


def text(x, want, out, V, Z):
    """the text of a frame with the checksum want, and the searches that gave it; first the searches of the table, then, if the checksum is another one, all that fit"""
    wd = tempfile.mkdtemp(prefix='node.'); L = x.split('\n'); J = [j for j, l in enumerate(L) if l.startswith('@@')]
    try:
        G = {j: bodies(L[j], L[j - 1], out, wd, V, Z) for j in J}; H = {j: [next(G[j], None)] for j in J}
        if any(H[j][0] is None for j in J): raise RuntimeError('no search gave the counts of a certificate')
        def full(ch):
            d = dict(zip(J, ch)); return '\n'.join(d[j][1] if j in d else l for j, l in enumerate(L))
        for more in (0, 1):
            if more: H = {j: H[j] + list(G[j]) for j in J}
            for ch in itertools.islice(itertools.product(*(H[j] for j in J)), 4096):
                t = full(ch)
                if hashlib.sha256(t.encode()).hexdigest()[:16] == want: return t, [c[0] for c in ch]
        raise RuntimeError('another checksum, not written')
    finally: shutil.rmtree(wd, ignore_errors=True)


def frames(want=None):
    """(module, form of the rules, 16 digits, frame) of the table, or of one module"""
    B = sorted(os.listdir(DATA + '/frames'))
    if want:
        B = [l.split('\t')[1].strip() for l in open(DATA + '/blocks.tsv') if l.split('\t')[0] <= want]; assert B, want; B = B[-1:]
    for b in B:
        t = subprocess.run(['zstd', '-dcq', '--long=27', DATA + '/frames/' + b], capture_output=True, check=True).stdout.decode()
        for r in t.split('\n@@@ ')[1:]:
            h, x = r.split('\n', 1); m, ar, s = h.split()
            if want is None or m == want: yield m, ar, s, x


def main():
    out = os.path.abspath(sys.argv[2]); one = sys.argv[1] != 'all'; part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    if 'AR' not in os.environ:          # the writer takes the form of the rules from the environment when it is loaded: one process for each form
        kinds = {ar for m, ar, s, x in frames(sys.argv[1])} if one else ['0', 'n', 'w']
        if not kinds: sys.exit('not in the table: ' + sys.argv[1])
        sys.exit(max(subprocess.run([sys.executable] + sys.argv, env=dict(os.environ, AR='' if a == '0' else a)).returncode for a in kinds))
    import gen_kp_v4 as V, certificates as Z
    n = miss = bad = 0
    for k, (m, ar, s, x) in enumerate(frames(sys.argv[1] if one else None)):
        if k % parts != part or ar != (os.environ['AR'] or '0'): continue
        try: t, how = text(x, s, out, V, Z)
        except Missing as e:
            if one: sys.exit(str(e))
            miss += 1; continue
        except RuntimeError as e: print(m, e, file=sys.stderr, flush=True); bad += 1; continue
        if os.environ.get('NODE_LOG'): open(os.environ['NODE_LOG'], 'a').write('%s\t%s\t%s\n' % (m, hashlib.sha256(t.encode()).hexdigest(), ' '.join(how)))
        f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); g = f + '.part%d' % os.getpid()
        with open(g, 'w') as h: h.write(t)
        os.replace(g, f); n += 1
    print('texts written', n, 'without their certificates', miss, 'not right', bad); sys.exit(1 if bad or one and not n else 0)


if __name__ == '__main__': main()
