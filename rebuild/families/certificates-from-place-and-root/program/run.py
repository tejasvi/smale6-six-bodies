"""run.py NAME OUT: writes the Lean text of a file of the packages C1T (certificates) and C1L (their joining records) into OUT; for the name of a set (C1T.KZAx, C1L.KZAx) all its files (WORKERS=8: with eight processes).

A record (data/records-*.zip) holds the place of a certificate (centre and half widths of the three parameters), its solution at the centre, the radii, and the tree of boxes with the
numbers of its leaves. The long numbers of the text, the polynomial centre X and the inverse Y, follow from place and solution by the Newton steps in program/newton, in whole numbers.
Then program/printer writes the text. One module at a time is printed; its number in the set is put in afterwards."""
import sys, os, re, json, zlib, glob, itertools, zipfile, threading, subprocess, tempfile, shutil, multiprocessing
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'; sys.dont_write_bytecode = True; sys.path[:0] = [H + '/newton']
KEYS = ('uid', 'br', 'swap', 'type', 'prog', 'task', 'pc', 'h', 'sx', 'sy', 'ty', 'rR', 'rI', 'B', 'form', 'pieces')
def fast():
    """the products of the Newton steps compiled, when there is a C compiler (or a compiled tmfast_core_v2.so beside the source); the same whole numbers without it, some hundred times slower"""
    N = H + '/newton/'; so = 'tmfast_core_v2.so'; w = None
    try:
        if not os.path.exists(N + so):
            cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang'); w = tempfile.mkdtemp()
            for f in ('tmfast_v2.py', 'tmfast_v2.c'): shutil.copy(N + f, w)
            if not cc or subprocess.run([cc, '-O3', '-shared', '-fPIC', '-o', w + '/' + so, w + '/tmfast_v2.c'], stderr=subprocess.DEVNULL).returncode: return
            sys.path.insert(0, w)
        import tmfast_v2; tmfast_v2.on(T)
    except OSError: pass
    finally:
        if w: shutil.rmtree(w, ignore_errors=True)
def start():
    global T, CC, GR, mp, Ks, ES, PR, HEAD
    import mixtm4_twin_v1 as T, mixcore_twin_v4 as CC, gch_rows_v2 as GR, mpmath as mp
    fast(); Ks = [T.mk_kit(g, 64, 192) for g in range(10)]; ES = {d: sorted(T.pexp(Ks[d].L, t) for t in T.monos(d)) for d in (3, 6)}; PR = json.load(open(D + 'programs.json')); HEAD = json.load(open(D + 'heads.json'))
def portion(name):
    """the lines of the portion that holds the set `name`: a packed member of one of the files data/records-*.zip"""
    e = '%sexample-%s.jsonl.zst' % (D, name)                 # the set KZAx alone, for a first try without the large tables
    if os.path.exists(e): return subprocess.Popen(['zstd', '-dcq', e], stdout=subprocess.PIPE)
    m = '%02d.jsonl.zst' % (zlib.crc32(name.encode()) % 64); p = subprocess.Popen(['zstd', '-dcq', '--long=27'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    for f in sorted(glob.glob(D + 'records-*.zip')):
        z = zipfile.ZipFile(f)
        if m in z.namelist(): break
    else: sys.exit('the tables data/records-*.zip are not all there (DATA.tsv)')
    def feed():
        try: shutil.copyfileobj(z.open(m), p.stdin, 1 << 20); p.stdin.close()
        except OSError: pass                                  # the reader has what it wants
    threading.Thread(target=feed, daemon=True).start(); return p
def records(name, wanted=None):
    """the records of set `name`, one after the other: those with the numbers `wanted`, or all"""
    p = portion(name); k = b'["%s",' % name.encode(); n = 0
    for l in p.stdout:
        if l.startswith(k) and (wanted is None or int(l[len(k):].split(b',', 1)[0]) in wanted):
            yield record(l); n += 1
            if wanted is not None and n == len(wanted): break
    p.kill(); p.wait()
def record(l): a = json.loads(l); return dict(set=a[0], n=a[1], of=a[2], gm=a[3], parts=a[4], certs=[cert(r) for r in a[5]], own=a[6] if len(a) > 6 else None, tb=a[7] if len(a) > 7 else None)
def cert(r):
    d = dict(zip(KEYS, r)); m = re.match(r'C1([ABCD]\d?)([pm]?)(\d*)$|([ABCD]\d?)([pm]?)$', d['prog']); k, s, j = (m[1], m[2], m[3]) if m[1] else (m[4], m[5], ''); d['kind'], d['sg'], d['k'] = k, {'p': 1, 'm': -1, '': 1}[s], int(j) if d['type'] == 'pair' else None; return d
def pack(K, t, sh, v):
    d = K.L.D; w = v + T.oin(K); r = 0; h = (1 << sh) >> 1; o = 1 << (t - 1)
    for i, e in enumerate(ES[d]):
        c = ((((w >> (192 * e)) & ((1 << 192) - 1)) - (1 << 191) + h) >> sh) + o; assert 0 <= c < 1 << t; r |= c << (t * i)
    return '%x' % r
def numbers(d):
    """X and Y: the solution at the centre once more with 50 digits, the inverse of the derivative there, then the Newton steps in whole numbers"""
    p = PR[d['prog']]; prog, out, nu = [tuple(x) for x in p['prog']], p['out'], p['nu']; assert nu == len(d['B']); mp.mp.dps = 50; S = mp.mpf(1 << 64); C = mp.mpc; P = [C(mp.mpf(v) / S) for v in d['pc']]; x0 = [(b[0], b[1]) for b in d['B']]; U = [C(mp.mpf(a) / S, mp.mpf(b) / S) for a, b in x0]
    for _ in range(6):
        RR, GG = GR.run(prog, P + U, der=range(3, 3 + nu)); A = mp.matrix(nu, nu); b = mp.matrix(nu, 1)
        for i in range(nu):
            m = max(abs(x) for x in GG[out[i]]); b[i] = -RR[out[i]] / m
            for j in range(nu): A[i, j] = GG[out[i]][j] / m
        dl = mp.lu_solve(A, b); U = [x + y for x, y in zip(U, dl)]
        if max(abs(x) / (abs(y) + mp.mpf(10) ** -3) for x, y in zip(dl, U)) < mp.mpf(10) ** -30: break
    M = mp.matrix(nu, nu)
    for i in range(nu):
        for j in range(nu): M[i, j] = C(GG[out[i]][j])
    V = M ** -1; rd = lambda x: int(mp.nint(x * S)); y0 = [[(rd(mp.re(V[i, j])), rd(mp.im(V[i, j]))) for j in range(nu)] for i in range(nu)]; X, Y = CC.newton(Ks, 3, nu, 6, 3, d['pc'], d['h'], x0, y0, prog, out)
    return [[pack(Ks[6], 72, d['sx'], a[0].v), pack(Ks[6], 72, d['sx'], a[1].v)] for a in X], [[[pack(Ks[3], d['ty'], d['sy'], a[0].v), pack(Ks[3], d['ty'], d['sy'], a[1].v)] for a in r] for r in Y]
def lines(certs, w, long, others=()):
    """the two input files of the printer: certificates, and trees; others: certificates of which only the trees are needed"""
    S, Q = open(w + '/S', 'w'), open(w + '/K', 'w')
    for d in others: Q.write(json.dumps(dict(uid=d['uid'], nopen=0, pieces=d['pieces'])) + '\n')
    for d in certs:
        X, Y = numbers(d) if long else ([], []); e = dict(uid=d['uid'], br=d['br'], type=d['type'], kind=d['kind'], sg=d['sg'], k=d['k'], prog=d['prog'], nu=len(d['B']), swap=d['swap'], task=d['task'], cfg=[6, 3, 9, 6], pc=d['pc'], h=d['h'], rR=d['rR'], rI=d['rI'], sx=d['sx'], sy=d['sy'], ty=d['ty'], X=X, Y=Y, B=d['B'], ok=True)
        S.write(json.dumps(e) + '\n'); Q.write(json.dumps(dict(uid=d['uid'], nopen=0, pieces=d['pieces'])) + '\n')
    S.close(); Q.close()
def printer(tier, name, per, w, more, env):
    r = subprocess.run([sys.executable, '-B', H + '/printer/c1emit/emit_c1_v21.py', tier, w + '/o', name, per, w + '/S', w + '/K', w + '/TB'] + more, env=dict(os.environ, **env), capture_output=True, text=True); assert r.returncode == 0, r.stderr[-800:]
def certificates(m, tmp=None):
    """all texts of one record: the module and, where its tree is large, the parts of it"""
    w = tempfile.mkdtemp(dir=tmp); lines(m['certs'], w, True); names = [l.strip() for l in open(D + 'boxnames.txt')] if m['tb'] is None else m['tb']; open(w + '/TB', 'w').write(''.join('Q12R.TB.%s\n' % x for x in names))
    printer('T', m['set'], '1000', w, [], dict(GM=str(m['gm']), Y2='0' if any(d['form'] == 'LH' for d in m['certs']) else '1', UPART=str({0: 1000000, 1: 25}.get(m['parts'], m['parts'])))); R = {}; q = re.escape(m['set']); d = '%s/o/C1T/%s' % (w, m['set'])
    for f in os.listdir(d):
        s = open(d + '/' + f, encoding='utf-8').read().replace('module 0 of 1:', 'module %d of %d:' % (m['n'], m['of'])); s = re.sub(r'\bC1T\.%s\.M0\b' % q, 'C1T.%s.M%d' % (m['set'], m['n']), s); s = re.sub(r'\bC1T\.%s\.P0_' % q, 'C1T.%s.P%d_' % (m['set'], m['n']), s)
        if m['set'] in HEAD: a = 'emit_c1_v10.py (ziLink1b)'; assert a in s; s = s.replace(a, HEAD[m['set']], 1)
        R['C1T.%s.%s' % (m['set'], re.sub(r'^M0$', 'M%d' % m['n'], re.sub(r'^P0_', 'P%d_' % m['n'], f[:-5])))] = s
    shutil.rmtree(w); return R
def joining(j, tmp=None):
    """the text of a joining file; j: name of the set, branch, number, version, first two-scale version, certificates (number, number of their file, its set when it is another one), version in the first comment, one more import line if there is one"""
    name, br, k, gm, y1, U, v, *more = j; U = [(u[0], u[1], u[2] if len(u) > 2 else name) for u in U]; C = {}
    for q in {s for _, _, s in U}: C.update(((d['uid'], m['n'], q), d) for m in records(q, {n for _, n, s in U if s == q}) for d in m['certs'])      # a number can stand in two files
    w = tempfile.mkdtemp(dir=tmp); X = [u for u in C if u not in set(U)]; lines([C[u] for u in U], w, False, [C[u] for u in X]); open(w + '/TB', 'w').write('')      # X: the other certificates of these files; one of an older kind changes the lines of the whole file
    open(w + '/M', 'w').write(''.join('%d\t%s\tC1T.%s.M%d\t0\n' % (u, C[u, n, s]['br'], s, n) for u, n, s in X + U)); open(w + '/A', 'w').write(''.join('C1T.%s.M%d\n' % x for x in {(s, n) for _, n, s in U}))
    printer('L', name, '100000', w, [w + '/M', w + '/A'], dict(GM=str(gm), Y2='0' if y1 else '1')); d = w + '/o/C1L/' + name; f, = os.listdir(d); s = open(d + '/' + f, encoding='utf-8').read(); b = f[:-7]; shutil.rmtree(w)
    return ''.join(x + '\n' for x in more) + s.replace('C1L.%s.%s_0' % (name, b), 'C1L.%s.%s_%d' % (name, b, k)).replace('without hypothesis, part 0 -/', 'without hypothesis, part %d -/' % k).replace('emit_c1_v10.py', 'emit_c1_v%d.py' % v, 1)
def write(X, OUT):
    for n, s in X.items():
        p = OUT + '/' + n.replace('.', '/') + '.lean'; q = '%s.part%d' % (p, os.getpid()); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(q, 'w', encoding='utf-8') as h: h.write(s)
        os.replace(q, p)
    return len(X)
def one(m): return write(certificates(m), OUT)
def main():
    a = M.split('.')
    start()
    if a[0] == 'C1T' and len(a) == 3: k = sum(map(one, records(a[1], {int(re.match(r'[MP](\d+)', a[2])[1])})))
    elif a[0] == 'C1T':
        w = int(os.environ.get('WORKERS', '1')); R = records(a[1]); k = 0
        with multiprocessing.get_context('fork').Pool(w) as P:
            while b := list(itertools.islice(R, 16 * w)): k += sum(P.map(one, b, 1))
    else:
        k = 0; p = subprocess.Popen(['zstd', '-dcq', '--long=27', D + 'joins.jsonl.zst'], stdout=subprocess.PIPE, text=True); J = [json.loads(l) for l in p.stdout if l.startswith('["%s%s' % (M, '",' if len(a) == 3 else '.'))]; p.wait()
        for j in J: k += write({j[0]: joining(j[1:])}, OUT)
    if not k: sys.exit('no record for ' + M)
if __name__ == '__main__': M, OUT = sys.argv[1:3]; main()
