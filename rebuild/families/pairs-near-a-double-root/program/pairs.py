#!/usr/bin/env python3
"""pairs.py MODULE OUT [PROCESSES]         writes all Lean files of the pair of roots that MODULE belongs to, as OUT/A/B.lean
pairs.py --check LIST [PAIRS] [PROCESSES] [SUMS]     LIST = file with names of pairs (HCRF.A0001 ..) or the beginning of names (HCRF.A) or "all": every pair is written in a temporary place and compared
                                              with texts.sha256.tsv.zst; PAIRS pairs at a time, PROCESSES searches at a time for each; SUMS = file that gets the SHA-256 of every text as it was written
pairs.py --many NAMES OUT [JOBS]          NAMES = file with names of modules: every pair they belong to is written once, JOBS searches at a time in all

One pair is one record in data/: the box, the pieces into which it was cut, and for every piece the setting of the search that found its certificate. The search engine (engines/, C++; built once, in a folder for temporary files or in $PAIRS_BIN) is run again for every
piece with that setting; it counts steps, not time, and gives the same certificate each time. A print program (print/) turns the certificates into Lean text."""
import sys, os, re, json, subprocess, tempfile, shutil, hashlib, resource, time, fcntl, threading
sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); ENG = os.path.join(HERE, 'engines'); BIN = os.environ.get('PAIRS_BIN', os.path.join(tempfile.gettempdir(), 'pair-engines-%d' % os.getuid())); PRINT = os.path.join(HERE, 'print'); ONE = 1 << 80
sys.path.insert(0, PRINT); import tail_step
NAME = re.compile(r'([A-Z]+)\.([A-Z]+(?:\d(?=\d{4}(?!\d)))?)(\d{4})(?!\d)')          # name space, group, number

# ---- settings of the engines
PAIR = 'lean=1 uni=0 uk=0 tube=7 pp=1 yown=1 sw=1 dep=60 verb=2 bud=3000 pdep=12 dep=34 spv=1 rsv=.003 top=.97 siz=0 hl=1 pj=0'.split()          # both roots of the pair together
FULL = 'lean=1 uni=0 uk=0 tube=7 pp=1 yown=1 sw=1 dep=60 verb=2 bud=3000 pdep=12 spv=1 rsv=.03 top=.97 siz=1 pj=0 aff=3 hv=1 hvp=20 lvp=1 gv=2 mgn=1.1 mrk=1'.split()          # the same with the full end test on every leaf
ROOT = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 top=.97 dep=60 aff=3 verb=2 siz=1 rdep=16 hv=1 hvp=20 crat=.4 spv=1 gv=2 lvp=1 mrk=1 mir=1'.split()          # one root alone
PASS = {'a': [('.03', '1.1', 20000)], 'b': [('.012', '1.06', 20000)], 's': [('.03', '1.1', 4000), ('.012', '1.06', 4000)], 'p': [('.03', '1.1', 6000), ('.012', '1.06', 20000), ('.03', '1.1', 20000)]}          # reserve, margin, steps
CELL = {'WDL1.F.CB.c1023.C': '302231454903657293676544 1197119903407455061671936 1171146887751672012996608 453347182355485940514816 1208925819614629174706176 1208925819614629174706176',
        'WDL1.F.CB.c1031.C': '453347182355485940514816 1197119903407455061671936 1171146887751672012996608 571738385820553842786304 1208925819614629174706176 1208925819614629174706176'}          # two regions have a name; the print programs know them by the first number
def pair_setting(code):
    """f312: engine rtk22f, 3 levels of new certificates, weight 12; r at the end: reserve .02; d: boxes outside the region of the pair are dropped (the two regions with a name also leave out the zones of engines/zones.txt: class, then the lower and upper ends in three coordinates). I6: engine rtkpmI (full end test), 6 levels; x: the other depth."""
    m = re.fullmatch(r'([a-z])(\d)(2|12|5)(r?)(d?)', code)
    if m: return 'rtk22' + m[1], ['rsv=.02' if m[4] and x.startswith('rsv=') else x for x in PAIR], dict(ZAQ=m[3], ZB='3000', ZQ='2' if m[3] == '2' else '3', NLV=m[2]), bool(m[5]), False
    m = re.fullmatch(r'([A-Z])(\d)(x?)(d?)', code); return 'rtkpm' + m[1], FULL + ['dep=%d' % ((48 if m[2] == '6' else 34) if not m[3] else (34 if m[2] == '6' else 48))], dict(ZAQ='12', ZB='3000', ZQ='3', NLV=m[2]), bool(m[4]), True
def engine(name):
    p = os.path.join(BIN, name)
    if not os.path.exists(p):
        os.makedirs(BIN, exist_ok=True)
        with open(os.path.join(BIN, '.lock'), 'w') as k:          # one build at a time
            fcntl.flock(k, fcntl.LOCK_EX)
            if not os.path.exists(p): subprocess.run(['bash', os.path.join(ENG, 'build.sh'), name, BIN], check=True, stdout=sys.stderr)
    return p
def stack(): h = resource.getrlimit(resource.RLIMIT_STACK)[1]; resource.setrlimit(resource.RLIMIT_STACK, (h, h))          # deep recursion

# ---- one pair
class Pair:
    def __init__(s, r): s.r = r; s.n = r['n']; s.parts = r.get('parts'); s.t0 = s.n.startswith('W0AB'); s.rows = isinstance(r['cell'], list)
    def key(s, i): return '%s~%d' % (s.n, i) if s.parts else s.n
    def boxes(s, kind): return [(i, sd, x) for i in range(len(s.parts) if s.parts else 1) for sd in 'SN' for x in s.r['S'][('%d%s' % (i, sd)) if s.parts else sd] if x['k'] == kind]
    def pair_line(s, i, sd, x):          # position, half widths, box, polynomials
        r = s.r
        if s.parts: p = s.parts[i]; a, z = p['pc2'] + p['h2'], ' '.join(str(v) for q in p['cp'] for v in q[0] + q[1] + [q[2], q[3]])
        else: a, z = r['pc'] + r['h'], r['cert']
        return ' '.join(['%s@%d' % (s.key(i), x['id']), sd, r['cls'], '11', '0', '0'] + [str(v) for v in a] + ['%.17g' % (v / ONE) for v in x['lo'] + x['hi']] + [z]) + '\n'
    def root_line(s, i, sd, x, c): t = x['t']; return ' '.join(['%s#%s%d%s' % (s.key(i), sd, x['id'], c), sd, s.r['cls'], '6', '0', '0'] + [str(v) for v in t['pc2'] + t['h2']] + ['-1', '-1', '-1', '1', '1', '1'] + [str(v) for a, b, q in t['r']['AB'.index(c)]['cp'] for v in a + b + [q, q]]) + '\n'
def search(D, e, opt, env, name, line, steps):
    f = os.path.join(D, name); open(f, 'w').write(line); E = dict(os.environ, OMP_NUM_THREADS='1', OMP_STACKSIZE='256M', KF1=ENG + '/m1k0.fcx', KF3=ENG + '/m3k0.fcx', NCR='.05', NMG='.5', ZE='1000', NOUT=f + '.nc', **env)
    q = subprocess.run([engine(e), ENG + '/k_charts.txt', os.devnull, f + '.tsv', 'cert=' + f] + opt + ['pbud=%d' % steps], env=E, cwd=D, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, preexec_fn=stack)
    if q.returncode or not os.path.exists(f + '.tsv'): raise SystemExit('the engine %s ended with a fault (code %s) at %s' % (e, q.returncode, name))
    return f
def one_pair_box(a):
    P, D, (i, sd, x), code = a; e, opt, env, drop, full = pair_setting(code); f = search(D, e, opt + (['drop=1', 'cellf=' + D + '/cells.txt'] + ([] if P.rows else ['zonef=' + ENG + '/zones.txt']) if drop else []), env, 'g%d%s%d' % (i, sd, x['id']), P.pair_line(i, sd, x), 200000)
    w = open(f + '.tsv').read().split('\t', 5)
    if int(w[4]) <= 0: raise SystemExit('box %d%s%d stays open with the setting %s' % (i, sd, x['id'], code))
    return f, full
def one_root(a):
    P, D, (i, sd, x), c, code = a
    for rsv, mgn, steps in PASS[code[1]]:
        f = search(D, 'rtkpm' + code[0], ROOT + ['rsv=' + rsv, 'mgn=' + mgn], dict(AB1='1'), 't%d%s%d%s' % (i, sd, x['id'], c), P.root_line(i, sd, x, c), steps)
        if open(f + '.tsv').read().split('\t', 5)[4] == 'closed': return f
    raise SystemExit('root %d%s%d%s stays open with the setting %s' % (i, sd, x['id'], c, code))
def join(D, name, files, end):
    with open(os.path.join(D, name), 'w') as o:
        for f in files:
            if os.path.exists(f + end): o.write(open(f + end).read()); os.unlink(f + end)          # large pairs hold gigabytes here
def index(f):          # byte offset, name and side of every line
    p = 0
    with open(f, 'rb') as h, open(f + '.idx', 'wb') as o:
        for l in h: w = l.split(b'\t', 2); o.write(b'%d:%s\t%s\n' % (p, w[0], w[1])); p += len(l)
def make(rec, out, procs):
    """all files of one pair -> {module: path}"""
    P = Pair(rec['R']); r = P.r; ns, pre, num = NAME.fullmatch(rec['base']).groups(); D = tempfile.mkdtemp(prefix='pair_'); W = lambda f, t: open(os.path.join(D, f), 'w').write(t)
    try:
        W('cells.txt', P.n + (' x' if P.t0 else ' ' + ' '.join(map(str, r['cell'])) if P.rows else ' ' + CELL[r['cell']]) + '\n'); G, T = P.boxes('G'), P.boxes('T'); g, t = rec['g'], rec['t']; assert len(g) == len(G) and len(t) == 2 * len(T)
        with ThreadPoolExecutor(procs) as ex: A = [ex.submit(one_pair_box, (P, D, b, c)) for b, c in zip(G, g)]; B = [ex.submit(one_root, (P, D, b, c, t[2 * j + 'AB'.index(c)])) for j, b in enumerate(T) for c in 'AB']; A = [a.result() for a in A]; B = [b.result() for b in B]
        gt = []
        for name, full in (('g', False), ('m.gm', True)):
            L = [f for f, q in A if q == full]
            if L: join(D, name + '.tsv', L, '.tsv'); join(D, name + '.nc', L, '.nc'); index(os.path.join(D, name + '.nc')); gt.append(name + '.tsv')
        join(D, 'x.rows', B, '.tsv'); gt = ','.join(gt) or 'nil'; gn = gt.replace('.tsv', '.nc'); m, k = P.n.rsplit('.', 1); W('map', 'x\t-\tcertSet\t%s\t%s\t%s\t%s\t%s\t%s\tx\n' % (*r['kit'], m, k))
        W('st.json', json.dumps({P.key(i): dict(cls=r['cls'], n=99999, **{sd: [dict(x, st='ok', d=0, K=1.) for x in r['S'][('%d%s' % (i, sd)) if P.parts else sd]] for sd in 'SN'}) for i in range(len(P.parts) if P.parts else 1)}))
        if P.parts: W('sp.json', json.dumps({P.n: dict(cls=r['cls'], pc=r.get('pc', [0] * 3), h=r.get('h', [0] * 3), p6=r['p6'], parts=P.parts)})); W('c.txt', '')
        else: l = ' '.join([P.n, 'S', r['cls'], '11', '0', '0'] + [str(v) for v in r['pc'] + r['h']] + ['-1', '-1', '-1', '1', '1', '1', r['cert']]) + '\n'; W('c.txt', l + l.replace(' S ', ' N ', 1))
        prog, *opt = rec['print'].split(); prog = os.path.basename(prog)
        if prog.startswith('gen_kz'):
            for e, f in (('tsv', gt), ('nc', gn)): W('y.' + e, open(os.path.join(D, f.split(',')[0])).read().replace('@0\t', '\t'))
            a = ['map', 'c.txt', 'cells.txt', 'y.tsv', 'y.nc', 'o', pre]
        else: a = (['sp.json'] if prog.startswith('gen_sub') else []) + ['st.json', 'x.rows', gt, gn, 'c.txt', 'map', 'cells.txt', 'o', pre]
        q = subprocess.run([sys.executable, '-I', '-B', os.path.join(PRINT, prog)] + a + ['NS=' + ns, 'ROW=%d' % P.rows] + opt, cwd=D, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); o = os.path.join(D, 'o', ns)
        if q.returncode or not os.path.isdir(o): raise SystemExit('print program %s: %s' % (prog, q.stdout[-600:]))
        res = {}; os.makedirs(os.path.join(out, ns), exist_ok=True)          # the print program calls every pair number 0000
        tag = lambda q: q[1] + r['tags'].get(q[2], 'h') + q[2]          # heavy modules that were printed once more carry another letter than h; the comment with the counts stayed that of the first print
        for f in sorted(os.listdir(o)):
            n = f[:-5].replace(pre + '0000', pre + num, 1); x = open(os.path.join(o, f)).read().replace('%s.%s0000' % (ns, pre), rec['base'])
            if 'tail' in r and n == pre + num: x = tail_step.add(x, r['tail'], r['pc'], r['h'])
            if 'tags' in r: n = re.sub(r'^(.*\d{4})h(\d\d\d?)$', tag, n); x = re.sub('(%s)' % re.escape(rec['base']) + r'h(\d\d\d?)(?!\d)', tag, x); x = re.sub(r'^/-! certificate .*$', lambda q: r['doc'], x, flags=re.M)
            p = os.path.join(out, ns, n + '.lean'); q = os.path.join(out, ns, '.%s.part%d' % (n, os.getpid())); open(q, 'w').write(x); os.replace(q, p); res['%s.%s' % (ns, n)] = p
        return res
    finally: shutil.rmtree(D, ignore_errors=True)
def lines(f):
    q = subprocess.Popen(['zstd', '-dcq', '--long=31', f], stdout=subprocess.PIPE, text=True)
    yield from q.stdout
    q.stdout.close(); q.wait()
def record(base):
    ns, pre, num = NAME.fullmatch(base).groups(); f = os.path.join(DATA, 'records', '%s.%s.jsonl.zst' % (ns, pre))
    if os.path.exists(f):
        for l in lines(f):
            if l.startswith('{"base":"%s"' % base): return json.loads(l)
    raise SystemExit('no record for %s (its files may go out as texts: texts.list)' % base)
def sums(base=None):          # listed SHA-256 of the files, by pair
    S = {}
    for l in lines(os.path.join(os.path.dirname(HERE), 'texts.sha256.tsv.zst')):
        m, s = l.split(); b = NAME.match(m)[0]
        if base in (None, b): S.setdefault(b, {})[m] = s
    return S
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def checked(a):          # one pair in a process of its own
    b, S, procs = a; o = tempfile.mkdtemp(prefix='check_')
    try: r = {m: sha(p) for m, p in make(record(b), o, procs).items()}; return b, sum(r.get(m) == s for m, s in S.items()), len(S), r, ''
    except (SystemExit, Exception) as e: return b, 0, len(S), {}, str(e)[:200]
    finally: shutil.rmtree(o, ignore_errors=True)
def check(what, pairs, procs, raw=None):
    want = open(what).read().split() if os.path.exists(what) else None; S = sums(); bad = n = files = 0; t0 = time.time(); L = want if want is not None else [b for b in S if what == 'all' or b.startswith(what)]; w = open(raw, 'w') if raw else None
    with ProcessPoolExecutor(pairs) as ex:
        for q in as_completed([ex.submit(checked, (b, S[b], procs)) for b in L]):
            b, k, m, r, e = q.result(); n += 1; files += k; ok = k == m == len(r); bad += not ok; print(b, 'same' if ok else 'OTHER', '%d of %d' % (k, m), e or ('' if ok else '%d written' % len(r)), flush=True)
            if w: w.write(''.join('%s\t%s\n' % x for x in sorted(r.items()))); w.flush()
    print('pairs %d, not the same %d, files right %d, %.0f s' % (n, bad, files, time.time() - t0)); return bad
def lock(name):          # one call at a time for one pair and one output folder: the next one finds the files
    os.makedirs(BIN, exist_ok=True); k = open(os.path.join(BIN, '.' + name), 'w'); fcntl.flock(k, fcntl.LOCK_EX); return k
def many(names, out, jobs):
    """all pairs that the names belong to, JOBS searches at a time in all: a pair of n files gets n / 30 of them (1 to 16), and the pairs at work together have no more files than the memory allows (some 16 MB a file)"""
    S = sums(); W = {}; L = [l.strip() for l in open(names) if l.strip()]; no = [m for m in L if not NAME.match(m) or m not in S.get(NAME.match(m)[0], {})]
    for m in no: print('no module that this folder writes: ' + m, file=sys.stderr, flush=True)
    for m in L:
        b = NAME.match(m)
        if b and m in S.get(b[0], {}) and not os.path.exists(os.path.join(out, *m.split('.', 1)) + '.lean'): W.setdefault(b[0], m)
    size = os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE') // 20000000; c = threading.Condition(); use = [0, 0]; bad = []; t0 = time.time()
    def one(b):
        n = len(S[b]); w = min(jobs, max(1, min(16, n // 30)))
        with c:
            c.wait_for(lambda: use[0] + w <= jobs and (use[1] + n <= size or not use[1])); use[0] += w; use[1] += n
        try: q = subprocess.run([sys.executable, '-I', os.path.abspath(__file__), W[b], out, str(w)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        finally:
            with c: use[0] -= w; use[1] -= n; c.notify_all()
        if q.returncode: bad.append(b); print('%s: code %d %s' % (b, q.returncode, q.stderr.strip()[-300:]), file=sys.stderr, flush=True)
    with ThreadPoolExecutor(jobs) as ex: list(ex.map(one, sorted(W, key=lambda b: -len(S[b]))))
    print('pairs written %d, with a fault or other files %d, %.0f s' % (len(W) - len(bad), len(bad), time.time() - t0)); return bad + no
if __name__ == '__main__':
    if len(sys.argv) < 3: raise SystemExit(__doc__)
    if sys.argv[1] == '--check': sys.exit(1 if check(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count(), int(sys.argv[4]) if len(sys.argv) > 4 else 1, sys.argv[5] if len(sys.argv) > 5 else None) else 0)
    if sys.argv[1] == '--many': sys.exit(3 if many(sys.argv[2], os.path.abspath(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()) else 0)
    m = NAME.match(sys.argv[1])
    if not m: raise SystemExit('no such module: ' + sys.argv[1])
    S = sums(m[0]).get(m[0], {}); f = os.path.join(os.path.abspath(sys.argv[2]), *sys.argv[1].split('.', 1)) + '.lean'; k = lock('%s.%s' % (m[0], hashlib.sha256(os.path.realpath(sys.argv[2]).encode()).hexdigest()[:16]))
    if os.path.exists(f) and sha(f) == S.get(sys.argv[1]): print('%s stands there already' % sys.argv[1]); sys.exit(0)
    r = make(record(m[0]), sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()); print('%d files of the pair %s' % (len(r), m[0]))
    if sys.argv[1] not in r: raise SystemExit('the pair has no file ' + sys.argv[1])
    other = sorted(n for n in set(S) | set(r) if n not in r or sha(r[n]) != S.get(n))
    if other: print('%d of the %d files are not the published ones (another compiler, C library or processor finds other certificates): %s' % (len(other), len(S), ' '.join(other[:5])), file=sys.stderr); sys.exit(3)
