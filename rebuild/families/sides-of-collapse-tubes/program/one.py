"""one.py MODULE OUT: writes the Lean text of one module CB2MS.<set>.<name> to OUT/CB2MS/<set>/<name>.lean.

The certified tubes from which a module starts stand in a module of another family (R0Coll, R0O, R0OD, SMT or TCP); its text must lie at OUT/<its path>.lean before. If it is missing, its name is said.
data/ways.tsv         number of the way, search program (program/lib), kind of the last digits (program/lib/digits.py)
data/tubes.json.xz    one line a module that closes whole sides: module, source module, way, [[tube, tree of side A or null, tree of side B or null, 1 if the two sides were searched one after the other] ..]
data/boxes.json.xz    one line a module that closes single boxes of one side: module, source module, tube, side, number of the part, class, form of the last step (0 to 3, see `step`),
                      [[number of the box, box, set in which it was closed or null, way, tree] ..]
data/sums.xz          module and SHA-256 of the published text; when a text comes out otherwise the program says so and ends with code 3
data/texts.json.xz    the joins of these boxes, and 32 more files, as they are
A tree is a string in preorder, see program/lib/known_tree.py; T or C in front of the tree of a side: pieces of the tube itself, or finer tubes.
"""
import hashlib, importlib, json, lzma, os, pickle, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); LIB = H + '/program/lib'; path = lambda m: m.replace('.', '/') + '.lean'; sys.path.insert(0, LIB)

def table(name):
    for l in lzma.open('%s/data/%s.json.xz' % (H, name), 'rt', encoding='utf-8'): yield json.loads(l)

def ways(): return {int(f[0]): f[1:] for f in (l.rstrip('\n').split('\t') for l in open(H + '/data/ways.tsv') if l[:1] != '#')}

def source(m, out, w):
    p = path(m); q = '%s/data/sources-of-the-samples/%s.xz' % (H, p); os.makedirs(os.path.dirname(w + '/src/' + p), exist_ok=True)
    if os.path.isfile(out + '/' + p): shutil.copyfile(out + '/' + p, w + '/src/' + p)
    elif os.path.isfile(q): open(w + '/src/' + p, 'wb').write(lzma.open(q).read())
    else: sys.exit('the text of the module %s is needed first, at OUT/%s' % (m, p))

def program(way, s, w):
    """the search program of a way"""
    name, kind = way; os.makedirs(w + '/tmp', exist_ok=True); os.makedirs(w + '/new/a/b/CB2MS/' + s, exist_ok=True); open(w + '/none.tsv', 'w').write('tube\tclass\tsides\tmodule\n')
    os.environ.update(TUBEKIT=LIB + '/tubekit/', EMTMP=w + '/tmp', XTPY=LIB, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', DIGITS=kind); sys.argv = [name, w + '/none.tsv', w + '/src', w + '/new/a/b', s, '1', '1000000']; return importlib.import_module(name)

def tubes(f, out, w):
    mod, src, way, L = f; s = mod.split('.')[1]; source(src, out, w); B = program(ways()[way], s, w); import known_tree
    known_tree.tubes(B, {(t, i): x for t, a, b, _ in L for i, x in enumerate((a, b)) if x}, {t for t, _, _, one in L if one}); W = {t: tuple(i for i, x in enumerate((a, b)) if x) for t, a, b, _ in L}
    if hasattr(B, 'CH'): B.job((src, None, W))
    else: B.W[src] = W; B.job(src)
    d = '%s/new/a/b/CB2MS/%s/' % (w, s); n, = os.listdir(d); return open(d + n, encoding='utf-8').read().replace('/-! # CB2MS.%s.%s (' % (s, n[:-5]), '/-! # %s (' % mod, 1)

def boxes(p, name, w):
    """the boxes of a part that the search program `name` closes: number -> its lines"""
    import known_tree
    mod, src, tube, side, nr, cl, last, L = p; s = mod.split('.')[1]; A = ways(); mine = [b for b in L if A[b[3]][0] == name]; B = program(A[mine[0][3]], s, w); B.W[tube] = [tube, cl, side, src]; got, cur = {}, []; RF = importlib.import_module('ea_ref_v1'); n0 = B.names
    B.names = lambda q: (n0(q)[0], 'EKSL.Ev.COLL.' + q) if q.startswith('R0OD.') else n0(q); known_tree.boxes(B, lambda: cur[-1])
    for n, box, at, way, tree in mine:
        if RF.F.digits.FORM != A[way][1]: RF.F.digits.FORM = A[way][1]; RF.KS.clear()
        cur.append(tree); B.NM = at or s; r = B.node(((tube, 'AB'.index(side)), n, box))[2]; B.NM = s
        if r['k'] != 'leaf': sys.exit('box %d of %s does not close here: %s' % (n, mod, str(r.get('why'))[-300:]))
        got[n] = r
    return B, got

def step(t, last):
    """the last step over a text: 1 = the re-expansions get the quick test (fast_v3); 2 = the same, and the import of the older quick test stays; 3 = only that import was left behind"""
    if last in (1, 2): t = importlib.import_module('fast_v3').text(t)[0]
    if last == 2: t = t.replace('\nimport CB2O.ShiftFastV2\n', '\nimport CB2O.ShiftFastV2\nimport CB2O.ShiftFastV1\n', 1)
    if last == 3: t = t.replace('\n', '\nimport CB2O.ShiftFastV1\n', 1)
    return t

def part(p, out, w):
    mod, src, tube, side, nr, cl, last, L = p; s = mod.split('.')[1]; source(src, out, w); A = ways(); names = list(dict.fromkeys(A[b[3]][0] for b in L)); got = {}
    for name in names[1:]: q = '%s/%s.pickle' % (w, name); subprocess.run([sys.executable, '-B', os.path.abspath(__file__), mod, out, name, w, q], check=True); got.update(pickle.load(open(q, 'rb')))
    B, g = boxes(p, names[0], w); got.update(g); X = B.X; ev = B.names(src)[1]; T = B.tube(tube); buf = [(b[0], got[b[0]]) for b in L]; head = 'ea_par_v12' if names[0] in ('ea_par_v12', 'ea_par_v13', 'ea_par_v14') else 'ea_par_v15'; ns = 'CB2MS.%s.%s.%sp%d' % (s, tube, side, nr)
    im = [ev, 'EKSL.CE.ChartR0CollMix%sV1' % T.cls[3], 'CB2M.HomLeafV6'] + (['CB2M.QLeafV1'] if head == 'ea_par_v15' and any('pg_qX' in x for _, r in buf for x in r['L']) else []) + [i for _, r in buf for i in r['imps']]
    t = ['import %s' % a for a in dict.fromkeys(im)] + [''] + X.HDR + ['/-! # %s (coneBoth2 py/%s.py, 2026-12-24; input 3 hRestAll): closed boxes of one collapse side of %s, both end equations, EVERY end mass. Standard axioms only. -/' % (mod, head, src), ''] + [x for _, r in buf for x in r['PRE']]
    t += B.top(ns, tube, T.cls, side, 'part %d, %d boxes' % (nr, len(buf))) + ['theorem tg : tsGood D.K %d D.ts6 = true := by decide +kernel' % T.DC, 'theorem tg8 : tsGood K8 %d D.ts6 = true := by decide +kernel' % T.DC, 'theorem st0 : streams1 D.K D.wd D.ts6 D.cenSt %d = true := streams1_of tg (by decide +kernel)' % T.DC, 'theorem hnv : D.body.all C1XL.Ext.noVar = true := by decide +kernel', '']
    return step(B.fin(t + [x for _, r in buf for x in r['L']] + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.lf%d' % (ns, n) for n, _ in buf]) + '\n', last)

def main(mod, out):
    os.makedirs(out, exist_ok=True); w = tempfile.mkdtemp(prefix='work.', dir=out); t = None
    try:
        for name, f in (('texts', lambda r, *a: r[1]), ('boxes', part), ('tubes', tubes)):
            r = next((r for r in table(name) if r[0] == mod), None)
            if r is not None: t = f(r, out, w); break
        if t is None: sys.exit('no module of this program: ' + mod)
        q = out + '/' + path(mod); os.makedirs(os.path.dirname(q), exist_ok=True); open('%s.part%d' % (q, os.getpid()), 'w', encoding='utf-8').write(t); os.replace('%s.part%d' % (q, os.getpid()), q)
    finally: shutil.rmtree(w)
    want = next((l.split()[1] for l in lzma.open(H + '/data/sums.xz', 'rt') if l.split()[0] == mod), None)
    if hashlib.sha256(t.encode()).hexdigest() != want: print('the text of %s is written, but it is not the published one: its SHA-256 differs (other last digits on this machine)' % mod, file=sys.stderr); sys.exit(3)

if len(sys.argv) == 6:                                # the boxes of one part that another search program closed, in a process of their own
    mod, out, name, w, q = sys.argv[1:]; p = next(p for p in table('boxes') if p[0] == mod); source(p[1], out, w); pickle.dump(boxes(p, name, w)[1], open(q, 'wb'))
else: main(sys.argv[1], os.path.abspath(sys.argv[2]))
