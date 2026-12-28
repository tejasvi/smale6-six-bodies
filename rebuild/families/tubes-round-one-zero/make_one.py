#!/usr/bin/env python3
"""make_one.py MODULE OUT RUN: writes the Lean text of one module into OUT; a module that was cut into parts (RCDZ<n>.G<k> with B, C, P01, P02 ..) comes with all its parts, whichever of them is named; some were cut into B and C alone. RUN = a working copy made by build.sh. make_one.py --needs MODULE .. : the certificate modules whose texts have to stand in OUT.
The record of a certificate is read out of the text of its own module, OUT/MixTMCensus<name>.lean (another folder writes it). Then: search, writer, and the form of the listed text.
The search does floating point; its last digits depend on the processor. Two settings give the listed texts; they are tried one after the other, for a module of several lifts also mixed lift by lift, and the text whose SHA-256 begins as in data/sums.tsv.zst is kept.
Without such a text the text of the newest version is written and the program ends with code 3: the same theorems with other numbers."""
import gzip, hashlib, itertools, json, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); SECS = os.environ.get('SEARCH_SECONDS', '1800'); NUM = '54321'
SET = (('a', {'OPENBLAS_CORETYPE': 'SkylakeX'}), ('b', {'OPENBLAS_CORETYPE': 'Haswell', 'NPY_DISABLE_CPU_FEATURES': 'X86_V4 AVX512_ICL AVX512_SPR'}))
O = dict(OWN='0', HALF='0'); N5 = dict(DI='5', IT='7', IN_N='60', FARMAX='0.1', FAR2MAX='0.05', V6C='12', PLD='10'); N3 = dict(DI='3', IT='5', IN_N='24', FARMAX='0.1', FAR2MAX='0.02', V6C='14', PLD='12')
Y = dict(O, DI='5', FARMAX='0.1', FAR2MAX='0.02', V6C='12'); T = '/p16/k1h6/tools/pack_task_v'; R = '/p25/k1/tools/pack_task_v'
SEARCH = {'10': (T + '10.sh', O), '12': (T + '12.sh', O), '14': (T + '14.sh', O), '14d': (T + '14.sh', dict(O, DI='5')), '17': (T + '17.sh', dict(O, DI='5', FARMAX='0.1', V6C='12')), '19r': (R + '19y_rc.sh', Y), '19': ('/p02/farkit23/pack_task_v19y.sh', Y),
          '22': (T + '22.sh', N3), '22r': (R + '22rc.sh', N5), '23': (R + '23rc.sh', N3), '23r': (R + '23rc.sh', dict(N5, IT='15', IN_N='260')), '26': ('/p25/k1/tools/v26s/pack_task_v26rh.sh', N5), '26s': ('/p25/k1/tools/v26s/pack_task_v26rh.sh', dict(N5, SCALEON='0')), '26v': ('/p25/k1/tools/v26s/pack_task_v26rh.sh', dict(N5, SCALEON='0', VFAST='0'))}          # 26s = 26 without the last step, the scaling of large coefficients; 26v = 26s without the parts in C, as it was at first (four times slower)
# versions of the search and of the writer that were in use when a package was made, by its number; the last line is for all others
WAYS = ((10001, (('14', '21'), ('10', '12'), ('14d', '21'), ('12', '12'))), (11001, (('14', '23'), ('14d', '23'), ('17', '34'))), (13101, (('14', '324'), ('12', '23'), ('17', '34'), ('14d', '34'))), (14001, (('22', '564'),)), (15401, (('14d', '324'), ('14', '324'))),
        (16001, (('22', '564'), ('23', '56'))), (18081, (('17', '345'),)), (18101, (('26', '67'),)), (18801, (('17', '345'),)), (19001, (('19r', '45'),)), (19801, (('19', '45'),)), (20000, (('19', '45'), ('22', '56'), ('22r', '56'), ('23', '6'), ('23r', '6'))), (10 ** 9, (('26', '76'),)))
WAY1 = (('26', '67'), ('26s', '67')); WAY2 = WAY1; WAY3 = (('26s', '67'),)          # packages of one lift; from 100000 on; from 20000 on
CUTTERS = ('/p25/k1/rcdz/split_mod_v4.py', '/p02/py/split_mod_v3.py')
sha = lambda t: hashlib.sha256(t.encode()).hexdigest()[:16]
K1 = ('mxChk',); K2 = K1 + ('CFD9.dChk ', 'CFDF4.dChkF '); K3 = K2 + ('contB ', 'checkE '); K4 = K3 + ('sub6 ', 'sub06 ')
IMPORTS = (('CSPK.CoreKit1',), ('PLK.RunV1',), ('PLK.RunV1', 'FSTU.FastUniqV1'), ('CSPK.CoreKit1', 'PLK.RunV1'), ('CSPK.CoreKit1', 'FSTU.FastUniqV1'))
def forms(t, own):
    """the forms in which a finished text went to Lean: as it is, or with some kinds of checks decided by fastk in place of fast_decide (the list of kinds grew with time, and so did the import lines); in the first packages the comment of a lift gives the certificate's own name in place of the name of its module"""
    for w, t in [('', t)] + [('own names, ', x) for x in [re.sub(r'(?<=_data \()mix1_lit_\w+(?=\), lift )', lambda m: own.get(m[0], m[0]), t)] if x != t]:
        yield w + 'plain', t
        L = t.split('\n'); k = max(i for i, l in enumerate(L) if l.startswith('import ')); seen = set()
        for n, keys in enumerate((K1, K2, K3, K4), 1):
            M = [l[:-len('fast_decide')] + 'fastk' if l.startswith('theorem') and l.endswith(':= by fast_decide') and any(c in l for c in keys) else l for l in L]; c = sum(x != y for x, y in zip(L, M))
            if not c or c in seen: continue
            seen.add(c)
            for j in IMPORTS: yield w + 'fastk %d, %s' % (n, ' '.join(j)), '\n'.join(M[:k + 1] + ['import ' + m for m in j if 'import ' + m not in M] + M[k + 1:])
def names(c, f):
    """the certificates' own names: '-- <name>.json ratio ..' stands before the definitions of each certificate in its text"""
    r, last = {}, None
    for l in open(f):
        if l.startswith('-- ') and '.json ratio ' in l: last = l[3:l.index('.json ratio ')]
        elif last:
            k = re.match(r'(?:-- )?(?:noncomputable )?def (c\d+)_', l)
            if k: r['mix1_lit_%s_%s' % (c[len('MixTMCensus'):], k[1])] = last; last = None
    return r
def table(name, key, start=None):
    p = subprocess.Popen(['zstd', '-dc', os.path.join(HERE, 'data', name)], stdout=subprocess.PIPE, text=True); r = [a for a in (l.rstrip('\n').split('\t') for l in p.stdout) if a[0] == key or start and a[0].startswith(start)]; p.wait(); return r
def step(cmd, cwd, env, name):
    with open(os.path.join(cwd, name), 'w') as h: r = subprocess.run(cmd, cwd=cwd, env=env, stdout=h, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    if r:
        e = os.path.join(cwd, 'err.log'); raise RuntimeError('%s ended with %d: %s' % (name, r, (open(e).read() if os.path.exists(e) and os.path.getsize(e) else open(os.path.join(cwd, name)).read())[-600:].strip().replace('\n', ' / ')))
def cut(t, mod, n, run, version, w):
    pk, g = mod.split('.'); d = tempfile.mkdtemp(dir=w); os.makedirs(d + '/in/' + pk); open('%s/in/%s/%s.lean' % (d, pk, g), 'w').write(t)
    p = subprocess.run([sys.executable, '-I', run + version, '%s/in/%s/%s.lean' % (d, pk, g), d + '/out', str(n)], capture_output=True, text=True)
    if p.returncode: raise RuntimeError('the cutter ended with %d' % p.returncode)
    q = d + '/out/' + pk; return {pk + '.' + x[:-5]: open(q + '/' + x).read() for x in os.listdir(q) if x.endswith('.lean')}
def mixes(runs, pk, seen):
    # the lifts of one module were searched on several machines and some of them with another version: every choice of a run for each lift
    at = re.compile(r'^(?=namespace %s\.)' % pk, re.M); S = [at.split(x) for x in runs]
    if len({len(s) for s in S}) != 1: return
    H = list(dict.fromkeys(s[0] for s in S)); B = [list(dict.fromkeys(s[i] for s in S)) for i in range(1, len(S[0]))]; n = len(H)
    for x in B: n *= len(x)
    if n > 3000: return
    for h, *c in itertools.product(H, *B):
        k = tuple(map(hash, [h] + c))
        if k not in seen: seen.add(k); yield h + ''.join(c)
def setting(over): return dict(os.environ, LC_ALL='C', TZ='UTC', PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', FLEET_PY=sys.executable, **over)
def find(lifts, cens, run, over, w, search, start={}, plain=(), ids={}):
    """one run of one version of the search on some lifts: for every lift its record, its line in the state and its result; start = the counters with which a lift begins (chain/p16/k1h6/py/fastbox_v1.py counts how often an older test helped, over all lifts of a call, and asks it more seldom when it did not); plain = the lifts whose first radius goes into the search as it stands in the certificate (the first unknown is so well enclosed that its radius is rounding noise; later lists took 64 times that radius); ids = another name for the certificate in the comment of the lift"""
    env = setting(over); open(w + '/want.tsv', 'w').write(''.join('%s\t%s\n' % x for x in lifts)); open(w + '/files.tsv', 'w').write(''.join('%s\t%s\n' % x for x in cens))
    step([sys.executable, '-I', run + '/p25/k1/rcdz/src_records_v1.py', 'want.tsv', 'files.tsv', 'rec.jsonl.gz'], w, env, 'record.log'); by = {}
    for l in gzip.open(w + '/rec.jsonl.gz', 'rt'): d = json.loads(l); by.setdefault('%s.%s' % (d['lean'][1], d['lean'][2]), d)
    rows = []
    for c, x in lifts:
        if c not in by: raise RuntimeError('no record for ' + c)
        d = dict(by[c], lifts=x, want_lifts=x); d.pop('mylift', None)
        if (c, x) in plain and d.pop('wide', None): d['radii'] = dict(d['radii'], **{k: [v[0] // 64] + v[1:] for k, v in d['radii'].items() if k in ('rR', 'rI')})
        d['id'] = ids.get((c, x), d['id']); rows.append(d)
    n = len(rows); s = w + '/found'; os.makedirs(s); gzip.open(w + '/f000.jsonl.gz', 'wt').write(''.join(json.dumps(d) + '\n' for d in rows))
    if start: open(w + '/start.tsv', 'w').write(''.join('%s\t%s\t%s\n' % (d['id'], k[1], start[k]) for k, d in zip(lifts, rows) if k in start)); env['OLD_START'] = w + '/start.tsv'
    script, switches = SEARCH[search]; step(['bash', run + script, w + '/f000.jsonl.gz', '1', str(n), SECS], s, dict(env, **switches), 'search.log'); st = {}; res = {}
    for l in open(s + '/state.jsonl'): d = json.loads(l); st[d['cert_id'], d['lift']] = l
    left = [k for k, l in st.items() if json.loads(l).get('result') not in ('dz', 'mx', 'mixed', 'v6')]
    if left: raise RuntimeError('the search left %d of %d open' % (len(left), n))
    for f in ('mx.jsonl', 'dz.jsonl', 'mixed.jsonl', 'lift.jsonl'):
        if os.path.exists(s + '/' + f):
            for l in open(s + '/' + f): d = json.loads(l); res.setdefault((d['cert_id'], d['lift']), (f, l))
    return {(c, x): (d, st[d['id'], x], *res[d['id'], x]) for (c, x), d in zip(lifts, rows)}
def before(mod):
    """the lift that stands before this module in its package: the last one of the module before it"""
    pk, g = mod.split('.'); r = [(int(a[0].split('.')[1][1:]), a[1], a[2]) for a in table('lifts.tsv.zst', None, pk + '.') if int(a[0].split('.')[1][1:]) < int(g[1:])]
    k = max((x[0] for x in r), default=0); return [x[1:] for x in r if x[0] == k][-1:]
def call(lead, lifts, how, cens, run, w):
    """one call of the search. In those days a call had five lifts that follow each other in the package, and what comes out for a lift hangs on those before it in the same call. how = version and setting, then @ and the places of the lifts in the call (0 = the lift that stands before the module in its package); without @: 0 and all lifts of the module. Gives the results by place"""
    way, _, p = how.partition('@'); P = list(lead) + list(lifts); d = 1 - len(lead); at = [int(x) for x in p.split(',')] if p else range(len(lifts) + 1); at = [x for x in at if x >= d]
    f = find([P[x - d] for x in at], cens, run, dict(SET)[way[-1]], tempfile.mkdtemp(dir=w), way[:-1]); return {x: f[P[x - d]] for x in at if x > 0}
def lit(c): return 'mix1_lit_%s_%s' % tuple(c.replace('MixTMCert', '', 1).rsplit('.', 1))
def asks(mod):
    """(the line of the table of ways, the lift that stands before the module in its package, the certificate modules whose texts have to be there)"""
    way = table('ways.tsv.zst', mod) if os.path.exists(os.path.join(HERE, 'data', 'ways.tsv.zst')) else []; lead = before(mod) if int(mod.split('.')[0][4:]) < 1000000 and not way else []
    return way, lead, sorted({x[0].split('.')[0].replace('MixTMCert', 'MixTMCensus', 1) for x in [a[1:3] for a in table('lifts.tsv.zst', mod)] + lead})
def write(mod, lifts, found, run, w, v):
    """the text of a module out of the results of its lifts, by one version of the writer"""
    pk, g = mod.split('.'); z = tempfile.mkdtemp(dir=w); s = z + '/c_v1/t/olt_0_1'; [os.makedirs(x) for x in (s, z + '/files', z + '/fk/box', z + '/wr', z + '/tx')]; env = setting({}); n = len(lifts); R = [found[x] for x in lifts]
    gzip.open(z + '/files/f000.jsonl.gz', 'wt').write('\n'.join(json.dumps(r[0]) for r in R) + '\n'); open(z + '/tasks.tsv', 'w').write('olt\t0\t1\t%d\tolt_0_1\n' % n); open(s + '/state.jsonl', 'w').write(''.join(r[1] for r in R))
    for f in ('mx.jsonl', 'dz.jsonl', 'mixed.jsonl', 'lift.jsonl'): open(s + '/' + f, 'w').write(''.join(r[3] for r in R if r[2] == f))
    step([sys.executable, '-I', run + '/p29/in3/prog/rcdz_pack_v6c.py', 'tasks.tsv', 'c_v1', 'files', z + '/fk/box/wpk_olt', '1', '1', NUM if v in '12' else str(int(NUM) - 10000), '1'], z, dict(env, NOXT='1'), 'pack.log')
    step(['bash', run + '/p25/k1/rcdz/rcdz_task_v%s.sh' % v, NUM], z + '/wr', dict(env, FLEET_KIT=z + '/fk', VM_COST='1000000000'), 'write.log')
    subprocess.run('zstd -dc wr/c.tar.zst | tar -C tx -xf -', shell=True, cwd=z, check=True); fs = [f for f in os.listdir('%s/tx/RCDZ%s' % (z, NUM)) if f.endswith('.lean')]
    if fs != ['G001.lean']: raise RuntimeError('the writer made %d modules in place of one' % len(fs))
    t = open('%s/tx/RCDZ%s/G001.lean' % (z, NUM)).read().replace('RCDZ%s.G001' % NUM, mod).replace('RCDC%s_G001' % NUM, 'RCDC%s_%s' % (pk[4:], g)).replace('RCDZ' + NUM, pk); shutil.rmtree(z, ignore_errors=True)
    if re.search('[A-Za-z_]' + NUM + r'(?!\d)', t): raise RuntimeError('the working number stands in the text')
    return t
def texts(mod, lead, lifts, cens, run, w, way, writers):
    """(writer, text or None, reason) for every version of the writer, on one run of the search; small letter: all lifts in one call; capital letter: every lift alone"""
    k = way[:-1] + way[-1].lower(); found = {}
    for how in [k] if way[-1].islower() else [k + '@%d' % (x + 1) for x in range(len(lifts))]: found.update({lifts[x - 1]: y for x, y in call(lead, lifts, how, cens, run, w).items()})
    for v in writers:
        try: yield v, write(mod, lifts, found, run, w, v), ''
        except RuntimeError as e: yield v, None, str(e)
def put(out, mod, t):
    p = os.path.join(out, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d.part' % (p, os.getpid()); open(q, 'w').write(t); os.replace(q, p)
def main():
    if sys.argv[1] == '--needs':
        for x in sys.argv[2:]: print(x, *asks(re.sub(r'(?<=\d)(?:P\d+|B|C)$', '', x))[2])
        return
    out, run = os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]); q = re.fullmatch(r'(RCDZ\d+\.G\d+)(?:P\d+|B|C)?', sys.argv[1])
    if not q: sys.exit('not a name of this folder: ' + sys.argv[1])
    mod = q.group(1); parts = {a[1]: a[2] for a in table('parts.tsv.zst', mod)}; n = max(1, sum(1 for x in parts if re.search(r'P\d+$', x))) if parts else 0; rows = table('lifts.tsv.zst', mod); lifts = [(a[1], a[2]) for a in rows]; s = table('sums.tsv.zst', mod); want = s[0][1] if s else None; cens = []; why = []; newest = None; own = {}
    if not lifts: sys.exit('no lifts for ' + mod)
    num = int(mod.split('.')[0][4:]); known = {a[3] for a in rows if len(a) > 3 and a[3]}; order = 'B' * (known == {'b'}) + 'A' + 'B' * (known != {'b'}) if num >= 1000000 else 'baBA' if num < 20000 else 'abAB'; way, lead, needs = asks(mod)          # the setting of a module, where it is known, comes first; the first packages were made on processors of the kind b
    for c in needs:
        f = os.path.join(out, c + '.lean')
        if not os.path.exists(f) and os.path.exists(os.path.join(HERE, 'data', 'example', c + '.lean')): f = os.path.join(HERE, 'data', 'example', c + '.lean')          # one certificate text, for the sample
        if not os.path.exists(f): sys.exit('missing: ' + c + ' (the text of a certificate module, written by another folder)')
        cens.append((c, f)); own.update(names(c, f))
    def listed(t, tag):
        """writes the module (and its parts) and says so, if one form of t is the listed text"""
        for form, x in forms(t, own):
            if not n:
                if sha(x) == want: put(out, mod, x); print('%s\tthe listed text\t%s\tform %s' % (mod, tag, form)); return True
                continue
            for c in CUTTERS:
                d = tempfile.mkdtemp()
                try: y = cut(x, mod, n, run, c, d)
                except RuntimeError as e: why.append('%s: %s' % (tag, e)); continue
                finally: shutil.rmtree(d, ignore_errors=True)
                if {k: sha(z) for k, z in y.items()} == dict(parts, **{mod: want}):
                    for k, z in y.items(): put(out, k, z)
                    print('%s\tthe listed texts, %d files\t%s\tform %s\tcutter %s' % (mod, len(y), tag, form, c[-5:-3])); return True
        return False
    if way and want:          # module, writer, and for each lift version and setting of the search, the three counters with which it began in its old call, and letters: p the plain radius; c, o the certificate's name in the comment is that of its constant, or its own
        w = tempfile.mkdtemp(); found = {}; W = [(x.split(':') + [''])[:3] for x in way[0][2].split(' ')]
        try:
            for k in dict.fromkeys(x[0] for x in W):
                L = [(x, y) for x, y in zip(lifts, W) if y[0] == k]; found.update(find([x for x, _ in L], cens, run, dict(SET)[k[-1]], tempfile.mkdtemp(dir=w), k[:-1], {x: y[1] for x, y in L if y[1] != '-'}, {x for x, y in L if 'p' in y[2]}, {x: x[0] if 'c' in y[2] else own.get(lit(x[0]), lit(x[0])) for x, y in L if 'c' in y[2] or 'o' in y[2]}))
            if listed(write(mod, lifts, found, run, w, way[0][1]), 'searches %s writer %s' % (' '.join(dict.fromkeys(x[0] for x in W)), way[0][1])): return
            why.append('the way of the table: another text')
        except RuntimeError as e: why.append('the way of the table: %s' % e)
        finally: shutil.rmtree(w, ignore_errors=True)
    ways = WAY1 if num >= 1000000 else WAY2 if num >= 100000 else WAY3 if num >= 20000 else next(x for top, x in WAYS if num < top)[:2] + (('26', '7'),); got = {}; seen = set()
    for search, writers in ways:
        for key in order:
            w = tempfile.mkdtemp()
            try:
                for v, t, bad in texts(mod, lead, lifts, cens, run, w, search + key, writers):
                    tag = 'search %s writer %s setting %s' % (search, v, key)
                    if t is None: why.append(tag + ': ' + bad); continue
                    got.setdefault(v, []).append(t); newest = t if v == '7' and newest is None else newest
                    if want and listed(t, tag): return
                    why.append(tag + ': another text')
            except RuntimeError as e: why.append('search %s setting %s: %s' % (search, key, e))
            finally: shutil.rmtree(w, ignore_errors=True)
        if want and len(lifts) > 1 and not n:
            for v, y in got.items():
                if any(listed(t, 'writer %s, lifts of several runs up to search %s' % (v, search)) for t in mixes(y, mod.split('.')[0], seen)): return
    if newest is None: sys.exit(mod + ': ' + '; '.join(why))
    if n:
        d = tempfile.mkdtemp()
        try: y = cut(newest, mod, n, run, CUTTERS[0], d)
        finally: shutil.rmtree(d, ignore_errors=True)
        for k, z in y.items(): put(out, k, z)
    else: put(out, mod, newest)
    print('%s\tanother text with the same theorems\t%s' % (mod, '; '.join(why))); sys.exit(3)
if __name__ == '__main__': main()
