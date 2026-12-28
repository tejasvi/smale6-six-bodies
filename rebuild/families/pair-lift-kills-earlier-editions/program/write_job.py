"""One job of the older lift kills: from the pair certificates to the Lean texts.

A job is a short list of lifts of pair certificates. The writer (one of the editions in w/) searches a tree of boxes for every lift and writes a text of its own; the steps behind it cut long
proofs into parts and put short ones together into one module. Which edition, which settings and which steps a job had is said by the tables in data/.

write(kit, certs, work, job, lifts, keys, edition, cpu, steps, pool, order, answers) returns the texts as a dictionary module -> text, and the last words of the writer when a lift has no text.
  job     wave.batch_number                       lifts   [[certificate and zero, A or B], ..] in their order
  keys    settings of the search (fr, cf, gd, ..)  edition {"writer": file in w/, "env": its switches, "old": true for editions before 46: their helper for fresh records has an older rule,
          "sz": true when a box may be closed by a leaf of the kind "sizes", "again": true for early editions that tried a second time}
  cpu     a, b, d: the processor whose last digits the fitted numbers have (a: AMD with AVX-512, b: Intel with AVX-512, d: without AVX-512)
  steps   u q f, see behind()                     pool    how many processes share the search of one large lift (0: the search is one process); the texts do not depend on it. Editions with a second file <edition>P.py or with the switch PK_TOK have one queue for all, the others halve the first cuts"""
import sys, os, re, subprocess, json, shutil
import subtrees

CPU = dict(a=dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='1024'), b=dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048'),
           d=dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'))
HEAD = '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'


def names(s):
    """the names of the leaf for three nearly equal ratios, which some editions leave open"""
    for g in re.findall(r'^theorem (g\d+)_c : TPKEPLACE\.chk', s, re.M): s = s.replace('noncomputable def %s_x : CFD9.LeafD :=' % g, 'noncomputable def %s_x : CFSC.LeafD :=' % g)
    return s.replace('import TPIMPPLACE\n', 'import CFSC.JoinP1\n').replace('TPKEPLACE', 'CFSC.keSP').replace('SZB.EC.keEC', 'SZB.keEC')


def group(folder, mods):
    """several texts one after the other in one module: every import once, the options once, each lift keeps its name space"""
    im, body = [], []
    for n in mods:
        for l in open(folder + '/' + n.replace('.', '/') + '.lean'):
            if l.startswith('import '):
                if l not in im: im.append(l)
            elif not l.startswith('set_option '): body.append(l)
    return ''.join(im) + HEAD + ''.join(body)


def unique(s, u):
    """u = 1, 2: a text with the tactic fastk imports FSTU.FastUniqV1, behind PLK.PairV3 (1) or in the first line (2)"""
    if u == '0' or not re.search(r'\bfastk\b', s) or re.search(r'^import FSTU[.]FastUniqV1$', s, re.M): return s
    return 'import FSTU.FastUniqV1\n' + s if u == '2' else s.replace('import PLK.PairV3\n', 'import PLK.PairV3\nimport FSTU.FastUniqV1\n', 1)


def cut(kit, tool, *a, log):
    return subprocess.run([sys.executable, '-I', kit + '/cut/' + tool + '.py'] + list(a), stdout=open(log, 'w'), stderr=subprocess.STDOUT, env=dict(PATH=os.environ['PATH'], PYTHONHASHSEED='0')).returncode


def search(kit, certs, work, job, lifts, keys, edition, cpu, pool=0, limit=None, store=None):
    """runs the writer; its texts lie below work/t afterwards; returns [[certificate and zero, lift, module or -, words], ..]; store = folder where the helpers keep their answers"""
    T = work + '/t'; shutil.rmtree(work, ignore_errors=True)
    for d in ('/tmp', '/t', '/cache'): os.makedirs(work + d)
    v = edition['writer']
    env = dict(PATH=os.environ['PATH'], HOME=work, LANG='C.UTF-8', PYTHON=sys.executable, PYTHONPATH=kit + '/ka/py', PK_CFROOT=kit + ('/kbo' if edition.get('old') else '/kb'), TMPDIR=work + '/tmp', PGFILE=work + '/progress.tsv',
               OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', BLK_ORD='4', SA2EB_NODC='1', PK_RS='1', PK_FASTK='1', PYTHONDONTWRITEBYTECODE='1', PK_MODBASE='NPKH2.' + job, PK_SZ='1' if edition.get('sz') else '0', PK_CFCACHEDIR=store or work + '/cache')
    env.update(CPU[cpu]); env.update({k: x.replace('@KIT@', kit) for k, x in edition.get('env', {}).items()})
    if any('W192' in c for c, _ in lifts): env['PK_W'] = '192'; env['PYTHONPATH'] = kit + '/ka/pyw:' + kit + '/ka/py'      # certificates of width 192
    par = 0      # the writer's own way of sharing: at the first par cuts each half gets a process
    if pool and os.path.exists('%s/w/%sP.py' % (kit, v)): v += 'P'; env['PK_POOL'] = str(pool)
    elif 'PK_TOK' in env: env['PK_TOK'] = str(pool)      # these editions have a queue of their own: so many processes at most
    elif pool: par = pool.bit_length() - 1
    M = []
    for way in (['fr', 'cf'] if 'frcf' in keys else ['']):      # frcf: first with fresh records, and when that finds no tree, with the far leaves
        line = '%s/line%s.jsonl' % (work, way); q = {a: b for a, b in keys.items() if a != 'frcf'}
        if way: q[way] = 1
        half = pool.bit_length() if pool and 'fr' not in q else par      # a search with the far leaves alone (cf) knows no queue: the halves of the first cuts get processes of their own
        with open(line, 'w') as f:
            for c, l in lifts: f.write(json.dumps(dict(dict(c=c, lift=l, ok=True, lean1=True, leaves=1, tree=[['', 'SQ']]), **dict(dict(sqt=300000, par=half), **q))) + '\n')
        call = [sys.executable, '%s/w/%s.py' % (kit, v), kit + '/ka/ext/g1kit', kit + '/ka/ext/gkroot', certs, line]; found = lambda d: [l.rstrip('\n').split('\t') for l in open(d + '/EMIT_MANIFEST.tsv')] if os.path.exists(d + '/EMIT_MANIFEST.tsv') else []
        subprocess.run(call + [T], env=env, stdin=subprocess.DEVNULL, stdout=open('%s/log%s.txt' % (work, way), 'w'), stderr=subprocess.STDOUT, timeout=limit); M = found(T); left = [c for c in M if c[2] == '-']
        if edition.get('again') and left:      # the early editions: lifts without a text once more with a finer tree
            open(work + '/again.tsv', 'w').write(''.join('%s\t-\t%s\n' % (c[0], c[1]) for c in left)); Z = T + '/again'
            subprocess.run(call + [Z, work + '/again.tsv'], env=dict(env, PK_FALL='9'), stdin=subprocess.DEVNULL, stdout=open(work + '/log_again.txt', 'w'), stderr=subprocess.STDOUT, timeout=limit)
            new = {(c[0], c[1]): c for c in found(Z) if c[2] != '-'}; M = [new.get((c[0], c[1]), c) if c[2] == '-' else c for c in M]
            for d, _, F in os.walk(Z + '/NPKH2'):
                for y in F:
                    q = T + d[len(Z):]; os.makedirs(q, exist_ok=True); os.path.exists(q + '/' + y) or shutil.copyfile(d + '/' + y, q + '/' + y)
        if M and M[-1][2] != '-': break
    last = [l.strip() for l in open('%s/log%s.txt' % (work, way)) if l.strip()][-1:] or ['nothing']
    got = {(c[0], c[1]): c for c in M}; return [[c, l, got[c, l][2] if (c, l) in got else '-', ' '.join(got[c, l][3:6]) if (c, l) in got else 'the writer stopped, its last line: ' + last[0]] for c, l in lifts]


def behind(kit, work, job, mods, steps, place, order=None, want=None):
    """the steps behind the writer. steps = 'u q f':
    u  the import of FSTU.FastUniqV1, see unique(); with g behind it (1g) before all cutting
    q  subtrees.py takes whole subtrees out of one large proof: its form and the number of leaves a part may have (subtrees2:200), or -; order: see there
    f  a tool that takes the fitted records with their tests out: m.. = from the writer's text when it is longer than 1.2 MB; g.. = from the module; a.. = from the module when it has more than 24 fitted records
       (weight 80) or is longer than 1.5 MB (weight 200); w.. = from the writer's text always, which then stays as it is written; behind the letter the edition and the weight (m3:80); w = the writer's text, uncut; - = no cutting"""
    u, q, f = steps.split(' '); w, b = job.split('.'); T = work + '/t'; E = place; shutil.rmtree(E, ignore_errors=True); R = {}
    for d, _, F in os.walk(T + '/NPKH2'):
        for y in F:
            if y.endswith('.lean'):
                r = d[len(T):]; os.makedirs(E + r, exist_ok=True); s = names(open(d + '/' + y).read()); open(E + r + '/' + y, 'w').write(unique(s, u[0]) if u.endswith('g') else s)
    open(E + '/mods.lst', 'w').write('\n'.join(mods) + '\n'); X = E + '/' + mods[0].replace('.', '/') + '.lean'; B = 'NPKHL' if re.search(r'^namespace NPKHL\.', open(X).read(), re.M) else 'NPKH2'; Q = '%s.%s.%s' % (B, w, b)
    found = None
    if q[:9] in ('subtrees2', 'subtrees3') and q[9] == ':': found = subtrees.cut(E, w, b, int(q[10:]), int(q[8]), order, want)
    elif q != '-': cut(kit, q.split(':')[0], E, w, b, q.split(':')[1], log=E + '/q.log')
    if f[0] == 'm' and os.path.getsize(X) > 1200000:
        d = E + '/frs'; os.makedirs(d)
        if cut(kit, 'records' + f[1], X, d, Q, f.split(':')[1], log=E + '/f.log') == 0 and os.path.exists(d + '/' + b + 'Q01.lean'):
            for y in os.listdir(d): os.replace(d + '/' + y, X if y == b + '.lean' else os.path.dirname(X) + '/' + y)
    for d, _, F in os.walk(E + '/NPKH2'):
        for y in F:
            if re.fullmatch(re.escape(b) + r'[PQRS]\d+\.lean', y): R[('NPKHR' if y.startswith(b + 'R') else B) + '.%s.%s' % (w, y[:-5])] = open(d + '/' + y).read()
    own = f[0] == 'w'; top = open(X).read() if own else group(E, [l.strip() for l in open(E + '/mods.lst') if l.strip()]); g = None
    if own and len(f) > 1: g = (f[1], ['80', '900'] if f[1] == '4' else ['80'])
    if f[0] == 'g': g = (f[1], [f.split(':')[1]])
    if f[0] == 'a': g = (f[1], ['80']) if len(re.findall(r'_hc : checkE', top)) > 24 else (f[1], ['200']) if len(top.encode()) > 1500000 else None
    R[Q] = top
    if g:
        d = E + '/cut'; os.makedirs(d); y = X
        if not own: y = E + '/' + b + '.lean'; open(y, 'w').write(top)
        if cut(kit, 'records' + g[0], y, d, Q, *g[1], log=E + '/c.log') == 0:
            for y in os.listdir(d):
                if y.endswith('.lean'): R['%s.%s.%s' % (B, w, y[:-5])] = open(d + '/' + y).read()
    for i, m in enumerate(mods, 1): R['%s_s%d' % (Q, i)] = group(E, [m])      # a lift that got a module of its own; only a few jobs have these
    return (R if u.endswith('g') else {n: unique(s, u) for n, s in R.items()}), found


def write(kit, certs, work, job, lifts, keys, edition, cpu, steps, pool=0, order=None, answers=()):
    store = None
    if answers:      # an earlier edition had tried the same lift that day, and these answers of its helpers were still there: [[lift, question, answer], ..]
        store = work + '.store'; shutil.rmtree(store, ignore_errors=True); os.makedirs(store)
        for n, h, r in answers: open('%s/%s.jsonl' % (store, n), 'a').write(json.dumps(dict(h=h, r=r)) + '\n')
    M = search(kit, certs, work, job, lifts, keys, edition, cpu, pool, None, store); mods = [m[2] for m in M if m[2] != '-']
    return (behind(kit, work, job, mods, steps, work + '/v', order)[0] if mods else {}), [m[:2] + [m[3]] for m in M if m[2] == '-']
