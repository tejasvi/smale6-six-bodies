#!/usr/bin/env python3
"""make_job.py MODULE OUT KIT DATA CERTS: writes the Lean text of MODULE (and of every other module of the same job) below OUT.
CERTS = folders with the texts of the certificates, colon between them, asked in this order: <folder>/MixPairCert/pk<batch>/K....lean, and the numbers of its zero pairs out of the bundle
<folder>/MixPairCert/pk<batch>B/DB_<n>.lean (or out of a text K....D.lean beside the certificate, when there is one).


A module name NPKH2.<wave>.<batch>_<nn><letter>[_g<k> | _c<k>[Q<nn>]] (or without a letter: [_g<k> | _b<k>[P<nn>]]) stands for one job: a short list of lifts of pair certificates.
For every lift the writer searches a tree of boxes and writes a text of its own; then the texts are put together:
  <job><letter>, <job><letter>_g1, ..   several small texts one after the other, up to 400 kB a module
  <job><letter>_c1, ..                  one large text (above 300 kB), cut into a top and parts _c1Q01, _c1Q02, ..
The letter names the edition: n = writer_b, m = writer_a, x = writer_a and one import line more where the text calls the tactic fastk.
Without a letter = writer_c, the earliest: the texts of the job in one module, or divided as the last column of the table says (<job>, <job>_g1, .., and a long text by itself as <job>_b<k> with the parts _b<k>P01, ..).
y, w = writer_d, the lifts of a job whose certificate has the width 192 (names as for x and m). z = one heavy lift: writer_e (width 160) or writer_f (width 192);
its modules are <job>z, zP<nn>, zQ<nn>, in the package NPKHL when the text rests on a narrow record of the pair, whose numbers are NPKHR.<..>zR<nn>.
Column 4 of the table is a short code of the settings of a job: 1 = very large texts were allowed; s = the search could close a box by a leaf of the kind "sizes" (it was on where a certain module was at hand);
a, b, d = the processor (y, w, z fit numbers with a linear algebra library, and the last digits hang on it; see CPU below); - = none of these."""
import sys, os, re, json, subprocess, io, itertools

MOD, OUT, KIT, DATA, CERTS = sys.argv[1:6]
m = re.match(r'^NPKH[2LR]\.(nr[a-z]*\d+)\.([A-Za-z0-9]+)_(\d+)([xmnywz]?)((?:_[gcsb]\d+)?(?:[QPR]\d+)?)$', MOD)
if not m: sys.exit('not a module of this program: ' + MOD)
wave, batch, job, let = m[1], m[2], m[2] + '_' + m[3], m[4]


def job_line():
    f = os.path.join(DATA, 'jobs.tsv.zst')
    p = subprocess.Popen(['zstd', '-dcq', f], stdout=subprocess.PIPE) if os.path.exists(f) else None
    for l in (io.TextIOWrapper(p.stdout) if p else open(os.path.join(DATA, 'jobs.tsv'))):
        if l.startswith(wave + '\t' + job + '\t' + (let or '-') + '\t'):
            if p: p.kill()
            c = l.rstrip('\n').split('\t'); return c[3], c[4].split(' '), {int(k[1:]): int(v) for k, v in (z.split(':') for z in c[5].split(',') if ':' in z)} if let else c[5]
    sys.exit('no line for ' + MOD)


kind, lifts, parts = job_line(); kind = os.environ.get('SETTING', kind); big_ok = '1' in kind; J = []   # parts: number of parts of every long proof of this job, by its number
for s in lifts:
    c, t = s.rsplit(':', 1) if ':' in s else ('MixPairCert.pk' + batch + '.' + s[:-1], s[-1])
    if (c, t) not in J: J.append((c, t))
D = os.path.join(OUT, '.job', wave + '.' + job + let); T = os.path.join(D, 'texts'); os.makedirs(T, exist_ok=True); os.makedirs(os.path.join(D, 'tmp'), exist_ok=True)
line = os.path.join(D, 'line.jsonl')
CPU = dict(a=dict(OPENBLAS_CORETYPE='SkylakeX'),                                  # made on an AMD processor with AVX-512
           b=dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048'),         # made on an Intel processor with AVX-512
           d=dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'))   # made without AVX-512
CPU = next((CPU[k] for k in kind if k in CPU), {})
w192 = lambda c: 'W192' in c.split('.')[2]
wide = any(w192(c) for c, t in J); TIME = float(os.environ.get('TIME', '16'))   # all time limits this many times as long as in our own runs; more on a slow or crowded machine
with open(line, 'w') as f:
    for c, t in J:
        if let in ('x', 'm', 'n') and w192(c) or let in ('y', 'w') and wide and not w192(c): continue
        d = dict(c=c, lift=t, ok=True, lean1=True, leaves=1, tree=[['', 'SQ']], fr=1, cf=1, gd=27, gst=3, gmx=3, sqt=240 * TIME, par=0)
        if not let: d = dict(c=c, lift=t, ok=True, lean1=True, leaves=1, kinds={'SQ': 1}, tree=[['', 'SQ']])
        elif let in ('x', 'm'): d['tok'] = 0
        elif let in ('y', 'w'): d.update(gd=45, sqt=900 * TIME, par=1)
        elif let == 'z': d.update(gd=45, sqt=1500 * TIME, par=4)
        f.write(json.dumps(d) + '\n')
open(os.path.join(D, 'empty'), 'w').close()

SRC = os.path.join(D, 'certs')   # the certificates of this job alone: each text and beside it its numbers
for c in dict.fromkeys(c for c, t in J):
    x, y = c.split('.')[1:3]; q = os.path.join('MixPairCert', x, y); z = 'namespace MixPairCert.%s.%s\n' % (x, y)
    r = next((r for r in CERTS.split(':') if os.path.exists(os.path.join(r, q + '.lean'))), None)
    if r is None: sys.exit('no text of the certificate MixPairCert.%s.%s below %s' % (x, y, CERTS))
    a = open(os.path.join(r, q + '.lean')).read(); b = None
    if os.path.exists(os.path.join(r, q + 'D.lean')): b = open(os.path.join(r, q + 'D.lean')).read()
    for r in CERTS.split(':') if b is None else ():
        B = os.path.join(r, 'MixPairCert', x + 'B')
        for f in sorted(os.listdir(B)) if os.path.isdir(B) else ():
            if not re.match(r'DB_\d+\.lean$', f): continue
            u = open(os.path.join(B, f)).read()
            if z in u: b = z + u.split(z, 1)[1].split('\nnamespace ', 1)[0]; break
        if b: break
    if b is None: sys.exit('no numbers of the certificate MixPairCert.%s.%s: neither in a bundle MixPairCert/%sB/DB_<n>.lean nor in %sD.lean' % (x, y, x, y))
    os.makedirs(os.path.join(SRC, 'MixPairCert', x), exist_ok=True)
    for e, u in (('.lean', a), ('D.lean', b)): open(os.path.join(SRC, q + e), 'w').write(u)
env = dict(PATH=os.environ.get('PATH', '/usr/bin:/bin'), HOME=D, LANG='C.UTF-8', PYTHON=sys.executable, PYTHONPATH=KIT + '/ka/py', PK_CFROOT=KIT + '/kb', TMPDIR=D + '/tmp', PGFILE=D + '/empty', PK_PARTS='0',
           OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', BLK_ORD='4', SA2EB_NODC='1', PK_RS='1', PK_FASTK='1', PK_SZ='1' if 's' in kind else '0', PYTHONDONTWRITEBYTECODE='1')
for k in ('LD_LIBRARY_PATH', 'CORE_LOADER'):
    if k in os.environ: env[k] = os.environ[k]
if let in ('x', 'm'): env.update(PK_GCD='6', PK_GCR='0.03', PK_AGAIN='0')
if let in ('y', 'w', 'z'):
    env.update(CPU, PK_W='192' if wide else '160', PK_ROWS='1', PK_TPLEAF3=KIT + '/kb/pm/tpq/ep/tp_leaf_multi_v1.py')
    if wide or let != 'z': env['PYTHONPATH'] = KIT + '/ka/pyw:' + KIT + '/ka/py'
    if let == 'z': env.update(PK_PFD='3', PK_MODBASE='NPKH2.%s.%s%s' % (wave, job, let), PK_PARTS='16', PGFILE=D + '/progress.tsv')
    else: env.update(PK_TPT='0.35', PK_TOK='8', PK_SZ='1')
else: env.update(CPU)
if not let: env.update(PK_SZ='1', PK_YN='1', PK_YE='3e-2', PK_YD='4', NK_D='12', NK_R0='2', PK_SQTIME=str(1200 * TIME))
w = subprocess.run([sys.executable, KIT + {'n': '/writer_b.py', '': '/writer_c.py', 'y': '/writer_d.py', 'w': '/writer_d.py', 'z': '/writer_f.py' if w192(J[0][0]) else '/writer_e.py'}.get(let, '/writer_a.py'), KIT + '/ka/ext/g1kit', KIT + '/ka/ext/gkroot', SRC, line, T], env=env, stdin=subprocess.DEVNULL, stdout=open(D + '/log.txt', 'w'), stderr=subprocess.STDOUT)

M = {}
if os.path.exists(T + '/EMIT_MANIFEST.tsv'):
    for l in open(T + '/EMIT_MANIFEST.tsv'):
        c = l.rstrip('\n').split('\t')
        if len(c) > 5: M[c[0], c[1]] = c
path = lambda n: T + '/' + n.replace('.', '/') + '.lean'
size = lambda n: os.path.getsize(path(n)) / 1000 if os.path.exists(path(n)) and os.path.getsize(path(n)) > 400 else None


def group(mods):
    im, body = [], []
    for n in mods:
        for l in open(path(n)):
            if l.startswith('import '):
                if l not in im: im.append(l)
            elif not l.startswith('set_option '): body.append(l)
    return ''.join(im) + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' + ''.join(body)


dst = os.path.join(OUT, 'NPKH2', wave); done = []
if let != 'z': os.makedirs(dst, exist_ok=True)


def end(left, extra=''):
    why = set()
    for k in left:
        t = ' '.join(M[k][5:]) if k in M else ''
        why.add('over its time limit: please again with a larger TIME' if 'time' in t.lower() else 'the search found no tree: ' + t.strip()[:80] if t.strip() and w.returncode == 0 else 'a helper program ended early, perhaps for want of memory (see log.txt of the job)')
    print('%s.%s%s: %d lifts, %d with a text, modules %s%s%s' % (wave, job, let, len(J), len(J) - len(left), ' '.join(done), ', without a text: %d (%s)' % (len(left), '; '.join(sorted(why))) if left else '', extra))
    sys.exit(0 if os.path.exists(os.path.join(dst, MOD.split('.', 2)[2] + '.lean')) else 3)


if not let:   # writer_c: the texts of a job in one module, or divided as the table says: t=1+2 (the module of the job itself holds lifts 1 and 2), g1=3+4 (<job>_g1), b7:41=5 (lift 5 by itself: <job>_b7 and 41 parts of 160 kB; b3:4/b1=1: the four parts are called <job>_b3P.., the closing text <job>_b1)
    have = lambda k: k in M and M[k][2] != '-'; odd = ''
    for e in (parts or 't=' + '+'.join(str(i) for i, k in enumerate(J, 1) if have(k))).split(','):
        n, w = e.split('='); n, _, k = n.partition(':'); k, _, top = k.partition('/'); w = [J[int(i) - 1] for i in w.split('+') if i]; mods = [M[x][2] for x in w if have(x)]
        if not mods or len(mods) != len(w): continue
        name = job + ('' if n == 't' else '_' + n)
        if k:
            r = subprocess.run([sys.executable, KIT + '/cut_parts.py', path(mods[0]), 'NPKH2.%s.%s' % (wave, name), OUT, '160'], stdout=subprocess.PIPE, text=True).stdout.split(); done += [x.split('.', 2)[2] for x in r]
            if len(r) != int(k): odd = '; the numbers of parts do not fit the table'
            if r: os.replace(path(mods[0]) + '.top', path(mods[0]))
        name = job + '_' + top if top else name; open(os.path.join(dst, name + '.lean'), 'w').write(group(mods)); done.append(name)
    end([k for k in J if not have(k)], odd)

if let == 'z':   # one lift: its parts P and records R as they are written, the end text cut into Q parts; the package by the name space of the end text
    fs = [os.path.join(d, f) for d, _, F in os.walk(os.path.join(T, 'NPKH2')) for f in F if f.endswith('.lean')]
    x = [f for f in fs if not re.search(r'[PR]\d+\.lean$', f)]; E = os.path.join(D, 'end'); os.makedirs(E, exist_ok=True)
    if not x: end(J)
    B = 'NPKHL' if re.search(r'^namespace NPKHL\.', open(x[0]).read(), re.M) else 'NPKH2'; n = job + let
    r = subprocess.run([sys.executable, KIT + '/cut_text.py', x[0], E, '%s.%s.%s' % (B, wave, n), '80'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode: open(os.path.join(E, n + '.lean'), 'w').write(open(x[0]).read())
    for f in sorted([f for f in fs if re.search(r'[PR]\d+\.lean$', f)] + [os.path.join(E, f) for f in os.listdir(E) if f.endswith('.lean')]):
        u = open(f).read(); b = os.path.basename(f)[:-5]; k = 'NPKHR' if re.match(re.escape(n) + r'R\d', b) else B
        if re.search(r'\bfastk\b', u) and not re.search(r'^import FSTU\.FastUniqV1', u, re.M): u = 'import FSTU.FastUniqV1\n' + u
        q = os.path.join(OUT, k, wave); os.makedirs(q, exist_ok=True); open(os.path.join(q, b + '.lean'), 'w').write(u); done.append(k + '..' + b)
    print('%s.%s: one lift, modules %s' % (wave, n, ' '.join(done))); sys.exit(0 if os.path.exists(os.path.join(OUT, *MOD.split('.', 2)) + '.lean') else 3)

small, large, left = [], [], []
for k in J:
    c = M.get(k)
    if c is None or c[2] == '-' or size(c[2]) is None: left.append(k); continue
    if let in ('x', 'y'):
        if let == 'x' and not w192(k[0]) and c[3].isdigit() and int(c[3]) > (12000 if big_ok else 1500): left.append(k); continue
        u = open(path(c[2])).read()
        if re.search(r'\bfastk\b', u) and 'import FSTU.FastUniqV1' not in u:
            L = u.split('\n'); i = max(i for i, z in enumerate(L) if z.startswith('import ')); L.insert(i + 1, 'import FSTU.FastUniqV1'); open(path(c[2]), 'w').write('\n'.join(L))
    (large.append((float(c[5]) if re.match(r'^[\d.]+$', c[5]) else 0.0, c[2])) if size(c[2]) > 300 else small.append((size(c[2]), c[2])))
cur, z, q = [], 0.0, 0


def flush():
    global q
    if cur:
        n = job + let + ('' if q == 0 else '_g%d' % q); open(os.path.join(dst, n + '.lean'), 'w').write(group(cur)); done.append(n); q += 1


for s, n in small:
    if cur and z + s > 400: flush(); cur = []; z = 0.0
    cur.append(n); z += s
flush()


def cut(n, b, where, w='80'):
    os.makedirs(where, exist_ok=True)
    r = subprocess.run([sys.executable, KIT + '/cut_text.py', path(n), where, 'NPKH2.%s.%s' % (wave, b), w], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode: print('not cut: ' + n + ' ' + r.stdout.strip()[-200:]); return None
    return len([f for f in os.listdir(where) if f.startswith(b + 'Q')])


# A lift that needs almost the whole time allowed may be closed on one machine and not on another; then the numbers of the later ones differ.
# The table says how many parts each long proof has; the lifts that do not fit are left out, the slowest first.
# The first jobs were cut into parts of weight 40, all later ones into parts of weight 80; that too can be seen from the numbers.
out = set(); width = '80'
if large and parts:
    got = {w: [cut(n, 't%d' % i, os.path.join(D, 'try%s_%d' % (w, i)), w) for i, (s, n) in enumerate(large)] for w in ('80', '40')}
    fits = lambda w, keep: all(k <= len(keep) and got[w][keep[k - 1]] == v for k, v in parts.items())
    for d, w in itertools.product(range(0, min(len(large), 4) + 1), ('80', '40')):
        best = [c for c in itertools.combinations(range(len(large)), d) if fits(w, [i for i in range(len(large)) if i not in c])]
        if best: out = set(max(best, key=lambda c: sum(large[i][0] for i in c))); width = w; break
    else: print('the numbers of parts do not fit the table')
for i, (s, n) in enumerate([x for k, x in enumerate(large) if k not in out], 1):
    b = '%s%s_c%d' % (job, let, i)
    if cut(n, b, dst, width) is not None: done.append(b)
if out: print('left out, not closed in time when the files were made: ' + ' '.join(large[i][1] for i in sorted(out)))
end(left)
