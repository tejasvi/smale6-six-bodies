#!/usr/bin/env python3
"""tilt.py: one certificate of tilted boxes -> its Lean text.

A module E1L2KC.<space>.<root>.M<k>c<i> (or RTKC.KT, RTKC.KG in place of E1L2KC.<space>) holds one certificate.  Its text comes in two steps:
  1. a search program (C++, engines/) covers both sides (S and N) of the certificate with tilted boxes and writes one row a side,
  2. a text maker (Python, text/) writes the two rows as a Lean file.
recipes.tsv names for every module the search (engine, options, order of tries), the text maker and the word length of the kit.
"""
import os, re, subprocess, hashlib, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
C0 = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 spv=0 rsv=.003 top=.97 dep=60 aff=3 verb=2 '
C1 = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 '
F = 'hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 '
G = F + 'gv=2 lvp=1 mrk=1 mir=1 '
SI = 'siz=1 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1 ocr=.3'
FB = C1 + 'siz=1 hv=1 hvp=20 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1 ocr=.3'
FQ = C1 + 'siz=1 hv=1 hvp=20 mgn=1.03 mgq=2 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1 ocr=.3'
FR = C1 + 'siz=1 hv=1 hvp=20 mgn=1.03 mgq=2 spv=1 gv=2 lvp=1 mrk=1 mir=1 ocr=.3'
L4 = ['crat=.4 trs=1 rdep=16 pbud=20000', 'crat=.4 rdep=16 pbud=20000', 'crat=.4 trs=1 rdep=22 pbud=60000', 'crat=.4 rk=1 trs=1 rdep=32 pbud=300000']
ST = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 siz=1 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 '
K10 = 'siz=1 rdep=22 pbud=150000 ' + G + 'sq=1 ocr=.3 trs=1'

# search: name -> (engine, order, common options, tries [(options, RCM; empty = the engine's own value)])
#   both   both sides in one run; the first try that closes both counts
#   first  each side by itself; the first try that closes it counts
#   tree   side S alone, a tree of boxes with exact numbers (Python)
#   best   each side by itself; tries go on while the side is open (hx: a second try also when the price is above 600), the cheapest closed row counts
def _s(engine, order, common, tries): return engine, order, common, [t if isinstance(t, tuple) else (t, '1.01') for t in tries]
SEARCH = {
    'p5':    _s('tiltP5', 'both', C0, [('siz=1 rdep=16 pbud=20000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1', '')]),
    'p7':    _s('tiltP7', 'both', C0, [('siz=1 rdep=16 pbud=20000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 ocr=.3', '')]),
    'p8':    _s('tiltP8', 'both', C0, [('siz=1 rdep=16 pbud=60000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 ocr=.3 mgq=1.2', '')]),
    'p5a':   _s('tiltP7', 'both', C0, [('siz=1 rdep=16 pbud=20000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1', '')]),
    'p8a':   _s('tiltP9', 'both', C0, [('siz=1 rdep=16 pbud=60000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 ocr=.3 mgq=1.2', '')]),
    'p9':    _s('tiltP9', 'both', C0, [('siz=1 rdep=16 pbud=60000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 ocr=.3', '')]),
    'p9r':   _s('tiltP9', 'both', C0, ['siz=1 rdep=16 pbud=60000 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 ocr=.3']),
    'p10':   _s('tiltP10', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G]),
    'p12':   _s('tiltP12', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G]),
    'p13':   _s('tiltP13', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G + 'sq=1 ocr=.3']),
    'p13w':  _s('tiltP13', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G.replace('mgn=1.03', 'mgn=1.08') + 'sq=1 ocr=.3']),
    'p13d':  _s('tiltP13', 'both', C0, ['siz=1 rdep=24 pbud=200000 ' + G + 'sq=1 ocr=.3 trs=1']),
    'p13e':  _s('tiltP13', 'both', C0, [(SI + ' trs=1 rdep=26 pbud=300000', '1.01')]),
    'p13m':  _s('tiltP13', 'both', C0, [('siz=1 rdep=20 pbud=100000 ' + G.replace('mgn=1.03', 'mgn=1.05') + 'sq=1 ocr=.3', '1.03')]),
    'p13n':  _s('tiltP13', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G + 'sq=1 ocr=.3 mgl=1.25 mgh=1.25 mgf=1.25 mgw=1.5']),
    'mr':    _s('foldmr', 'both', C0, ['siz=1 rdep=24 pbud=100000 ' + G]),
    'x':     _s('foldx', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G + 'sq=1 ocr=.3']),
    'xk':    _s('foldx', 'both', C0, [K10]),
    'xd':    _s('foldx', 'both', C0, ['siz=1 rdep=24 pbud=200000 ' + G + 'sq=1 ocr=.3 trs=1']),
    'xr':    _s('foldx', 'both', C0, ['siz=1 rk=1 rdep=32 pbud=400000 ' + G + 'sq=1 ocr=.3']),
    't':     _s('foldt', 'both', C0, ['siz=1 rdep=20 pbud=100000 ' + G + 'sq=1 ocr=.3']),
    'n4':    _s('foldn', 'best', FB, L4),
    't4':    _s('foldt', 'best', FB, L4),
    'f4':    _s('fold16', 'best', FQ, L4),
    'e4':    _s('fold18', 'best', FR, ['crat=.4 sq=0 rk=1 rdep=32 pbud=400000', 'crat=.4 sq=1 rk=1 rdep=32 pbud=400000', 'crat=.4 sq=0 trs=1 rdep=26 pbud=300000']),
    'hx':    _s('fold16', 'hx', FQ, ['crat=.4 rdep=20 pbud=100000', 'crat=.4 rk=1 sq=0 rdep=32 pbud=400000', 'crat=.4 rk=1 rdep=32 pbud=400000', 'crat=.4 sq=0 trs=1 rdep=26 pbud=400000', ('crat=.4 rk=1 rdep=32 pbud=400000', '1.5'), ('crat=.4 rk=1 sq=0 rdep=32 pbud=400000', '2.2')]),
    'f1':    _s('fold16', 'first', C1 + SI, ['trs=1 rdep=16 pbud=20000', 'trs=1 rdep=22 pbud=60000', 'rk=1 trs=1 rdep=32 pbud=300000', 'rk=1 trs=0 rdep=32 pbud=300000']),
    'e1':    _s('fold18', 'first', C1 + SI, ['trs=1 rdep=16 pbud=20000', 'rk=1 trs=0 rdep=32 pbud=300000', 'rk=1 trs=1 rdep=32 pbud=300000', 'trs=1 rdep=22 pbud=60000']),
    's3':    _s('fold16', 'both', C0, [K10]),
    's6':    _s('fold16', 'both', ST + 'sq=1 ocr=.3', ['trs=1 rdep=22 pbud=60000', 'trs=1 rk=1 rdep=32 pbud=300000', 'trs=0 rk=1 rdep=32 pbud=300000']),
    's12':   _s('fold16', 'both', ST + 'ocr=.3', ['sq=1 trs=0 rk=1 rdep=32 pbud=400000', 'sq=0 trs=1 rdep=26 pbud=400000']),
    'v7b':   _s('fold16', 'both', C1 + SI, ['sq=0 rk=1 trs=0 rdep=32 pbud=400000', 'sq=0 trs=1 rdep=26 pbud=300000']),
    'v7c':   _s('fold16', 'both', C1 + SI, ['rk=1 trs=0 rdep=32 pbud=400000']),
    'v7d':   _s('fold16', 'both', C1 + SI, ['rk=1 rdep=32 pbud=300000']),
    'k7':    _s('fold16', 'both', C1 + SI, ['trs=1 rk=1 rdep=32 pbud=300000']),
    'k16b':  _s('fold16', 'both', C1 + SI, ['trs=1 rdep=26 pbud=300000']),
    'k16r':  _s('fold16', 'both', C1 + SI, ['trs=0 rk=1 rdep=32 pbud=300000']),
    'f1b':   _s('fold16', 'first', C1 + SI, ['trs=1 rdep=16 pbud=20000', 'rk=1 trs=0 rdep=32 pbud=300000', 'rk=1 trs=1 rdep=32 pbud=300000', 'trs=1 rdep=22 pbud=60000']),
    'te':    _s('foldt', 'both', C0, [SI + ' trs=1 rdep=26 pbud=300000']),
    'v8a':   _s('fold16', 'first', ST + 'ocr=.3', [('sq=1 trs=1 rdep=22 pbud=60000', '1.01'), ('sq=1 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=0 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.5'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.8'), ('sq=1 rk=1 trs=1 rdep=32 pbud=300000', '1.01'), ('sq=0 trs=1 rdep=26 pbud=300000', '1.01')]),
    'v8b':   _s('fold16', 'first', ST + 'ocr=.3', [('sq=1 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=0 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=1 rk=1 trs=0 rdep=32 pbud=200000', '1.5'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.5'), ('sq=1 rk=1 trs=1 rdep=32 pbud=300000', '1.01'), ('sq=0 trs=1 rdep=26 pbud=300000', '1.01')]),
    'v8c':   _s('fold16', 'first', ST + 'ocr=.3', [('sq=1 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=0 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.5'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.01'), ('sq=1 trs=1 rdep=22 pbud=60000', '1.8'), ('sq=1 rk=1 trs=1 rdep=32 pbud=300000', '1.01'), ('sq=0 trs=1 rdep=26 pbud=300000', '1.01')]),
    'v8d':   _s('fold16', 'first', ST + 'ocr=.3', [('sq=1 trs=1 rdep=16 pbud=20000', '1.5'), ('sq=1 trs=1 rdep=16 pbud=20000', '2.2'), ('sq=1 trs=1 rdep=16 pbud=20000', '1.8'), ('sq=0 rk=1 trs=0 rdep=32 pbud=100000', '1.5'), ('sq=0 rk=1 trs=0 rdep=32 pbud=400000', '1.01'), ('sq=1 trs=1 rdep=16 pbud=20000', '3'), ('sq=1 rk=1 trs=0 rdep=32 pbud=400000', '1.5')]),
    'xt':    _s('foldx', 'both', C0, ['rsc=3 trs=1 rdep=20 pbud=60000 siz=1 ' + G + 'sq=0 ocr=.3']),
    'xu':    _s('foldx', 'both', C0, ['rsc=3 trs=1 rdep=26 pbud=400000 siz=1 ' + G + 'sq=0 ocr=.3']),
    'xv':    _s('foldx', 'both', C0, ['rsc=3 trs=1 rdep=26 pbud=400000 siz=1 ' + G.replace('mgn=1.03', 'mgn=1.05') + 'sq=0 ocr=.3']),
    'ex':    ('ex_1/ex_tree_v1.py', 'tree', 'NMAX=150000 DMAX=60', [('', '')]),
    'ey':    ('ey_1/ey_tree_v1.py', 'tree', 'NMAX=20000 DMAX=60', [('', '')]),
    'pl':    ('pl_1/pol_tree_v1.py', 'tree', 'NMAX=60000 DMAX=60', [('', '')]),
    's14':   _s('fold16', 'both', ST + 'ocr=.3', ['sq=1 trs=1 rdep=22 pbud=60000', 'sq=1 trs=0 rk=1 rdep=32 pbud=400000', 'sq=0 trs=1 rdep=26 pbud=400000', 'sq=0 trs=0 rk=1 rdep=32 pbud=400000']),
}

# certificates at t = 0: eight settings one after the other, and three levels of reserve (a higher level where the kernel had refused a box)
SETS = ['crat=.4 ocr=.3 trs=0 rdep=22 pbud=8000', 'crat=0 ocr=0 trs=0 rdep=22 pbud=8000', 'crat=.4 ocr=.3 trs=1 balw=4 rdep=22 pbud=8000', 'crat=0 ocr=0 trs=1 balw=4 rdep=24 pbud=20000', 'crat=.4 ocr=.3 trs=0 balw=3 rdep=26 pbud=40000', 'crat=.6 ocr=.5 trs=0 rdep=26 pbud=40000', 'crat=0 ocr=0 trs=0 balw=4 mgn=1.02 rdep=26 pbud=60000', 'crat=.4 ocr=.3 trs=0 rdep=26 pbud=40000 alt=6 altb=3000']
LEVEL = ['', ' mgn=1.10 mgl=1.6 mgh=1.6 mgf=1.6 mgw=2 rsv=.008', ' mgn=1.25 mgl=2.2 mgh=2.2 mgf=2.2 mgw=2.8 rsv=.02']
for i, l in enumerate(LEVEL):
    B0 = C0 + 'rsc=3 siz=1 hv=1 hvp=20 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=0'
    SEARCH['b%d' % i] = _s('foldb', 'first', B0, [x + l for x in SETS[:7]]); SEARCH['c%d' % i] = _s('foldb', 'first', B0, [x + l for x in SETS])


PACKAGE = {'KT': 'RTKC', 'KG': 'RTKC'}      # the name spaces of the package RTKC; all others belong to E1L2KC


def cpu():
    s = open('/proc/cpuinfo').read(20000)
    return 'v4' if ' avx512f' in s and ' avx512dq' in s else 'v3'


def lines_of(name, store):
    """the input line of a certificate (side S; the line of side N differs in the letter alone)"""
    import bisect
    ix = getattr(lines_of, 'ix', None)
    if ix is None: ix = lines_of.ix = [l.rstrip('\n').split('\t') for l in open(os.path.join(store, 'index.tsv'))]
    k = bisect.bisect_left(ix, [name, '']); fn = ix[k][1] if k < len(ix) and ix[k][0] == name else None
    if fn is None: raise KeyError('no input lines for ' + name)
    p = os.path.join(store, fn)
    if os.path.exists(p): f = open(p, 'rb')
    else: f = subprocess.Popen(['zstd', '-dcq', p + '.zst'], stdout=subprocess.PIPE).stdout
    key = name.encode() + b' '; got = [l for l in f if l.startswith(key)]
    return got


def get(search):
    """a search by its name; name+option=value_option=value is the same search with these options behind its own"""
    if search in SEARCH: return SEARCH[search]
    b, x = search.split('+', 1); e, order, common, tries = SEARCH[b]; return e, order, common + ' ' + x.replace('_', ' '), tries


def rows(srch, name, wd, eng, charts, variant, limit=None):
    """runs the search SEARCH[srch]; True when both sides are closed (rows in wd/rows.tsv, inputs in wd/in.txt)"""
    e, order, common, tries = get(srch); empty = os.path.join(wd, 'empty.txt'); open(empty, 'w').close()
    out = os.path.join(wd, 'rows.tsv'); inp = os.path.join(wd, 'in.txt')
    def run(cert, dest, opts, rcm):
        exe = os.path.join(eng, '%s_%s' % ('foldc' if ' alt=' in ' ' + opts else e, variant))
        env = dict(os.environ, OMP_NUM_THREADS='1', OMP_STACKSIZE='256M', MALLOC_ARENA_MAX='1', NDIR='384'); env.pop('RCM', None)
        if rcm: env['RCM'] = rcm
        cmd = 'ulimit -s unlimited 2>/dev/null || ulimit -s 1000000; exec "$0" "$@"'
        r = subprocess.run(['bash', '-c', cmd, exe, charts, empty, dest, 'cert=' + cert] + common.split() + opts.split(), env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=limit)
        if r.returncode: raise RuntimeError('search ended with code %d' % r.returncode)
    def price(p):
        for l in open(p, encoding='latin-1'):      # the row of a side that stays open can hold bytes that are no text
            w = l.split('\t')
            if len(w) > 5 and w[4] == 'closed': return float(w[5].split()[1])
        return 1e9
    if order == 'tree':
        one, tr = os.path.join(wd, 's.txt'), os.path.join(wd, 'tr.tsv'); open(one, 'wb').write(open(inp, 'rb').readline())
        if os.path.exists(tr): os.remove(tr)
        r = subprocess.run(['python3', '-B', os.path.join(HERE, 'text', e), one, tr, '1'] + common.split(), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=limit); return r.returncode == 0 and os.path.getsize(tr) > 0
    if order == 'both':
        for o, rcm in tries:
            open(out, 'w').close(); run(inp, out, o, rcm); r = [l.split('\t', 5) for l in open(out, encoding='latin-1')]
            if len(r) == 2 and all(x[4] == 'closed' for x in r): return True
        return False
    sides = dict(zip('SN', open(inp, 'rb').read().split(b'\n'))); res = []
    for sd in 'SN':
        one = os.path.join(wd, 'in_' + sd); open(one, 'wb').write(sides[sd] + b'\n'); best, row = 1e9, None
        for t, (o, rcm) in enumerate(tries):
            if order != 'first' and t and not (best > 1e8 or (order == 'hx' and t == 1 and best > 600)): continue
            d = os.path.join(wd, 'r_%s_%d' % (sd, t)); run(one, d, o, rcm); k = price(d)
            if k < best: best, row = k, open(d, encoding='latin-1').readline()
            if order == 'first' and row: break
        if row is None: return False
        res.append(row)
    open(out, 'w', encoding='latin-1').write(''.join(res)); return True


def text(tset, space, wd, tdir, kw):
    """runs the text maker of the set tset over wd/rows.tsv; returns (module, path of the text) or None"""
    d = os.path.join(tdir, tset); one = [f for f in os.listdir(d) if '_one_' in f]
    if one:
        src = os.path.join(wd, 'src_%s_%s' % (tset, kw)); shutil.rmtree(src, ignore_errors=True); os.makedirs(src)
        r = subprocess.run(['python3', '-B', os.path.join(d, one[0]), os.path.join(wd, 'in.txt'), os.path.join(wd, 'tr.tsv'), src, 'E1L2KC', space, kw, 'CUT=24'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        L = [os.path.join(x, f) for x, _, fs in os.walk(src) for f in fs if f.endswith('.lean')]
        return (os.path.relpath(L[0], src)[:-5].replace('/', '.'), L[0]) if r.returncode == 0 and len(L) == 1 else None
    g = [f for f in os.listdir(d) if f.startswith('gen_')][0]; src = os.path.join(wd, 'src_%s_%s' % (tset, kw)); shutil.rmtree(src, ignore_errors=True); os.makedirs(src)
    a = ['NS=' + space, 'CMAX=4', 'NP=1']; pk = PACKAGE.get(space, 'E1L2KC')
    if g not in ('gen_kt_v4.py', 'gen_ktG_v1.py', 'gen_kt_rtr_v1.py'): a.append('KW=' + kw)
    if g not in ('gen_kt_v4.py',) and (g != 'gen_ktG_v1.py' or pk != 'E1L2KC'): a.append('PK=' + pk)
    if os.path.exists(os.path.join(d, 'kits.tsv')): a.append('MAP=' + os.path.join(d, 'kits.tsv'))
    if os.path.exists(os.path.join(d, 'kits_t0.tsv')): a.append('KITS=' + os.path.join(d, 'kits_t0.tsv'))
    j = os.path.join(wd, 'jobs.tsv'); open(j, 'w').close()
    r = subprocess.run(['python3', '-I', '-B', os.path.join(d, g), os.path.join(wd, 'in.txt'), os.path.join(wd, 'rows.tsv'), src, os.path.join(wd, 'st.tsv'), j] + a, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode: return None
    m = open(j).readline().split('\t')[0]; p = os.path.join(src, m.replace('.', '/') + '.lean')
    return (m, p) if m and os.path.exists(p) else None


def certificate(module):
    """(space, name of the certificate) of a module with one certificate"""
    m = re.match(r'E1L2KC\.(T[1-9][0-9]*)\.(R\d+[ML]\d+[A-Za-z0-9]*)\.(c\d+)$', module)
    if m: return m.group(1), 'W0AB.T0K.%s.%s' % m.group(2, 3)
    m = re.match(r'(?:E1L2KC|RTKC(?=\.K[TG]\.))\.([A-Za-z0-9]+)\.([A-Za-z0-9_]+)\.M(\d+)c(\d+)$', module)
    if not m: raise ValueError('not a module with one certificate: ' + module)
    return m.group(1), 'KS.%s.M%s.%s' % m.group(2, 3, 4)


def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
