#!/usr/bin/env python3
"""make_cell.py MODULE OUT : writes the Lean text of MODULE, and with it all texts of its cell, below OUT (OUT/FWSW/...).
Steps: the cell of the module is looked up (data/modules.tsv.xz); its slim file (data/cells/<cell>.json.xz) holds the tree of boxes and for every box one approximate solution at the centre;
the certificates of the boxes are computed again (program/certificates.py); the step script of the cell's edition writes the texts from them. A cell is always written whole; of what the step script writes only the modules of this folder go to OUT.
The files of a chart (data/charts.tsv, where there is one) are written from the name of the chart alone (program/chart_texts.py)."""
import sys, os, re, lzma, json, shlex, shutil, subprocess, tempfile, pickle, gzip, zipfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from plain import unpack
sys.set_int_max_str_digits(0)
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); P = H + '/program'; D = H + '/data'
# the last digits of a floating point search depend on the processor: a = AMD with AVX-512, b = Intel with AVX-512, d = without AVX-512 (c: the same, only the matrix library); the block lengths of the matrix library follow the cache. In the cell files a is written -
KIND = {'a': dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='1024'), 'b': dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048'), 'c': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512'), 'd': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')}; KIND['-'] = KIND['a']
if os.environ.get('NO_AVX512'): KIND = {k: {a: b for a, b in v.items() if a not in ('OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE')} if k in 'ab-' else v for k, v in KIND.items()}      # without AVX-512 the matrix library chooses its routines itself: other last digits, the same theorems
rows = lambda f: (l.rstrip('\n').split('\t') for l in (lzma.open(f, 'rt', encoding='utf-8') if f.endswith('.xz') else open(f, encoding='utf-8')))
py = sys.executable or 'python3'
def room(out, ed):
    """a work folder with the compiled kernel and the programs of the edition ed, laid out as its step script wants them"""
    os.makedirs(out, exist_ok=True); W = tempfile.mkdtemp(prefix='cell_', dir=os.environ.get('WORK') or out)
    base = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', PY3=py, TMPDIR=W); lib = W + '/lib'; os.makedirs(lib); subprocess.run(['bash', P + '/kernel/compile.sh', lib], check=True, env=base)
    if os.path.exists(lib + '/same_digits.so'): base['LD_PRELOAD'] = lib + '/same_digits.so'
    for e, r, f in rows(P + '/editions.tsv'):
        if e == ed: os.makedirs(os.path.dirname(W + '/kit/' + r), exist_ok=True); shutil.copy(P + '/parts/' + f, W + '/kit/' + r); os.path.basename(r) == 'pk2fast_v3.py' and shutil.copy(lib + '/pk2k_v3.so', os.path.dirname(W + '/kit/' + r))
    return W, base, lib
def cell_file(ID, z, W):
    """the slim file of a cell: in data/cells/, or taken out of the table data/cells-<z>.zip"""
    for n in (ID, ID.removeprefix('q')):
        if os.path.exists('%s/cells/%s.json.xz' % (D, n)): return '%s/cells/%s.json.xz' % (D, n)
    f = '%s/cells-%s.zip' % (D, z)
    if not os.path.exists(f): sys.exit('the table data/cells-%s.zip is needed for this cell (DATA.tsv says how long it is and its sum)' % z)
    with zipfile.ZipFile(f) as q, open(W + '/slim.json.xz', 'wb') as g: g.write(q.read(ID + '.json.xz'))
    return W + '/slim.json.xz'
def give(src, out, want):
    """the texts below src that are modules of this folder go to OUT, each in one step (several calls may write into one OUT)"""
    n = 0
    for a, ds, fs in os.walk(src):
        for f in fs:
            r = os.path.relpath(os.path.join(a, f), src)
            if not f.endswith('.lean') or r[:-5].replace('/', '.') not in want: continue
            b = os.path.join(out, r); os.makedirs(os.path.dirname(b), exist_ok=True); shutil.move(os.path.join(a, f), '%s.part%d' % (b, os.getpid())); os.replace('%s.part%d' % (b, os.getpid()), b); n += 1
    return n
def done(mod, out, W, what, n):
    if not os.environ.get('KEEP'): shutil.rmtree(W)
    print('%s: %s, %d texts' % (mod, what, n)); sys.exit(0 if os.path.exists(out + '/' + mod.replace('.', '/') + '.lean') else 'the module was not written')
def chart(mod, m, out):
    CH, var = m.group(1), m.group(2); v, ed, EX = next((r[1:4] for r in rows(D + '/charts.tsv') if r[0] == CH), (None, None, None))
    if v is None or var and var not in [x.rstrip('r') for x in v.split(',')]: sys.exit('no such chart in this folder: ' + mod)
    W, base, lib = room(out, ed); r = subprocess.run([py, P + '/chart_texts.py', CH, W + '/src', W + '/kit', ','.join(x for x in v.split(',') if x.rstrip('r') == var) if var else '-', EX], env=base, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode: sys.exit('the chart was not written: ' + r.stdout[-1500:])
    have = ['FWSG.' + CH + x + y for x in ([''] + ([var] if var else [])) for y in ('', 'J', 'J_ok', 'K')]; done(mod, out, W, 'chart ' + CH, give(W + '/src', out, set(have)))
def main(mod, out):
    out = os.path.abspath(out); m = re.match(r'FWSG\.(C[PSZ]\d?_\d+_\d+_\d+)([QT]\d+)?(?:J|J_ok|K)?$', mod)
    if m and os.path.exists(D + '/charts.tsv'): return chart(mod, m, out)
    names = dict(rows(D + '/modules.tsv.xz')); cell = names.get(mod)
    if cell is None: sys.exit('no such module in this folder: ' + mod)
    pkg, ID, ed, kind, form, env, par, args, *z = next(r for r in rows(D + '/cells.tsv') if r[0] + '.' + r[1] == cell); kind = os.environ.get('CELLKIND') or kind; W, base, lib = room(out, ed); slim = cell_file(ID, z[0] if z else '-', W); d = unpack(json.loads(lzma.open(slim).read())); c = d['cell'] if 'cell' in d and 'rows' in d else d; B = c.get('boxes', c.get('leaves'))
    for k in sorted({b['C']['k'] for b in B or () if 'k' in b['C']}):      # the certificates, one processor kind after the other
        subprocess.run([py, P + '/certificates.py', k[:2], k[2], slim, W + '/cert_' + k, lib, os.environ.get('LANES') or str(min(16, os.cpu_count() or 1))], check=True, env=dict(base, **KIND[k[2]]))
        for i, C in pickle.load(open(W + '/cert_' + k, 'rb')).items(): r = B[i]['C'].get('r'); C.update(dict(radN=r[0], rinN=r[1]) if r else {}); B[i]['C'] = C
    pk = W + ('/leaves.pkl.gz' if form == 'leaves' else '/cell.pkl.gz' if form == 'list' else '/cell.pkl'); f = gzip.open(pk, 'wb', compresslevel=1) if pk.endswith('.gz') else open(pk, 'wb')
    pickle.dump(c, f); f.close(); t = W + '/t'; os.makedirs(t); e = dict(base, KITS=W + '/kit', KROOT=W + '/kit', **KIND[kind]); e.update(dict(x.split('=', 1) for x in env.split()) if env != '-' else {})
    r = subprocess.run(['bash', W + '/kit/step/step.sh', ID.removeprefix('q') if form == 'list' else ID, pk, par] + (shlex.split(args) if args != '-' else []), cwd=t, env=e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode: sys.exit('the step script ended with a fault: ' + r.stdout[-1500:])
    done(mod, out, W, 'cell ' + cell, give(t + '/lean/src', out, names))
if __name__ == '__main__': main(*sys.argv[1:3])
