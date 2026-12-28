"""make.py MODULE OUT: writes all Lean files of one piece box, HRA2N.<box>.<part>. The box stands in data/boxes.tsv.xz: name, seven fractions, how the four classes of the other kind are treated, two sizes of the files, and eight whole numbers (rectangles of the outer solution). First the records are searched (n1prod_v4), then put on the cells of the box (n1piece_v2), then the outer record is widened (n1uinf_v1), then the texts are written (emit_np_v7)."""
import json, lzma, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); LIB = os.path.join(HERE, 'lib'); DATA = os.path.join(os.path.dirname(HERE), 'data'); MOD, OUT = sys.argv[1], os.path.abspath(sys.argv[2])
m = re.fullmatch(r'HRA2N\.(\w+)\.[A-Za-z]+\d*', MOD); row = None
if not m: sys.exit('not a name of this family: ' + MOD)
tag = m.group(1)
HAVE = os.path.join(OUT, *MOD.split('.')) + '.lean'
if os.path.exists(HAVE): print(MOD, 'stands there already', file=sys.stderr); sys.exit(0)          # files are put in place whole, by one step
with lzma.open(os.path.join(DATA, 'boxes.tsv.xz'), 'rt') as f:
    for l in f:
        if l.split('\t', 1)[0].replace(':', '__') == tag: row = l.rstrip('\n').split('\t'); break
if row is None: sys.exit('no such box in the table: ' + tag)
SAME = [os.path.join(HERE, 'same_linear_algebra.py'), 'avx512'] if os.path.exists(os.environ.get('SAME_LIB') or '') else []          # small systems of equations with the digits of the processors on which the files were made
box, route, pf, chunk = row[0], row[7], row[8], row[9]; env = dict(os.environ, NPCC_BUDGET='4000', NPCC_MAXDEPTH='13')
with tempfile.TemporaryDirectory() as W:
    P = lambda *a: os.path.join(W, *a); sid = box.replace(':', '_'); mod = 'PTMCore1.N3PDL.Box.B' + sid
    for d in ('rec', 'piece', 'wide', 'side'): os.mkdir(P(d))
    open(P('list'), 'w').write(' '.join(row[:7]) + '\n'); open(P('rect'), 'w').write('\t'.join([box, 'B' + sid] + row[10:18]) + '\n')
    json.dump(dict(id=box, module=mod, K=4, classes=[116, 117, 118, 119], routes=[route] * 4, cs=[0, 0, 0], hs=[1 << 70] * 3), open(P('side', 'B%s.json' % sid), 'w'))
    for a in (['n1prod_v4.py', P('list'), '0', '1', P('rec')], ['n1piece_v2.py', P('rec'), '0', '1', P('piece')], ['n1uinf_v1.py', P('piece'), '0', '1', P('wide'), P('rect')],
              ['emit_np_v7.py', P('wide', 'piece_%s.json.gz' % tag), P('out'), '--pdlroot', P('side'), '--pf', pf, '--cpf', '8', '--dpf', '64', '--kc', 'tmk', '--pdlch', chunk if chunk != '0' else '1000000']):
        r = subprocess.run([sys.executable, '-I', '-B'] + SAME + [os.path.join(LIB, a[0])] + a[1:], env=env, cwd=W, capture_output=True, text=True)
        if r.returncode: sys.exit('%s ended with a fault: %s' % (a[0], (r.stderr or r.stdout)[-400:]))
    for r, _, fs in os.walk(P('out')):
        for f in fs:
            if f.endswith('.lean'): q = os.path.join(OUT, os.path.relpath(os.path.join(r, f), P('out'))); os.makedirs(os.path.dirname(q), exist_ok=True); shutil.copyfile(os.path.join(r, f), q + '.%d' % os.getpid()); os.replace(q + '.%d' % os.getpid(), q)
if not os.path.exists(HAVE): sys.exit('the box %s has no file %s' % (tag, MOD))
