# tree.py MODULE OUT WORK : writes all Lean texts of the tree that MODULE belongs to below OUT. WORK is an empty folder for the intermediate files.
# data/trees.tsv has one line a tree (fields explained in README.md); data/cells.jsonl.xz has the search records: for every box of a tree its centre, half widths and the start values of the ten unknowns.
import sys, os, re, json, lzma, shutil, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
module, out, work = sys.argv[1:4]
m = re.fullmatch(r'(HPBE|LBHCB1\.TIPB)\.(\w+?)(c\d+|s\d+|T)', module)
rows = [l.rstrip('\n').split('\t') for l in open(DATA + '/trees.tsv') if l.strip() and l[0] != '#']
row = [r for r in rows if m and r[0] == m[1] + '.' + m[2]]
if not row: sys.exit('make.sh: no tree of this folder holds the module ' + module)
name, kind, prog, chart, files, nc, sub, kill, inst, root, extra, numbers, post = row[0]; pf = m[2]
src = work + '/src'; raw = src + '/HPBE'; os.makedirs(raw)
if kind == 'band': shutil.copytree(DATA + '/instances', src + '/HPBI')
want = files.split(','); n = 0
with lzma.open(DATA + '/cells.jsonl.xz', 'rt') as f:
    for l in f:
        p = l[7:l.index('"', 7)]                                     # every line begins with {"f": "
        if any(p == w or p.startswith(w + '/') for w in want):
            q = work + '/cells/' + p; os.makedirs(os.path.dirname(q), exist_ok=True); r = json.loads(l); open(q, 'a').write(json.dumps(r['r']) + '\n'); n += 1
if not n: sys.exit('make.sh: no search records for ' + module)
env = dict(os.environ, KILL=kill, NP=os.environ.get('NP', str(min(8, os.cpu_count() or 1))), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
for k in ('ROOT', 'INST', 'BTMAX', 'R3N', 'TN', 'TXK', 'WIDE', 'LIGHT', 'OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE', 'NPY_DISABLE_CPU_FEATURES'): env.pop(k, None)
if kind == 'band': env['LIGHT'] = '1'
if inst != '-' and kind == 'band': env['INST'] = inst
if root != '-': env['ROOT'] = root
for x in extra.split(';'):
    if '=' in x: k, v = x.split('=', 1); env[k] = v
env.pop('RECORDED', None)
if post == 'recorded': env['RECORDED'] = DATA + '/recorded_' + pf + '.jsonl.xz'
env.update({'a': dict(OPENBLAS_CORETYPE='SkylakeX'), 'b': dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048'),
            'd': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')}[numbers])
r = subprocess.run([sys.executable, '-B', HERE + '/' + prog + '.py', ','.join(work + '/cells/' + w for w in want), chart, pf, nc, sub, raw, work + '/list'], env=env, stdout=open(work + '/out.txt', 'w'), stderr=subprocess.STDOUT)
if r.returncode: sys.exit('make.sh: the writer of ' + name + ' ended with a fault: ' + open(work + '/out.txt').read()[-600:])
fs = sorted(f for f in os.listdir(raw) if f.endswith('.lean')); top = [f for f in fs if re.fullmatch(pf + r'(s\d+|T)\.lean', f)]
if kind == 'band':
    end = out + '/HPBE'; os.makedirs(end, exist_ok=True)
    if post == 'imports': subprocess.run([sys.executable, '-B', HERE + '/fix_top_v1.py', raw + '/' + pf + 'T.lean'], check=True, stdout=subprocess.DEVNULL)
    for f in fs: shutil.copyfile(raw + '/' + f, end + '/' + f)
else:
    end = out + '/LBHCB1/TIPB'; os.makedirs(end, exist_ok=True); part, mod = inst.split(':')
    awk = {'r3': ['-v', 'pf=' + pf, '-v', 'p=' + part, '-v', 'mod=' + mod, '-f', HERE + '/rename_r3_v2.awk'], 'd6': ['-v', 'pf=' + pf, '-v', 'ch=' + chart, '-v', 'inst=' + mod, '-f', HERE + '/tip_rename_v1.awk'], 'x3': ['-v', 'pf=' + pf, '-v', 'inst=' + mod, '-f', HERE + '/tip_rename_x3_v1.awk']}[kind]
    done = work + '/named'; os.makedirs(done)
    for f in fs:
        t = subprocess.run(['awk'] + awk + [raw + '/' + f], check=True, stdout=subprocess.PIPE, env=dict(os.environ, LC_ALL='C')).stdout
        if kind != 'r3': t = t.replace(b'okT_of_chk (', b'HPBIN.okT_inner (')
        open(done + '/' + f, 'wb').write(t)
    subprocess.run([sys.executable, '-B', HERE + '/fast_tips_v1.py', done] + [done + '/' + f for f in top], check=True, stdout=subprocess.DEVNULL)
    for f in fs: shutil.copyfile(done + '/' + f, end + '/' + f)
if not os.path.exists(out + '/' + module.replace('.', '/') + '.lean'): sys.exit('make.sh: the tree ' + name + ' has no module ' + module)
print(len(fs), 'texts of the tree', name)
