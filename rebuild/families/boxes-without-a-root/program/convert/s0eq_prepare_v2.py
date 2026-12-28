import glob, os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
src, out = sys.argv[1], sys.argv[2]; kb = sys.argv[3] if len(sys.argv) > 3 else '8'; pr = int(sys.argv[4]) if len(sys.argv) > 4 else 8; HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('S0EAB', 'CSFRB', 'one'): os.makedirs(os.path.join(out, d), exist_ok=True)
def one(f):
    x = os.path.basename(f)[:-5]; o = '%s/one/%s.lean' % (out, x); a = subprocess.run([sys.executable, '-I', HERE + '/s0eq_conv_v3.py', f, o, kb], capture_output=True, text=True)
    if a.returncode: return x, None, a.stderr.strip().split('\n')[-1][:200]
    b = subprocess.run([sys.executable, '-I', HERE + '/s0eab_split_v1.py', o, out], capture_output=True, text=True)
    if b.returncode: return x, None, b.stderr.strip().split('\n')[-1][:200]
    open(o, 'w').close(); return x, [l.split()[0] for l in b.stdout.split('\n') if l.strip()], a.stdout.strip()
P = []
with ThreadPoolExecutor(pr) as ex:
    for x, m, s in ex.map(one, sorted(glob.glob(src + '/S0EAB/*.lean'))):
        if m is None: print('BAD', x, s, flush=True); continue
        P += [(2 if '\nimport S0EAB.' in open('%s/%s.lean' % (out, k.replace('.', '/'))).read(3000) else 1, k) for k in m]; print(x, s, flush=True)
for f in sorted(glob.glob(src + '/CSFRB/*.lean')): shutil.copy(f, out + '/CSFRB/'); P.append((3, 'CSFRB.' + os.path.basename(f)[:-5]))
open(out + '/PHASES.tsv', 'w').write(''.join('%d\t%s\n' % p for p in sorted(P))); print('modules', len(P), {k: sum(1 for p in P if p[0] == k) for k in (1, 2, 3)})
