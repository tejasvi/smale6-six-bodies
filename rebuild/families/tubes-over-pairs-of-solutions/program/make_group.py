"""make_group.py MODULE OUT: writes the Lean texts of the group of tubes that holds MODULE below the folder OUT.
A name HpH2TV.<group>.<part> belongs to one group of up to 50 tubes. For every tube of the group a tree of tiles is searched from its box and a start value, printed as
Lean text, and the texts of the group are then packed into the parts D<n> (tiles), L, KP<n> and K (seams), Trees and Tubes."""
import os, re, shutil, subprocess, sys, tarfile, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
base = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'LANG': 'C.UTF-8', 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'OPENBLAS_CORETYPE': 'Haswell' if os.environ.get('SAME_LIB') else os.environ.get('OPENBLAS_CORETYPE', 'SkylakeX'), 'MKL_NUM_THREADS': '1', 'PYTHONDONTWRITEBYTECODE': '1'}
base.update({k: os.environ[k] for k in ('LD_PRELOAD', 'SAME_LIB', 'NPY_DISABLE_CPU_FEATURES') if os.environ.get(k)})          # the cures of digits.sh reach every program
search = dict(base, COL_HMAX='0.5', COL_CORR_ABS='1e-3', SCP='pf', COL_SEAM_REPAIR='1', COL_XSPLIT='0')
printer = dict(base, PAIR_NS='HpH2TV', TS_BUDGET='4000')
def lines(f):
    p = os.path.join(DATA, f)
    if os.path.isfile(p): return open(p).read().splitlines()
    return subprocess.run(['zstd', '-dcq', p + '.zst'], check=True, capture_output=True, text=True).stdout.splitlines()
def run(prog, args, env):
    r = subprocess.run([sys.executable, '-W', 'ignore', '-I', '-B', os.path.join(HERE, prog + '.py')] + args, env=env, capture_output=True, text=True)
    if r.returncode: sys.exit('%s ended with %d: %s' % (prog, r.returncode, (r.stdout + r.stderr)[-400:]))
    return r.stdout
def one(row, starts, t):
    g, tag, kgen, triv, eps, a, b, c, d, centre, start, point = row; j = os.path.join(t, tag + '.json'); env = dict(search)
    env.update({'PAIR_SEEDS': os.path.join(starts, start) + ':c' + start.split('_')[0][1:], 'PAIR_CENTRE': centre})
    if point != '-': env['COL_START_COLNEWTON'] = point
    s = run('colpair_tree_v12', [start.split('_')[0][1:], kgen, eps, a, b, c, d, 'none', '44', j], env)
    if '"ok": true' not in s: sys.exit('no tree for ' + tag + ': ' + s[-300:])
    return run('emit_pair_pack_ng_v2', [j, os.path.join(t, 'src'), tag, '200', '0', '16', '8'], printer)
def main():
    mod, out = sys.argv[1], os.path.abspath(sys.argv[2]); m = re.fullmatch(r'HpH2TV\.([A-Z])(\d{4})\.(D\d+|L|K|KP\d+|Trees|Tubes)', mod)
    if not m: sys.exit('no program for ' + mod)
    g = m.group(1) + m.group(2); rows = [r for r in (l.split('\t') for l in lines('certificates.tsv')) if r[0] == g]
    if not rows: sys.exit('no table for the group ' + g)
    size = dict(l.split('\t')[:2] for l in lines('split.tsv') if l[:1] != '#').get(g, '0'); os.makedirs(out, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as t:
        z = os.path.join(t, 'starts.tar'); subprocess.run(['zstd', '-dq', os.path.join(DATA, 'starts.tar.zst'), '-o', z], check=True)
        with tarfile.open(z) as f:
            for n in sorted({r[10] for r in rows}): f.extract(n, os.path.join(t, 'starts'), filter='data')
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(int(os.environ.get('LANES', '1'))) as p: man = ''.join(p.map(lambda r: one(r, os.path.join(t, 'starts'), t), rows))
        mf = os.path.join(t, 'manifest.tsv'); open(mf, 'w').write(man); src = os.path.join(t, 'src')
        run('emit_tube_ns_v2', [mf, src], printer)
        run('group_emit_v1', [mf, src, 'HpH2TV', m.group(1), '50', '200', os.path.join(t, 'grp'), str(int(m.group(2)))], base)
        if size != '0': run('splitK_v1', [src, os.path.join(t, 'spl'), size, g], base)
        d = os.path.join(out, 'HpH2TV', g); os.makedirs(d, exist_ok=True)
        for f in os.listdir(os.path.join(src, 'HpH2TV', g)):
            if f.endswith('.lean'):                                    # the name only when the file is whole: several calls may write into one folder
                part = os.path.join(d, '.%s.part%d' % (f, os.getpid())); shutil.copyfile(os.path.join(src, 'HpH2TV', g, f), part); os.replace(part, os.path.join(d, f))
    if not os.path.isfile(os.path.join(out, mod.replace('.', '/') + '.lean')): sys.exit('the programs ran, but did not write ' + mod)
if __name__ == '__main__': main()
