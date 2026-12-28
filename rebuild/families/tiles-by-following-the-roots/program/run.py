"""run.py MODULE OUT: writes the Lean text of MODULE (a file of one tile piece, C41T_<piece>_<part>) and of its whole piece into OUT.
data/pieces.tsv.zst says which program wrote the piece, with which precision; where two or three editions are named they are tried in turn, and after each the short steps that some pieces went through afterwards (data marked noncomputable, long checks proved in parts, or one line that takes the limit on heartbeats away).
data/sums.tsv.zst holds the first 16 digits of the SHA-256 of every text: the first way that gives them all ends the search; otherwise the best one is written, a file that another way gave with the listed sum is taken from there, and the files that differ are named.
The editions c41_emit_follow, c41_emit_aberth and emit_c41_follow give up one root finder for another after some seconds; where the sums do not come out they are run again without that limit and with a short one (C41_PR_LIMIT). C41_AT=3 behind @ names the call at which the root finder changes, and then the clock plays no part (launch.py).
The programs sn1 share their cells out among six processes, the five oldest among eight, as in the first runs: the cells that a process has seen before enter the last digits, and in v12 and v13 the number enters the planning. Where data/cells.tsv.zst knows the cells of a piece, every cell is computed by itself (cells_apart.py), and any number of processes, WORKERS, may share them. emit_c41_smallN1_v0, _v1, emit_c41_smallT_v1 and emit_c41_pmv1_v1 do not depend on the number; WORKERS in the environment sets it for them. C41_KIT=0..7 behind @ takes the form that emit_c41_smallT_v1 had with that kit (each kit added tests that a box may pass).
QUICK=1 in the environment ends the tries of a small-N1 piece as soon as all files but its number files (D0, D1, ...) have the listed sum.
HYP=fused behind @ chooses the second way to compute the length of a complex number (launch.py)."""
import sys, os, re, subprocess, hashlib, shutil, tempfile
from fractions import Fraction as F
os.environ['MPMATH_NOGMPY'] = '1'          # as in launch.py
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'; M, OUT = sys.argv[1:3]
def rows(f, key):
    p = subprocess.Popen(['zstd', '-dcq', D + f], stdout=subprocess.PIPE, text=True); r = [l.rstrip('\n').split('\t') for l in p.stdout if l.startswith(key)]; p.wait(); return r
def place(p):
    """centre, half width 2^-h, sign, chart of a piece out of its name"""
    m = re.match(r'(PP|PM)(TV)?_([ut])([PM])(\d+)_v([PM])(\d+)_h(\d+)((?:_q[01][01])*)$', p); h = int(m[8]); s = {'P': 1, 'M': -1}; u = F(s[m[4]] * int(m[5]), 2 ** h); v = F(s[m[6]] * int(m[7]), 2 ** h)
    for q in re.findall(r'_q([01])([01])', m[9]): h += 1; u += F(2 * int(q[0]) - 1, 2 ** h); v += F(2 * int(q[1]) - 1, 2 ** h)
    return u, v, h, int(m[1] == 'PM'), int(bool(m[2]))
def mark(w):
    for f in os.listdir(w):
        if f.endswith('.lean'):
            t = open(w + '/' + f, encoding='utf-8').read().split('\n'); open(w + '/' + f, 'w', encoding='utf-8').write('\n'.join('noncomputable ' + l if l.startswith('def ') else 'private noncomputable def ' + l[12:] if l.startswith('private def ') else l for l in t))
def plain(w):
    for f in os.listdir(w):
        if f.endswith('.lean'):
            t = open(w + '/' + f, encoding='utf-8').read().split('\n'); open(w + '/' + f, 'w', encoding='utf-8').write('\n'.join(re.sub(r'^(private )?noncomputable def ', r'\1def ', l) for l in t))
def calm(w, S):
    """some long checks of a corner cell got one line more, which takes the limit on heartbeats away: where the sum asks for it"""
    h = lambda t: hashlib.sha256(t.encode()).hexdigest()[:16]
    for f in os.listdir(w):
        if re.search(r'_P0[CP]\d+\.lean$', f):
            t = open(w + '/' + f, encoding='utf-8').read(); u = t.replace('\ntheorem ', '\nset_option maxHeartbeats 0\ntheorem ', 1)
            if h(t) != S.get(f[:-5]) == h(u): open(w + '/' + f, 'w', encoding='utf-8').write(u)
def rate(w, S): fs = sorted(f for f in os.listdir(w) if f.endswith('.lean')); return [f[:-5] for f in fs if hashlib.sha256(open(w + '/' + f, 'rb').read()).hexdigest()[:16] == S.get(f[:-5])], fs
def split(src, w, p, S, env):
    """long checks of the parts P.. proved in smaller ones: two editions of the tool and several sizes were used, and some files were left whole; for each file the way that its sum asks for"""
    h = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()[:16]; ok = lambda d, f: h(d + '/' + f) == S.get(f[:-5]); shutil.copytree(src, w); left = [f for f in os.listdir(src) if f.endswith('.lean') and not ok(src, f)]; first = True
    for n10, n6 in ((1, 2), (1, 3), (1, 1), (2, 2), (2, 3), (1, 4), (3, 3), (2, 4), (1, 6), (2, 6), (3, 6)):
        for tool in ('split_v1.py', 'split_v2.py'):
            t = w + '_t'; shutil.copytree(src, t); subprocess.run([sys.executable, '-I', '-B', H + '/post/' + tool, t, p, str(n10), str(n6)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env)
            for f in left:
                if first or ok(t, f): shutil.copyfile(t + '/' + f, w + '/' + f)
            left = [f for f in left if not ok(w, f)]; first = False; shutil.rmtree(t)
            if not left: return
def main():
    p = re.match(r'C41T_(.*)_[A-Z][A-Za-z0-9]*$', M)[1]; P = [r for r in rows('pieces.tsv.zst', p + '\t') if r[0] == p]
    if not P or not P[0][2]: sys.exit('no program is known for the piece ' + p)
    S = {r[0]: r[1] for r in rows('sums.tsv.zst', 'C41T_%s_' % p) if re.match(r'C41T_(.*)_[A-Z][A-Za-z0-9]*$', r[0])[1] == p}; T = tempfile.mkdtemp(); best = (-1, None); n = 0; end = False; got = set(); os.makedirs(T + '/got')
    cells = [x[1:] for x in rows('cells.tsv.zst', p + '\t')] if 'sn1_v' in P[0][2] else []          # small N1: where the generator and the column stood before each cell (cells_apart.py)
    if cells: open(T + '/cells.tsv', 'w').write(''.join('\t'.join(x) + '\n' for x in cells))
    ways = P[0][2].split(';'); ways += [w + '@C41_PR_LIMIT=' + x for x in ('100000', '1') for w in ways if re.search('c41_emit_(follow|aberth)|emit_c41_follow', w) and 'C41_AT' not in w]
    for way in ways:
        prog, *op = way.split('@'); ex = dict((x.split('=', 1) + [''])[:2] for x in op); bits = ex.pop('P', P[0][3] or '128'); w = '%s/%d' % (T, n); n += 1; os.makedirs(w); src = w; env = dict(os.environ, OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', TILES_P=bits, TILES_HYP=ex.get('HYP', 'plain'), **{a: b for a, b in ex.items() if a.startswith('C41')})
        if prog.startswith('first/p3/'): env.update(P3_KIT=H + '/base', P3_EMI=H + '/first/pykit_v1/%s/emit_c41_tile_v1.py' % ('emit_v3' if 'SWD' in ex else 'emit_v2'), P3_ABE=H + '/first/tools/c41_emit_aberth_v2.py', P3_C2K=H + '/first/p3/c2kit_v1.py', P3_SWD=ex.get('SWD', '6'))
        if prog.startswith('third/'): c = [p[2:], w, ex.get('LADDER', '6:2,8:3,10:4')]; src = w + '/src'
        else:
            nw = '8' if re.search(r'sn1_v[1-5]\.py', prog) else '6' if 'sn1_v' in prog else os.environ.get('WORKERS', '6')  # sn1: as in the first runs, the number of processes shapes the planning (v12, v13) and the last digits; the two others do not depend on it
            u, v, h, sg, tv = place(p); c = ['--tile-id', p, '--u0=%s' % u, '--v0=%s' % v, '--hexp', str(h), '--out-dir', w]
            if 'sn1_v' in prog or 'smallN1' in prog: c += ['--kd', '2', '--workers', nw, '--max-rounds', '14'] + (['--use-tv'] if tv else [])
            elif 'pmv1' in prog: c += ['--kd', '2', '--workers', nw]
            elif 'smallT' in prog: c += ['--sg3', str(sg), '--kd', '2', '--workers', nw, '--nkb']
            else: c += ['--sg3', str(sg), '--use-tv', str(tv), '--max-depth', '15', '--classes-per-part', '24', '--cls-chunk', '6'] + ([] if 'NONKB' in ex else ['--nkb'])
        if cells and 'sn1_v' in prog: env['CELLS_TABLE'] = T + '/cells.tsv'
        with open(w + '/run.txt', 'w') as log: subprocess.run([sys.executable, '-I', '-B', H + '/launch.py', prog] + c, stdout=log, stderr=subprocess.STDOUT, env=env)
        os.makedirs(src, exist_ok=True); steps = ['as written', 'some checks without a limit on heartbeats'] if prog.startswith('third/') else ['as written', 'plain'] if 'smallT' in prog else ['as written', 'plain', 'marked', 'marked and split'] if 'sn1_v' in prog else ['as written', 'marked', 'marked and split']
        for st in steps:
            if st == 'marked': mark(src)
            if st == 'plain': plain(src)
            if st.startswith('some checks'): calm(src, S)
            if st == 'marked and split':
                w2 = w + '_s'; split(src, w2, p, S, env); src = w2
            g, fs = rate(src, S)
            for m in set(g) - got: shutil.copyfile('%s/%s.lean' % (src, m), '%s/got/%s.lean' % (T, m)); got.add(m)
            if fs and len(g) > best[0]: k = '%s/best%d' % (T, n); shutil.rmtree(k, ignore_errors=True); shutil.copytree(src, k, ignore=shutil.ignore_patterns('*.txt', 'presplit')); best = (len(g), k, way, st, g, fs)
            end = len(got) == len(S) or 'QUICK' in os.environ and 'sn1_v' in prog and {f[:-5] for f in fs} == set(S) and all(re.search(r'_D\d+$', m) for m in set(S) - set(g))
            if end: break
        if end: break
    if best[1] is None: sys.exit('nothing was written for ' + p)
    more = got - set(best[4])      # texts with the listed sum that only another way gave
    if len(got) == len(S): best = (len(S), T + '/got', *best[2:4], sorted(got), [m + '.lean' for m in sorted(got)])
    elif more and {f[:-5] for f in best[5]} == set(S) and all(re.search(r'_D\d+$', f[:-5]) for f in best[5] if f[:-5] not in best[4]):
        for m in more: shutil.copyfile('%s/got/%s.lean' % (T, m), '%s/%s.lean' % (best[1], m))
        best = (len(got), *best[1:4], sorted(got), best[5])
    else: more = ()
    os.makedirs(OUT, exist_ok=True)
    for f in best[5]: q = '%s/.%s.part%d' % (OUT, f, os.getpid()); shutil.copyfile(best[1] + '/' + f, q); os.replace(q, OUT + '/' + f)
    print('%s: %s, %s; %d files, %d of %d with the listed sum%s' % (p, best[2] + (' and other tries' if more else ''), best[3], len(best[5]), best[0], len(S), '' if best[0] == len(S) else '; other digits in: ' + ' '.join(f[:-5].rsplit('_', 1)[1] for f in best[5] if f[:-5] not in best[4]))); shutil.rmtree(T)
main()
