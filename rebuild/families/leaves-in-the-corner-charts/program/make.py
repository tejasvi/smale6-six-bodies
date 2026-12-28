"""make.py MODULE OUT : the Lean text of one module of the leaves, written to OUT/<path of the module>.lean .  make.py LEAF OUT all : every file of one leaf.  make.py many NAMES OUT : all modules named in the file NAMES.
The small files come out of data/leaves.tsv alone.  A record (<leaf>RecV1) is computed anew: box and 120 start points out of data/, then program/generator (numpy, then exact integers); 10 to 40 processor minutes, on all processors or on LANES of them."""
import sys, os, re, json, shutil, subprocess, tempfile, importlib.util, multiprocessing, concurrent.futures
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); import leaf_files as L
KINDS = {'T': 'LF1 LF2 BF4 XF6 LTE BTE', 'Tm': 'LF1 LF2 BF4 XF6 LTE BTE', 'Tp': 'LF1 LF2 BF4 XF6 LTEMPPX LTEMPMX BTEMPPX BTEMPMX', 'M': 'LF1 LF2 BF4 XF6 LME BME LF3W BF5W', 'M4': 'LF1 LF2 BF4 XF6 LF3X BF5X', 'M4m': 'LF1 LF2 BF4 XF6 LF3X BF5X', 'M4w': 'LF1 LF2 BF4 XF6 LF3X BF5X',
         'S4': 'LF1 LF2T BF4 XF6 LSE BSE LT2 BT2', 'S4m': 'LF1 LF2T BF4 XF6 LSE BSE LT2 BT2', 'S4w': 'LF1 LF2T BF4 XF6 LSE BSE LT2 BT2'}
KERNEL = {'H': 'HASWELL', 'S': 'SKYLAKEX'}; MENU = 'KillK,S,T3,T3ab,T2,KillKV,T3ab81,SV'
def leaf_row(leaf):
    for l in open(os.path.join(DATA, 'leaves.tsv')):
        if l.startswith(leaf + '\t'): return l.rstrip('\n').split('\t')
    sys.exit('no such leaf: ' + leaf)
def lines(name):
    """the lines of a table packed with zstd: with python 3.14 or later alone, before that with the program zstd"""
    p = os.path.join(DATA, name)
    try:
        from compression import zstd
        with zstd.open(p, 'rt', encoding='ascii', options={zstd.DecompressionParameter.window_log_max: 27}) as f: yield from f
    except ImportError:
        with subprocess.Popen(['zstd', '-dcq', '--long=27', p], stdout=subprocess.PIPE, text=True) as q: yield from q.stdout
KEEP, BUILT = {}, None      # many(): the start points of the records asked for, and the library, compiled once
def starts(leaf):
    """the start points of a leaf: value of the first unknown, then for every class (kind, number) the values of its unknowns; decimal numbers that give the doubles of the first computation exactly"""
    for l in [KEEP[leaf]] if leaf in KEEP else lines('starts.tsv.zst'):
        if l.startswith(leaf + '\t'):
            _, u, S = l.rstrip('\n').split('\t'); num = lambda q: [[float(a), float(b)] for a, b in zip(q[::2], q[1::2])]; return num(u.split())[0], [(c.split()[0], int(c.split()[1]), num(c.split()[2:])) for c in S.split(';')]
    sys.exit('no start points for ' + leaf)
def library(d):
    """generator/linear.c and exact.c compiled below d; None where there is no C compiler"""
    for cc in (os.environ.get('CC'), 'cc', 'gcc', 'clang'):
        for own in (['-march=native'], []):
            if cc and shutil.which(cc) and subprocess.run([cc, '-O3', '-ffp-contract=off', *own, '-shared', '-fPIC', '-o', d + '/linear.so', *(os.path.join(HERE, 'generator', c) for c in ('linear.c', 'exact.c')), '-lm'], capture_output=True).returncode == 0: return d + '/linear.so'
def record(row, lanes, only=None):
    leaf, chart, _, _, _, _, _, _, lo, hi, kernel, root = row[:12]; u, S = starts(leaf); lo, hi = ([F(x) for x in q.split()] for q in (lo, hi)); C = os.path.join(DATA, 'charts', chart)
    with tempfile.TemporaryDirectory() as d:
        lib = BUILT or library(d)
        if not lib and kernel == 'S' and os.path.exists('/proc/cpuinfo') and ' avx512f ' not in open('/proc/cpuinfo').read(): sys.exit('no C compiler for generator/linear.c, and without it this record needs a processor with AVX-512: ' + leaf)
        json.dump(dict(roots={root: dict(U2=u, u_ok=True)}, seeds=[dict(fam=a, cls=c, root=int(root), z=z) for a, c, z in S if only is None or (a, c) in only]), open(d + '/starts.json', 'w')); q = lambda x: [str(v) for v in x]
        cmd = [sys.executable, '-I', '-B', os.path.join(HERE, 'generator', 'corner_gen_box_m2z_v2.py'), C + '/U.json', d + '/starts.json', '3'] + q((a + b) / 2 for a, b in zip(lo, hi)) + q((b - a) / 2 for a, b in zip(lo, hi)) + ['8', '4', '12', str(lanes), d + '/record.json'] + ['%s:%s:%s/%s.json' % (k, k, C, k) for k in KINDS[chart].split()]
        p = subprocess.run(cmd, env=dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', OPENBLAS_CORETYPE=KERNEL[kernel], LINEAR=lib or '', FORM='01'[kernel == 'H'], KILLMENU=MENU, FASTMIRROR='1' if os.environ.get('NOFLINT') is None and importlib.util.find_spec('flint') else '0'), capture_output=True, text=True)
        if p.returncode: sys.exit('the generator ended with a fault: ' + (p.stdout + p.stderr)[-600:])
        return json.load(open(d + '/record.json'))
def text(row, part, lanes):
    leaf, chart, ch, forms, last, head, rec, ed = row[:8]; ch = int(ch); nb = len(L.chunks(ch)); forms = forms * nb if len(forms) == 1 else forms
    if part == 'Rec': d = record(row, lanes); return L.rec_text(leaf, head, rec, int(ed), (d['box']['cs'], d['box']['hs']), d['roots'][row[11]])
    if part.startswith('Ch'): return L.ch_text(leaf, int(part[2:]), ch, chart, forms[int(part[2:])])
    if part.startswith('Sep'): return L.sep_text(leaf, int(part[3:]))
    return L.top_text(leaf, ch, chart, forms, last, head, rec)
def put(f, t):
    """writes the text t to the file f: first under a name of this process, then renamed, so that nobody meets a half-written file"""
    p = '%s.part%d' % (f, os.getpid())
    with open(p, 'w', encoding='utf-8') as F: F.write(t)
    os.replace(p, f)
def one_record(job):
    r, f, lanes = job
    try: put(f, text(r, 'Rec', lanes))
    except SystemExit as x: return '%s: %s' % (r[0], x)
def many(names, out):
    """all modules named in the file names: the small files of all leaves first, then the records, as many side by side as there are processes; files that stand already are left"""
    global BUILT
    W = {}
    for n in open(names):
        m = re.fullmatch(r'NPGC1L\.(Lf.+?)(Rec|Ch\d+|Sep\d+|)V1', n.strip())
        if m: W.setdefault(m.group(1), []).append(m.group(2))
        elif n.strip(): sys.exit('not a file of these leaves: ' + n.strip())
    lanes = int(os.environ.get('LANES') or os.cpu_count()); d = os.path.join(out, L.PFX); os.makedirs(d, exist_ok=True); rows = [r for r in (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'leaves.tsv'))) if r[0] in W]; assert len(rows) == len(W), 'no such leaf: %s' % sorted(set(W) - {r[0] for r in rows})[:3]
    R = []
    for r in rows:
        for p in W[r[0]]:
            f = os.path.join(d, r[0] + p + 'V1.lean')
            if os.path.exists(f): continue
            if p == 'Rec': R.append((r, f))
            else: put(f, text(r, p, lanes))
    if not R: return
    k = {r[0] for r, _ in R}; KEEP.update((l.split('\t', 1)[0], l) for l in lines('starts.tsv.zst') if l.split('\t', 1)[0] in k); n = min(len(R), lanes)
    with tempfile.TemporaryDirectory() as b:
        BUILT = library(b)
        with concurrent.futures.ProcessPoolExecutor(n, multiprocessing.get_context('fork')) as pool: bad = [x for x in pool.map(one_record, [(r, f, max(1, lanes // n)) for r, f in R]) if x]
    if bad: sys.exit('%d records not made: %s' % (len(bad), '; '.join(bad[:3])))
def main():
    if sys.argv[1] == 'many': return many(sys.argv[2], sys.argv[3])
    mod, out = sys.argv[1:3]; lanes = int(os.environ.get('LANES') or os.cpu_count()); d = os.path.join(out, L.PFX); os.makedirs(d, exist_ok=True)
    if len(sys.argv) > 3: row = leaf_row(mod.split('.')[-1]); parts = ['Rec', ''] + ['Ch%d' % i for i in range(len(L.chunks(int(row[2]))))] + ['Sep%d' % i for i in range(len(L.groups()))]
    else:
        m = re.fullmatch(r'NPGC1L\.(Lf.+?)(Rec|Ch\d+|Sep\d+|)V1', mod)
        if not m: sys.exit('not a file of these leaves: ' + mod)
        row = leaf_row(m.group(1)); parts = [m.group(2)]
    for p in parts: put(os.path.join(d, row[0] + p + 'V1.lean'), text(row, p, lanes))
if __name__ == '__main__': main()
