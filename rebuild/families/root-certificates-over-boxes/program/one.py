"""one.py MODULE OUT: writes the Lean text of one module QSGap.<RUN>P.M<n> (pairs) or QSGap.<RUN>R.M<n> (single roots) to OUT/QSGap/<RUN>P or R/M<n>.lean.
one.py all OUT PROCESSES: writes every module of data/modules.txt.xz.

data/RUNS.tsv: run, kind (pairs or roots), number of parts, leaves a module, greatest depth of halving.  The tasks of a run are dealt out to its parts one
after the other; part i writes the modules M(1000 i), M(1000 i + 1), ..  So the whole part of the asked module is computed, and its modules that the proof
uses are left in OUT.
data/sums.xz: module and SHA-256 of the published text.  Every text is held against it behind the writing; when it differs the program says so and ends with code 3.
"""
import concurrent.futures, hashlib, lzma, os, re, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WANTED = set(lzma.open(H + '/data/modules.txt.xz', 'rt').read().split())
SUMS = dict(l.split() for l in lzma.open(H + '/data/sums.xz', 'rt')); OTHER = []      # OTHER: modules whose text came out otherwise than the published one
RUNS = {(r[0], r[1]): tuple(int(x) for x in r[2:5]) for r in (l.rstrip('\n').split('\t') for l in open(H + '/data/RUNS.tsv') if l[:1] != '#')}
def key(mod):                                        # module name -> run, kind, part
    m = re.fullmatch(r'QSGap\.([A-Z0-9]+)([PR])\.M(\d{4,})', mod)
    if not m or mod not in WANTED: sys.exit('not a module of this program: ' + mod)
    return m.group(1), {'P': 'pairs', 'R': 'roots'}[m.group(2)], int(m.group(3)) // 1000
def part(run, kind, i, out):
    parts, per, depth = RUNS[run, kind]; name = run + {'pairs': 'P', 'roots': 'R'}[kind]
    tasks = [l for l in lzma.open('%s/data/%s/%s.jsonl.xz' % (H, run, kind), 'rt') if l.strip()][i::parts]
    os.makedirs(out, exist_ok=True); w = tempfile.mkdtemp(prefix='part', dir=out); n = 0
    try:
        with open(w + '/tasks.jsonl', 'w') as f: f.writelines(tasks)
        env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', QS_LEAN='1', QS_DLF='1.0', QS_NS='QSGap', QS_PER_MOD=str(per), QS_ADAPT=str(depth), QS_MBASE=str(1000 * i), QS_SRC=w + '/src')
        os.makedirs(w + '/src')
        with open(w + '/out.txt', 'w') as f: subprocess.run([sys.executable, '-B', '%s/program/%s.py' % (H, kind), w + '/tasks.jsonl', w + '/found.jsonl', name], env=env, check=True, stdout=f)
        s, d = '%s/src/QSGap/%s' % (w, name), '%s/QSGap/%s' % (out, name); os.makedirs(d, exist_ok=True)
        for f in sorted(os.listdir(s)):
            if 'QSGap.%s.%s' % (name, f[:-5]) in WANTED: os.replace(s + '/' + f, d + '/' + f); n += 1; q = 'QSGap.%s.%s' % (name, f[:-5]); hashlib.sha256(open(d + '/' + f, 'rb').read()).hexdigest() == SUMS[q] or OTHER.append(q)
    finally: shutil.rmtree(w)
    return n
def say(what):
    print(what + ' written, but not the published text: the SHA-256 differs (other last digits on this machine, see README.md, Versions)', file=sys.stderr); sys.exit(3)
def main(a):
    out = os.path.abspath(a[1])
    if a[0] == 'all':
        P = sorted({key(m) for m in WANTED})
        with concurrent.futures.ThreadPoolExecutor(int(a[2]) if len(a) > 2 else 1) as ex: n = sum(ex.map(lambda p: part(*p, out), P))
        print('parts %d, modules %d of %d' % (len(P), n, len(WANTED)))
        if n != len(WANTED): sys.exit(1)
        if OTHER: say('%d of the %d modules are' % (len(OTHER), n))
        sys.exit(0)
    part(*key(a[0]), out)
    if not os.path.isfile(out + '/' + a[0].replace('.', '/') + '.lean'): sys.exit('the part has no module ' + a[0])
    if a[0] in OTHER: say(a[0] + ' is')
    if OTHER: print('%s is the published text; %d other modules of its part came out with other last digits' % (a[0], len(OTHER)), file=sys.stderr)
main(sys.argv[1:])
