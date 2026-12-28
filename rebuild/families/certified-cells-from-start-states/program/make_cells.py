"""Writes the Lean texts of the certified cells.

make_cells.py MODULE OUT              one module, to OUT/<its path>.lean
make_cells.py all OUT [PROCESSES]     all modules of the folder
make_cells.py @LIST OUT [PROCESSES]   the modules named in the file LIST, one a line
make_cells.py check [PROCESSES]       makes all texts and compares their SHA-256 with the last column of data/new_sums.tsv.xz; no text is kept

Every text is held against this list: a text with another sum is named on the screen, and the exit code is 3.

Needed: Python 3 with numpy (any version) and a C compiler (cc). The two small C programs are compiled into a temporary folder;
the environment variable CELLS_LIB may name a folder that holds them already (numbers.so, row_test.so)."""
import collections, hashlib, json, lzma, multiprocessing, os, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
for n in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS'): os.environ[n] = '1'
import cells_data as D, cells_kernel as K, cells_text as T


def compiled(folder):
    for n in ('numbers', 'row_test'):
        c = ['cc', '-O3', '-ffp-contract=off', '-shared', '-fPIC', '-o', os.path.join(folder, n + '.so'), os.path.join(HERE, n + '.c'), '-lm']
        if subprocess.run(c[:2] + ['-march=native'] + c[2:], stderr=subprocess.DEVNULL).returncode: subprocess.run(c, check=True)          # -march: speed only, the digits are the same
    return folder


CHARTS = SUMS = None
def start(libs, sums):
    global CHARTS, SUMS
    with lzma.open(os.path.join(DATA, 'charts.json.xz'), 'rt') as f: CHARTS = K.Charts(json.load(f), os.path.join(DATA, 'fits.txt.xz'), K.Libs(libs))
    SUMS = sums


def work(job):
    """texts of some modules of one stream"""
    (file, place, length), lines, out = job; L = D.stream(DATA, file, place, length); r = []
    for i in lines:
        m = json.loads(L[i]); t = T.module_text(m, D.numbers(m, CHARTS)).encode()
        r.append((m['name'], hashlib.sha256(t).hexdigest()))
        if out is None: continue
        p = os.path.join(out, *m['name'].split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
        with open('%s.%d' % (p, os.getpid()), 'wb') as f: f.write(t)
        os.replace(f.name, p)                                                # finished files appear in one step
    return r


def run(names, index, out, lanes, libs):
    G = collections.defaultdict(list)
    for n in names: f, p, l, i = index[n]; G[f, p, l].append(i)
    J = [(k, v[i:i + 8], out) for k, v in sorted(G.items()) for i in range(0, len(v), 8)]
    if lanes == 1:
        start(libs, None)
        for j in J: yield from work(j)
        return
    with multiprocessing.get_context('fork').Pool(lanes, start, (libs, None)) as P:
        for r in P.imap_unordered(work, J): yield from r


def main(a):
    if len(a) < 1 or a[0] in ('-h', '--help') or (a[0] != 'check' and len(a) < 2): print(__doc__); return 2
    index = D.index(DATA); check = a[0] == 'check'; lanes = int((a[1:] if check else a[2:] or ['0'])[0]) if len(a) > (1 if check else 2) else (1 if a[0] not in ('all', 'check') and a[0][0] != '@' else os.cpu_count())
    names = list(index) if a[0] in ('all', 'check') else open(a[0][1:]).read().split() if a[0][0] == '@' else [a[0]]
    lost = [n for n in names if n not in index]
    if lost: print('not in this folder: %d, first %s' % (len(lost), lost[0])); return 1
    with tempfile.TemporaryDirectory() as tmp:
        libs = os.environ.get('CELLS_LIB') or compiled(tmp); t0 = time.time(); n = bad = 0; S = {}
        with lzma.open(os.path.join(DATA, 'new_sums.tsv.xz'), 'rt') as f:
            for l in f: x = l.split(); S[x[0]] = x[-1]
        for m, h in run(names, index, None if check else a[1], lanes, libs):
            n += 1
            if S.get(m) != h: bad += 1; print('OTHER SUM (this text differs from the published one)', m, flush=True)
            if len(names) > 1 and n % 1000 == 0: print('%d of %d texts, %.0f seconds' % (n, len(names), time.time() - t0), flush=True)
    if check: print('texts %d, with the sum of the list %d, with another %d' % (n, n - bad, bad))
    return 1 if n != len(names) else 3 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
