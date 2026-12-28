"""Writes the Lean texts of the certified cells whose first start values are lost: out of the box, a rough zero and stored differences of the last digits.

make_cells.py MODULE OUT              one module, to OUT/<its path>.lean
make_cells.py all OUT [PROCESSES]     all modules of the folder
make_cells.py @LIST OUT [PROCESSES]   the modules named in the file LIST, one a line
make_cells.py check [PROCESSES]       makes all texts and compares their SHA-256 with the last column of data/new_sums.tsv.xz; no text is kept

Every text is held against this list: a text with another sum is named on the screen, and the exit code is 3.

THE DATA. data/index.tsv.xz names for every module the file, the place, the length and the line; at this place stands an xz stream that unpacks to lines of JSON:
  name    the module
  text    its text with @ in place of a long number
  cells   the packed cells in hexadecimal digits (cells.cpp explains them); absent when `text` is the whole text as it is
Needed: Python 3 and a C++ compiler (c++). cells.cpp is compiled into a temporary folder; the environment variable CELLS_PROGRAM may name a compiled one."""
import collections, hashlib, json, lzma, multiprocessing, os, struct, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')


def index():
    I = {}
    with lzma.open(os.path.join(DATA, 'index.tsv.xz'), 'rt') as f:
        for l in f: a = l.rstrip('\n').split('\t'); I[a[0]] = (a[1], int(a[2]), int(a[3]), int(a[4]))
    return I


def compiled(folder):
    p = os.path.join(folder, 'cells'); c = ['c++', '-O3', '-ffp-contract=off', '-std=c++17', '-o', p, os.path.join(HERE, 'cells.cpp')]
    if subprocess.run(c[:2] + ['-march=native'] + c[2:], stderr=subprocess.DEVNULL).returncode: subprocess.run(c, check=True)          # -march: speed only, the digits are the same
    return p


def texts(job, program, charts):
    """(module, text) of some modules of one stream"""
    (file, place, length), lines = job; part = lambda b: struct.pack('<I', len(b)) + b
    with open(os.path.join(DATA, file), 'rb') as f: f.seek(place); L = lzma.decompress(f.read(length)).decode().split('\n')
    M = [json.loads(L[i]) for i in lines]; packed = [m for m in M if 'cells' in m]
    for m in M:
        if 'cells' not in m: yield m['name'], m['text'].encode()
    if not packed: return
    o = subprocess.run([program, 'dec', charts], input=b''.join(part(m['name'].encode()) + part(m['text'].encode()) + part(bytes.fromhex(m['cells'])) + part(b'\1') for m in packed), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True).stdout; at = 0
    for m in packed:
        n = struct.unpack_from('<I', o, at)[0]; assert o[at + 4:at + 4 + n].decode() == m['name'], 'order'; at += 4 + n; n = struct.unpack_from('<I', o, at)[0]; yield m['name'], o[at + 4:at + 4 + n]; at += 4 + n


def work(a):
    job, program, charts, out = a; r = []
    for n, t in texts(job, program, charts):
        r.append((n, hashlib.sha256(t).hexdigest()))
        if out is None: continue
        p = os.path.join(out, *n.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
        with open('%s.%d' % (p, os.getpid()), 'wb') as f: f.write(t)
        os.replace(f.name, p)                                                # finished files appear in one step
    return r


def main(a):
    if len(a) < 1 or a[0] in ('-h', '--help') or (a[0] != 'check' and len(a) < 2): print(__doc__); return 2
    I = index(); check = a[0] == 'check'; k = 1 if check else 2; names = list(I) if a[0] in ('all', 'check') else open(a[0][1:]).read().split() if a[0][0] == '@' else [a[0]]; lanes = int(a[k]) if len(a) > k else min(len(names), os.cpu_count())
    lost = [n for n in names if n not in I]
    if lost: print('not in this folder: %d, first %s' % (len(lost), lost[0])); return 1
    gone = sorted({I[n][0] for n in names if not os.path.exists(os.path.join(DATA, I[n][0]))})
    if gone: print('these files of data/ are large and come in packs of their own (DATA.tsv); please put them into data/ first:', *gone); return 1
    G = collections.defaultdict(list)
    for n in names: G[I[n][:3]].append(I[n][3])
    with tempfile.TemporaryDirectory() as tmp:
        program = os.environ.get('CELLS_PROGRAM') or compiled(tmp); charts = os.path.join(tmp, 'charts.txt')
        with lzma.open(os.path.join(DATA, 'charts.txt.xz')) as f, open(charts, 'wb') as g: g.write(f.read())
        J = [((k_, v[i:i + 6]), program, charts, None if check else a[1]) for k_, v in sorted(G.items()) for i in range(0, len(v), 6)]; t0 = time.time(); n = bad = 0; S = {}
        with lzma.open(os.path.join(DATA, 'new_sums.tsv.xz'), 'rt') as f:
            for l in f: x = l.split(); S[x[0]] = x[-1]
        with multiprocessing.Pool(max(1, lanes)) as P:
            for r in P.imap_unordered(work, J):
                for m, h in r:
                    n += 1
                    if S.get(m) != h: bad += 1; print('OTHER SUM (this text differs from the published one)', m, flush=True)
                    if len(names) > 1 and n % 1000 == 0: print('%d of %d texts, %.0f seconds' % (n, len(names), time.time() - t0), flush=True)
    if check: print('texts %d, with the sum of the list %d, with another %d' % (n, n - bad, bad))
    return 1 if n != len(names) else 3 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
