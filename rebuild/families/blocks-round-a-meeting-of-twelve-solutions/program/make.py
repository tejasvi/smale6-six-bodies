"""make.py MODULE OUT: writes the Lean files of the block to which MODULE belongs (GrpData_<block>_base, GrpData_<block>_x0, _x1, .., GrpData_<block>) to OUT, all of them in one call.
make.py LIST OUT: the same for the blocks of all names in the file LIST (one a line), PROCESSES=<n> blocks at a time.
data/blocks.tsv.xz: block, numbers of the mass box, root, labels of the solutions that come together, first unknown at the start (row of data/start.npz.xz), interval of T, half width of the masses and distance of their centre from the centre of the box
(units of 2^-30), form of the text (see block.py); data/start.npz.xz: for every row the value of T, the square of the first unknown and for each solution x, y and three more numbers, floating point;
data/stored.xz: the texts of the few blocks without a row, a line with names and lengths in front."""
import glob, io, json, lzma, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import rename
OUT = os.path.abspath(sys.argv[2]); NAMES = [l.split()[0] for l in open(sys.argv[1]) if l.strip()] if os.path.isfile(sys.argv[1]) else [sys.argv[1]]
WANT = {re.sub(r'(_x\d+|_base)$', '', n)[8:] for n in NAMES}; ROWS = {}
with lzma.open(os.path.join(DATA, 'blocks.tsv.xz'), 'rt') as f:
    for l in f:
        c = l.rstrip('\n').split('\t')
        if c[0] in WANT: ROWS[c[0]] = c
TEXT = {}
if WANT - set(ROWS) and os.path.exists(os.path.join(DATA, 'stored.xz')):
    with lzma.open(os.path.join(DATA, 'stored.xz')) as f:
        for n, k in json.loads(f.readline()):
            b = f.read(k); t = re.sub(r'(_x\d+|_base)$', '', n)[8:]
            if t in WANT: TEXT.setdefault(t, {})[n] = b.decode()
none = sorted(WANT - set(ROWS) - set(TEXT))
if none: sys.exit('no such block in the table: ' + ' '.join(none[:5]))
Z = np.load(io.BytesIO(lzma.open(os.path.join(DATA, 'start.npz.xz')).read())); N = rename.table(os.path.join(HERE, 'names.tsv')); START, WHERE = Z['values'], Z['first']; os.makedirs(OUT, exist_ok=True)


def put(name, text):          # whole, by one step: several calls may write into the same folder
    q = os.path.join(OUT, name + '.lean'); open(q + '.%d' % os.getpid(), 'w').write(text); os.replace(q + '.%d' % os.getpid(), q)


for t in TEXT.values():
    for n, x in t.items(): put(n, x)


def block(c):
    tag, box, root, classes, start, T0, T1, half, o1, o2, form = c; k = len(classes.split('+')); v = START[WHERE[int(start)]:WHERE[int(start)] + 2 + 5 * k]
    with tempfile.TemporaryDirectory() as W:
        np.savez(os.path.join(W, 'start.npz'), T=v[0].real, a=v[1], x=v[2:2 + k], y=v[2 + k:2 + 2 * k], g=v[2 + 2 * k:].reshape(3, k))
        r = subprocess.run([sys.executable, os.path.join(HERE, 'block.py'), tag, box, root, classes, 'start.npz', T0, T1, half, o1, o2, form, '28', '3000'], cwd=W, capture_output=True, text=True); F = glob.glob(os.path.join(W, 'GrpData_*.lean'))
        if r.returncode or not F: return '%s was not closed: %s' % (tag, (r.stdout + r.stderr)[-300:])
        for f in F: put(os.path.basename(f)[:-5], rename.convert(open(f).read(), N))


with ThreadPoolExecutor(int(os.environ.get('PROCESSES') or 1)) as E: bad = [b for b in E.map(block, [ROWS[t] for t in sorted(ROWS)]) if b]
for b in bad: print(b, file=sys.stderr)
sys.exit(1 if bad else 0)
