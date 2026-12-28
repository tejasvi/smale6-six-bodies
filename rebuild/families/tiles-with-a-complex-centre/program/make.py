"""make.py MODULE OUT: writes the Lean files of the tile to which MODULE belongs (MmzT_<tile>_base, MmzT_<tile>_x0, _x1, .., MmzT_<tile>) to OUT, all of them in one call.
make.py LIST OUT: the same for the tiles of all names in the file LIST (one a line), PROCESSES=<n> tiles at a time.
data/tiles.tsv: tile, kind, numbers of the mass box, distance of the masses from the centre of the box, their half width, centre and square of the radius of the disc of s (units of 2^-30)."""
import glob, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import rename
OUT = os.path.abspath(sys.argv[2]); NAMES = [l.split()[0] for l in open(sys.argv[1]) if l.strip()] if os.path.isfile(sys.argv[1]) else [sys.argv[1]]
WANT = {re.sub(r'(_x\d+|_base)$', '', n)[5:] for n in NAMES}; ROWS = {}
with open(os.path.join(DATA, 'tiles.tsv')) as f:
    for l in f:
        c = l.rstrip('\n').split('\t')
        if c[0] in WANT: ROWS[c[0]] = c
none = sorted(WANT - set(ROWS))
if none: sys.exit('no such tile in the table: ' + ' '.join(none[:5]))
N = rename.table(os.path.join(HERE, 'names.tsv')); os.makedirs(OUT, exist_ok=True)


def put(name, text):          # whole, by one step: several calls may write into the same folder
    q = os.path.join(OUT, name + '.lean'); open(q + '.%d' % os.getpid(), 'w').write(text); os.replace(q + '.%d' % os.getpid(), q)


def tile(c):
    tag, kind, i, j, d1, d2, h, sr, si, n = c
    with tempfile.TemporaryDirectory() as W:
        r = subprocess.run([sys.executable, os.path.join(HERE, 'tile.py'), kind, i, j, repr(int(n) / 2 ** 30), '--h', h, '--dm1=' + d1, '--dm2=' + d2, '--sre=' + sr, '--sim=' + si, '--lean', tag, '--ldir', W], cwd=W, capture_output=True, text=True); F = glob.glob(os.path.join(W, 'MmzT_*.lean'))
        if r.returncode or not F: return '%s was not closed: %s' % (tag, (r.stdout + r.stderr)[-300:])
        for f in F: put(os.path.basename(f)[:-5], rename.convert(open(f).read(), N))


with ThreadPoolExecutor(int(os.environ.get('PROCESSES') or 1)) as E: bad = [b for b in E.map(tile, [ROWS[t] for t in sorted(ROWS)]) if b]
for b in bad: print(b, file=sys.stderr)
sys.exit(1 if bad else 0)
