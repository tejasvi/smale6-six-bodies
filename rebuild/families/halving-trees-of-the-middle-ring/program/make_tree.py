"""make_tree.py MODULE OUT: writes the Lean text of MODULE, and of the other files of the same tree (or the 26 joins of the columns), below the folder OUT.
A name R462H.Z4F<B, C, D, E>.C<k>_<j>.M<i> or .Cell belongs to one tree: ring_search.py searches it, ring_print.py prints it.
The names R462H.Z4FG.Col<k> are joins; they are printed from the list of cells alone. The environment variable NPROC gives the number of processes for one tree."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from cells import CHUNKS, COLUMNS, kind
RING = {'B': ('4', '16'), 'C': ('16', '16'), 'D': ('16', '19'), 'E': ('16', '16')}          # factor of the tube, inner radius for W2
base = {'PATH': os.environ.get('PATH', '/usr/bin:/bin'), 'LANG': 'C.UTF-8', 'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1', 'NPROC': os.environ.get('NPROC', '1')}
if os.environ.get('LD_PRELOAD'): base['LD_PRELOAD'] = os.environ['LD_PRELOAD']          # the cure of digits.sh reaches every program


def run(prog, args, more={}):
    r = subprocess.run([sys.executable, '-W', 'ignore', '-I', '-B', os.path.join(HERE, prog + '.py')] + args, env=dict(base, **more), capture_output=True, text=True)
    if r.returncode: sys.exit('%s ended with %d: %s' % (prog, r.returncode, (r.stdout + r.stderr)[-400:]))
    return r.stdout


def place(o, out):
    """every finished file gets its name in OUT in one step: several calls may write into one folder"""
    for b, _, fs in os.walk(o):
        for f in fs:
            q = os.path.join(out, os.path.relpath(os.path.join(b, f), o)); os.makedirs(os.path.dirname(q), exist_ok=True); os.replace(os.path.join(b, f), q)


name, out = sys.argv[1:3]; m = re.fullmatch(r'R462H\.Z4F([BCDE])\.C(\d+)_(\d+)\.(?:M\d+|Cell)', name); c = re.fullmatch(r'R462H\.Z4FG\.Col(\d+)', name); os.makedirs(out, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out) as t:
    o = os.path.join(t, 'o'); os.makedirs(o)
    if m and int(m.group(3)) in COLUMNS.get(int(m.group(2)), ()) and kind(int(m.group(2)), int(m.group(3))) == m.group(1):
        p = os.path.join(t, 'tree.pkl'); bk, ra = RING[m.group(1)]; e = {'RING_BK': bk, 'RING_RA': ra}
        s = run('ring_search', [m.group(2), m.group(3), p, '60', '150', '1'], dict(e, KILLS='real', CORNERZ='0', EXACTFRAC='0.01', BATCH='4096'))
        if ' unres 0 ' not in s: sys.exit('the tree is not complete: ' + s[-300:])
        run('ring_print', [p, o, str(CHUNKS.get((int(m.group(2)), int(m.group(3))), 40)), 'R462H.Z4F' + m.group(1)], e)
    elif c and int(c.group(1)) in COLUMNS: run('ring_columns', [o])
    else: sys.exit('no such name in this folder: ' + name)
    place(o, out)
if not os.path.isfile(os.path.join(out, name.replace('.', '/') + '.lean')): sys.exit('the tree has no file ' + name)
