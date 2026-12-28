"""make.py MODULE OUT: writes the Lean text of MODULE (MMX_<tile>_P, _L, _T: the three files of one tile together; MMX_<name>n<cell>: up to twelve tiles joined in one file) to OUT.
make.py LIST OUT: the same for every name of the file LIST (one a line); the start-up is paid once a mass box, PROCESSES=<n> boxes at a time.
data/tiles.tsv.xz: name, box_root_group, labels of the four classes, cells (number, m1c, m2c, half width, T0, T1 in units of 2^-30), for every cell the steps of rounding at which its four classes were kept; data/start.npz.xz: solutions of the seven equations at the middle of each mass box for some fifty values of T; data/start_other.tsv: start points that are not the one nearest to the middle of the cell."""
import collections, io, json, lzma, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, os.path.join(HERE, 'lib'))
import mmd_engine_v1 as E1
import rename
OUT, Q = sys.argv[2], 1 << 30; NAMES = [l.split()[0] for l in open(sys.argv[1]) if l.strip()] if os.path.isfile(sys.argv[1]) else [sys.argv[1]]
key = lambda n: re.sub(r'^MMX_(\w+)_[PLT]$', r'\1', n); WANT = {key(n): n for n in NAMES}; ROWS, OTHER = {}, collections.defaultdict(dict)
with lzma.open(os.path.join(DATA, 'tiles.tsv.xz'), 'rt') as f:
    for l in f:
        k = l[:l.index('\t')]
        if k in WANT: ROWS[k] = l.rstrip('\n').split('\t')
none = sorted(set(WANT) - set(ROWS))
if none: sys.exit('no such module in the table: ' + ' '.join(WANT[k] for k in none[:5]))
with open(os.path.join(DATA, 'start_other.tsv')) as f:
    for l in f:
        k = l[:l.index('\t')]
        if k in ROWS: _, i, s = l.rstrip('\n').split('\t'); OTHER[k][int(i)] = json.loads(s)
Z = np.load(io.BytesIO(lzma.open(os.path.join(DATA, 'start.npz.xz')).read())); N = rename.table(os.path.join(HERE, 'names.tsv')); num = lambda s: (-1 if s[0] == 'm' else 1) * int(s[1:]); os.makedirs(OUT, exist_ok=True)


def put(name, text):          # whole, by one step: several calls may write into the same folder
    q = os.path.join(OUT, name + '.lean'); open(q + '.%d' % os.getpid(), 'w').write(text); os.replace(q + '.%d' % os.getpid(), q)


def box(code, root, rows):
    """all rows of one mass box and one solution"""
    bi, bj = num(code[:3]), num(code[3:]); m1, m2 = (450971566 + bi * 10737418) / Q, (268435456 + bj * 10737418) / Q; S = {q: Z['%s_%s_%s' % (code, root, q)] for q in 'talxyg'}; st3 = S['t'] ** 3; nt = len(st3)
    full = dict(t=S['t'], a=S['a'], x=np.zeros((nt, 120), complex), y=np.zeros((nt, 120), complex), g=np.zeros((nt, 3, 120), complex)); full['x'][:, S['l']] = S['x']; full['y'][:, S['l']] = S['y']; full['g'][:, :, S['l']] = S['g']

    def start(c):
        i = int(np.argmin(np.abs(st3 - (c[3] + c[4]) / 2 / Q))); T = float(st3[i]); u = complex(min(E1.roots_at(m1, m2, T), key=lambda z: abs(z * z - complex(S['a'][i])))); return [m1, m2, T, [u.real, u.imag]]
    with tempfile.TemporaryDirectory() as W:
        np.savez(os.path.join(W, 'state.npz'), **full); todo = []
        with open(os.path.join(W, 'cells.tsv'), 'w') as o:
            for name, group, labels, cells, levels in rows:
                k = group.split('_')[2]; tags = []
                for w, lv in zip(cells.split(' '), levels.split(' ')):
                    v = [int(x) for x in w.split(',')]; t = 'gkip%sr%sg%st%d' % (code, root, k, v[0]); tags.append(t)
                    o.write('%s\t%s\t%s\n' % (os.path.join(W, name, t), t, json.dumps(dict(cell=v[1:], s0=OTHER[name].get(v[0]) or start(v[1:]), levels=[int(x) for x in lv], labels=[int(x) for x in labels.split(',')]))))
                todo.append((name, tags))
        r = subprocess.run([sys.executable, os.path.join(HERE, 'tile.py'), 'x', 'inf+', str(bi), str(bj), '.5', '.', 'x', '--state', os.path.join(W, 'state.npz'), '--labels', rows[0][2], '--cells', os.path.join(W, 'cells.tsv')], cwd=W, capture_output=True, text=True); bad = []
        for name, tags in todo:
            X = {}
            for t in tags:
                for p in 'PLT':
                    f = os.path.join(W, name, t, 'MMX_%s_%s.lean' % (t, p))
                    if os.path.exists(f): X[t, p] = rename.convert(open(f).read(), N)
            if len(X) < 3 * len(tags): e = os.path.join(W, name, tags[0], 'emit.out'); bad.append('%s was not closed: %s' % (name, ((open(e).read() if os.path.exists(e) else '') + r.stderr)[-300:])); continue
            if not name.startswith('MMX_'):
                for p in 'PLT': put('MMX_%s_%s' % (name, p), X[tags[0], p])
                continue
            imp, body, ax = [], [], []
            for t in tags:
                for p in 'PLT':
                    opt = 0; B = []
                    for l in X[t, p].split('\n'):
                        if l.startswith('import '):
                            n = l.split()[1]
                            if not n.startswith('MMX_') and n not in imp: imp.append(n)
                        elif l in ('set_option autoImplicit false', 'set_option maxRecDepth 100000') and opt < 2: opt += 1
                        elif l.startswith('#print axioms '): ax.append(l)
                        else: B.append(l)
                    body.append('\n'.join(B).strip('\n'))
            put(name, '\n'.join('import ' + n for n in imp) + '\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' + '\n\n'.join(body) + '\n\n' + '\n'.join(ax) + '\n')
    return bad


G = collections.defaultdict(list)
for r in ROWS.values(): c, q, _ = r[1].split('_'); G[c, q].append(r)
with ThreadPoolExecutor(int(os.environ.get('PROCESSES') or 1)) as X: bad = [b for q in X.map(lambda k: box(k[0], k[1], G[k]), G) for b in q]
for b in bad: print(b, file=sys.stderr)
sys.exit(1 if bad else 0)
