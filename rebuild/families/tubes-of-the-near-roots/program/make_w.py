"""make_w.py MODULE OUT: the four tubes of a near root in the chart W (MMN1B.KW.B<box>skipR<root>): make.py with the same two programs of the search, asked for these four solutions alone; the text round them stands in w_tubes.txt."""
import hashlib, itertools, json, lzma, os, re, subprocess, sys, tempfile
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__)); LIB = os.path.join(HERE, 'lib'); DATA = os.path.join(os.path.dirname(HERE), 'data'); MOD, OUT = sys.argv[1], sys.argv[2]
m = re.fullmatch(r'(MM\w+)\.(KW)\.B((?:\d+o\d+x){6})(skip)R(\d)', MOD)
if not m: sys.exit('not a name of this family: ' + MOD)
pre, group, box, mode, root = m.groups(); q = [x.replace('o', '/') for x in box.rstrip('x').split('x')]; NP = os.environ.get('PROCESSES') or str(min(12, len(os.sched_getaffinity(0))))
KEYS = sorted(itertools.product((5, 7, 8), repeat=6), key=lambda k: (k != (5,) * 6, [k[0] != k[5], k[1] != k[4], k[2] != k[3]], k))          # by which key two of the four classes are told apart, pair by pair; the sum of the table decides
env = dict(os.environ, E2MODE=mode[:4], SEEDROOTS=root, ROOTS=root, KILLMENU='T3re,T2,S,T3ab,KillK,KillK2,T3ab2')
if group == 'KF': env['UFLOOR'] = '1/34359738368'


def hx(h): return '(nathex%% "%s")' % (h[2:] if h.startswith('0x') else h)
def pair(p): return '(%s, %s)' % (hx(p[0]), hx(p[1]))
def ke(e): return '(.out %d)' % int(e[1]) if e[0] == 'out' else '(.conj %s)' % ke(e[1]) if e[0] == 'conj' else '(.mul %s %s)' % (ke(e[1]), ke(e[2]))


def ka(a):
    t = a[0]
    if t == 'ge': return '.ge %s %d' % (ke(a[1]), int(a[2]))
    if t == 'lt': return '.lt %s %s %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]))
    if t == 'ltQ': return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    return '.%s %s' % (t, ke(a[1]))


def tube(r):
    L = lambda x: '[' + ', '.join(x) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), L(pair(p) for p in r['cen']), L(str(int(x)) for x in r['rad']), L(L(pair(p) for p in row) for row in r['Y']), L(pair(p) for p in (r.get('seed') or [])), L(ka(a) for a in (r.get('atoms') or [])), L('(%s, %s, (nat_lit %d), (nat_lit %d))' % (hx(k[0]), hx(k[1]), int(k[2]), int(k[3])) for k in (r.get('keys') or [])))


def text(d, tag, deg):          # what stands before and behind the keys of the pairs
    R = d['roots'][root]; T = [t['rec'] for t in R['tubes'] if str(t.get('kind', '')) == 'W']; assert len(T) == 4, len(T)
    x = open(os.path.join(HERE, 'w_tubes.txt' if deg == '8' else 'w_tubes_10.txt')).read().replace('{BOX}', 'B%s%s' % (box, mode)).replace('{TAG}', tag).replace('{ROOT}', root)
    for i in range(4): x = x.replace('{RW%d}' % i, tube(T[i]))
    return x.split('{PAIRS}')


PAIRS = [(i, j) for i in range(4) for j in range(i + 1, 4)]


def keys(*k): return ', '.join('(%d, %d, %d)' % (i, j, v) for (i, j), v in zip(PAIRS, k))


def fitting(x, y):          # the text with the first keys that give the sum of the table
    h = hashlib.sha256(x.encode())
    for k in KEYS:
        g = h.copy(); g.update((keys(*k) + y).encode())
        if g.hexdigest()[:16] == want: return [x + keys(*k) + y]
    return []


FORMS = ['avx512', 'avx2'] if os.path.exists(os.environ.get('SAME_LIB') or '') else [None]          # the digits of the two kinds of processors on which the files were made; without a C compiler numpy as it is
LAUNCH = os.path.join(HERE, 'same_linear_algebra.py')
FAST = os.path.join(os.path.dirname(os.environ.get('SAME_LIB') or ''), 'linear.so')
if FORMS[0] and os.path.exists(FAST): env['LINEAR'] = FAST          # the arithmetic of the polynomials and Newton's method in C: the same numbers, eight times faster
want = None
with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
    for l in f:
        if l.startswith(MOD + '\t'): want = l.split()[1]; break
if want is None: print('the name is not in the table of sums; the first order is taken', file=sys.stderr)
p = os.path.join(OUT, *MOD.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); first = None


def put(t):          # whole, by one step: several calls may write into the same folder
    open(p + '.%d' % os.getpid(), 'w').write(t); os.replace(p + '.%d' % os.getpid(), p)


for kinds, deg, form in [(k, g, f) for k in ('W', 'LXBW') for g in ('8', '10') for f in FORMS]:
    with tempfile.TemporaryDirectory() as W:
        tag = 'N_%s_%s' % (box.rstrip('x').replace('x', '_'), mode); seeds, rec = os.path.join(W, 'seeds.json'), os.path.join(W, 'rec_%s.json' % tag); K = lambda n: os.path.join(DATA, 'kind_%s.json' % n); bad = None
        for a in ([os.path.join(LIB, 'mm_seeds_v3.py'), 'N', os.path.join(DATA, 'start_solutions.json')] + q[:3] + [seeds, q[5]], [os.path.join(LIB, 'mm_gen_box_v4.py'), K('U'), seeds, '3'] + q + [deg, '4' if deg == '8' else '5', '12', NP, rec] + ['%s:%s:%s' % (n, n, K(n)) for n in kinds]):
            r = subprocess.run([sys.executable, '-I', '-B'] + ([LAUNCH, form] if form else []) + a, env=dict(env, FORM='1' if form == 'avx2' else '0'), cwd=W, capture_output=True, text=True)
            if r.returncode: bad = '%s ended with a fault: %s' % (os.path.basename(a[0]), (r.stderr or r.stdout)[-400:]); break
        if bad: print(bad, file=sys.stderr); continue
        x, y = text(json.load(open(rec)), tag, deg); first = first or x + keys(*KEYS[0]) + y; good = fitting(x, y)
    if good: put(good[0]); sys.exit(0)
if first is None: sys.exit('no records')
if want is None: put(first); sys.exit(0)
put(first); print('no order gave the sum of the table: same names and statements, other last digits', file=sys.stderr); sys.exit(3)
