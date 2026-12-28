"""make.py MODULE OUT: the records of one near root on one box of the masses (MMN1B.KB.B<box>skip.R<root>RecV1, MMN1B.KE.B<box>only.R<root>RecV1). Everything follows from the name: centres and half widths of the box as fractions, the root, the kind of the box; the solutions are followed from data/start_solutions.json to the centre of the box. The last digits hang on the kind of processor on which our file was made: up to four settings are tried until the text has the sum of data/sums.tsv.xz; a few boxes have polynomials of degree 10 in place of 8."""
import hashlib, json, lzma, os, re, subprocess, sys, tempfile
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__)); LIB = os.path.join(HERE, 'lib'); DATA = os.path.join(os.path.dirname(HERE), 'data'); MOD, OUT = sys.argv[1], sys.argv[2]
m = re.fullmatch(r'(MM\w+)\.(\w+)\.B((?:\d+o\d+x){6})(skip|onlyw?)\.R(\d)RecV1', MOD)
if not m: sys.exit('not a name of this family: ' + MOD)
pre, group, box, mode, root = m.groups(); q = [x.replace('o', '/') for x in box.rstrip('x').split('x')]; NP = os.environ.get('PROCESSES') or str(min(12, len(os.sched_getaffinity(0))))
HEADS = ['/-! # %s (mmNear1 tools/emit_tab_leaf_v8k2.py): far root %s of rec_%s.json', '/-! # %s (mmNear1 tools/emit_tab_leaf_v8k.py): far root %s of rec_%s.json'] if mode == 'skip' else ['/-! # %s (gen/emit_tab_leaf_v8.py): far root %s of rec_%s.json']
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


def text(d, tag, head, wide=None, deg='8'):
    R = d['roots'][root]; u = R['utube']; u = u if wide is None else dict(u, rad=[wide], keys=[list(k[:3]) + [wide] for k in u['keys']]); ki = [i for i, t in enumerate(R['tubes']) if str(t.get('kind', '')) != 'W']; new = {a: b for b, a in enumerate(ki)}; T = [R['tubes'][i]['rec'] for i in ki]; K = len(T); ns = '%s.%s.B%s%s.D3PTMT.R%s' % (pre, group, box, mode, root)
    ks = [[0] * K for _ in range(K)]; kn = [[0] * K for _ in range(K)]; sg = [[False] * K for _ in range(K)]
    for i, j, k in R.get('pairs') or []:
        if int(i) in new and int(j) in new: i, j = sorted((new[int(i)], new[int(j)])); ks[i][j] = int(k)
    for i, j, k, s in R.get('quads') or []:
        if int(i) in new and int(j) in new: i, j = sorted((new[int(i)], new[int(j)])); kn[i][j] = int(k); sg[i][j] = bool(s)
    mat = lambda M, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in row) + ']' for row in M) + ']'; num = lambda c: '(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1)
    o = ['import PTMCore1.RBCoreV2\nimport PTMCore1.LayV%d\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n' % (1 if deg == '8' else 2), head % (MOD, root, tag) + '\n%d class records, 1 u-tube record. -/\n' % K, 'namespace %s\n\nopen PTM PTMCore1\n' % ns,
         'def CS : List Int := [%s]\ndef HS : List Nat := [%s]\n' % (', '.join(num(int(c)) for c in d['box']['cs']), ', '.join('(nat_lit %d)' % int(h) for h in d['box']['hs'])), 'theorem box_ok : boxB LAY_n3d%ss184 CS HS = true := by decide +kernel\n' % deg, 'noncomputable def RU : TubeC := %s\n' % tube(u)]
    o += ['noncomputable def RC%d : TubeC := %s\n' % (i, tube(r)) for i, r in enumerate(T)] + ['noncomputable def R : List TubeC := [%s]\n' % ', '.join('RC%d' % i for i in range(K)), 'def KSM : List (List Nat) := %s\n' % mat(ks, str), 'def KNM : List (List Nat) := %s\n' % mat(kn, str), 'def SGM : List (List Bool) := %s\n' % mat(sg, lambda b: 'true' if b else 'false'), 'end %s\n' % ns]
    return '\n'.join(o)


WIDE = [1 << k for k in range(20, 32)] if mode == 'onlyw' else [None]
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


for deg, form in [(g, f) for g in ('8', '10') for f in FORMS]:
    with tempfile.TemporaryDirectory() as W:
        tag = 'N_%s_%s' % (box.rstrip('x').replace('x', '_'), mode); seeds, rec = os.path.join(W, 'seeds.json'), os.path.join(W, 'rec_%s.json' % tag); K = lambda n: os.path.join(DATA, 'kind_%s.json' % n); bad = None
        for a in ([os.path.join(LIB, 'mm_seeds_v3.py'), 'N', os.path.join(DATA, 'start_solutions.json')] + q[:3] + [seeds, q[5]], [os.path.join(LIB, 'mm_gen_box_v4.py'), K('U'), seeds, '3'] + q + [deg, '4' if deg == '8' else '5', '12', NP, rec] + ['%s:%s:%s' % (n, n, K(n)) for n in ('LXBW' if mode == 'skip' else 'LB')]):
            r = subprocess.run([sys.executable, '-I', '-B'] + ([LAUNCH, form] if form else []) + a, env=dict(env, FORM='1' if form == 'avx2' else '0'), cwd=W, capture_output=True, text=True)
            if r.returncode: bad = '%s ended with a fault: %s' % (os.path.basename(a[0]), (r.stderr or r.stdout)[-400:]); break
        if bad: print(bad, file=sys.stderr); continue
        d = json.load(open(rec)); T = [text(d, tag, h, w, deg) for h in HEADS for w in WIDE]; first = first or T[0]; good = [x for x in T if want is None or hashlib.sha256(x.encode()).hexdigest()[:16] == want]
    if good: put(good[0]); sys.exit(0)
if first is None: sys.exit('no records')
if want is None: put(first); sys.exit(0)
put(first); print('no order gave the sum of the table: same names and statements, other last digits', file=sys.stderr); sys.exit(3)
