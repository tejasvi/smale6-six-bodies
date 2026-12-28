"""record.py MODULE OUT: the numbers of one box near one root (a file ..RecV1 of the package N3BTW), made again from the box and written below OUT.
data/number-files.tsv.xz has one line a file: module, kind, digits, a further word. The box (centre and half widths in tau, m2, t; o is a slash, m a minus) and the root stand in the name.
  E  the twelve classes that run off when the third parameter tends to zero, in a chart of their own with the parameters tau, m2, sig (t = sig^2); the word is the end of the record's name:
     px6 the first series, px6u46tw the second with a narrower tube of the root (radius 2^-46 at least) and an inverse whose first two rows have exact zeros
  L  a base box: 104 classes
  W  the four classes of the same base box that run together with X = Y, in a chart of their own; the word names the base file and the edition of the record
  digits: a = small linear systems are solved with the digits of a processor with AVX-512, d = without; linear.c gives both on every processor.
data/equations.json has the equations, tests and keys of the kinds L, X, B, W and U (the root) of a base box, data/twelve_*.json those of the twelve classes, data/solutions_at_the_reference_point.json the 120 solutions near each root at one point.
The three C parts are compiled at every call; RECORD_LIB may name a folder with exact_checks.so, lib_linear.so and lib_same_digits.so instead. PROCESSES: how many processes (default 4)."""
import json
import lzma
import os
import re
import shutil
import subprocess
import sys
import tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
MEMORY = dict(MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456')


def place(source, target):
    """copies a finished file to its place in one step, so that a call beside this one never reads half a file"""
    part = os.path.join(os.path.dirname(target), '.%s.part%d' % (os.path.basename(target), os.getpid()))
    shutil.copyfile(source, part)
    os.replace(part, target)


def row(module):
    with lzma.open(os.path.join(DATA, 'number-files.tsv.xz'), 'rt') as f:
        for line in f:
            if line.startswith(module + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such file in data/number-files.tsv.xz: ' + module)


# ---- the text ----------------------------------------------------------------

def number(h):
    return '(nathex%% "%s")' % (h[2:] if h.startswith('0x') else h)


def pairs(q):
    return '[' + ', '.join('(%s, %s)' % (number(a), number(b)) for a, b in q) + ']'


def term(e):
    return '(.out %d)' % int(e[1]) if e[0] == 'out' else '(.%s %s)' % (e[0], ' '.join(term(x) for x in e[1:]))


def test(a):
    n = {'ge': 1, 'lt': 2, 'imNe': 1, 'reNeg': 1, 'reNegS': 1, 'ltQ': 2}[a[0]]
    return ' '.join(['.' + a[0]] + [term(x) for x in a[1:1 + n]] + ['%d' % int(x) for x in a[1 + n:]])


def tube(r):
    """kind, centre (polynomials in the three parameters), radii, approximate inverse, start point, tests, keys that tell tubes apart"""
    return '⟨%d, %s, [%s], [%s], [], [%s], [%s]⟩' % (int(r['kind']), pairs(r['cen']), ', '.join('%d' % int(x) for x in r['rad']), ', '.join(pairs(y) for y in r['Y']), ', '.join(test(a) for a in r.get('atoms') or []),
                                                     ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (number(q[0]), number(q[1]), int(q[2]), int(q[3])) for q in r.get('keys') or []))


START = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n\n'


def box_text(module, record, root, d, writer, kinds):
    package, name = module.rsplit('.', 1)
    R = d['roots'][root]
    keep = [i for i, t in enumerate(R['tubes']) if t['kind'] in kinds]
    new = {i: n for n, i in enumerate(keep)}
    k = len(keep)
    key, second, sign = [[0] * k for _ in range(k)], [[0] * k for _ in range(k)], [[False] * k for _ in range(k)]
    met = 0
    for i, j, c in R['pairs']:
        if i in new and j in new:
            key[new[i]][new[j]] = int(c)
            met += 1
    for i, j, c, s in R['quads']:
        if i in new and j in new:
            second[new[i]][new[j]], sign[new[i]][new[j]] = int(c), bool(s)
    if met != k * (k - 1) // 2:
        sys.exit('two tubes are not told apart')
    table = lambda m, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in line) + ']' for line in m) + ']'
    space = '%s.D3PTMT.%s' % (package, name[:-5])
    return ''.join(['import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n' + START, '/-! # %s (%s): far root %s of %s\n%d class records, 1 u-tube record. -/\n\n' % (module, writer, root, record, k),
                    'namespace %s\n\nopen PTM PTMCore1\n\n' % space,
                    'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in map(int, d['box']['cs'])),
                    'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % int(h) for h in d['box']['hs']), 'theorem box_ok : boxB LAY_n3d8s184 CS HS = true := by decide +kernel\n\n',
                    'noncomputable def RU : TubeC := %s\n\n' % tube(R['utube'])] + ['noncomputable def RC%d : TubeC := %s\n\n' % (n, tube(R['tubes'][i]['rec'])) for n, i in enumerate(keep)] +
                   ['noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(k)), 'def KSM : List (List Nat) := %s\n\n' % table(key, str), 'def KNM : List (List Nat) := %s\n\n' % table(second, str),
                    'def SGM : List (List Bool) := %s\n\n' % table(sign, lambda b: 'true' if b else 'false'), 'end %s\n' % space])


def four_text(module, record, root, d, base):
    space = module[:-5]
    leaf = base.replace('.PMk', '.D3PTMT.PMk')
    T = [t for t in d['roots'][root]['tubes'] if t['kind'] == 'W']
    if len(T) != 4:
        sys.exit('%d of the four classes came out' % len(T))
    return ''.join(['import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\nimport NatLit\nimport %sRecV1\n\n' % base + START,
                    '/-! # %s RecV1 (t2Hand1 py/pmw_emit_kwt_v2.py): the PM W block of far root %s of %s (sha-pinned by the caller):\n' % (space, root, record),
                    "box / u-record = the leaf's `%s.CS` / `HS` / `RU` (%sRecV1), the 4 W records `RW0 .. RW3` (record tube indices [104, 105, 106, 107]), `RW`. Literal formats as npgNearPM1\nemit_tab_leaf_lab_v1.py / mmNear1 emit_tab_leaf_v8k.py. -/\n\n" % (leaf, base),
                    'namespace %s\n\nopen PTM PTMCore1\n\n' % space] +
                   ['/-- record tube %d (cls %d, %s) -/\nnoncomputable def RW%d : PTMCore1.TubeC := %s\n\n' % (104 + n, 104 + n, t['kill_note'], n, tube(t['rec'])) for n, t in enumerate(T)] +
                   ['noncomputable def RW : List PTMCore1.TubeC := [RW0, RW1, RW2, RW3]\n\nend %s\n' % space])


# ---- the numbers -------------------------------------------------------------

def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    _, kind, digits, word = row(module)
    name, root = re.fullmatch(r'.*?[EB]((?:m?\d+(?:o\d+)?x){5}\d+o\d+)w?\.?[rR]([12])RecV1', module).groups()
    box = [x.replace('m', '-').replace('o', '/') for x in name.split('x')]
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', SKY='1' if (os.environ.get('DIGITS') or digits) == 'a' else '0', **MEMORY)
    procs = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()
    data = lambda x: os.path.join(DATA, x + '.json')
    mine = lambda x: os.path.join(work, x + '.json')

    def run(prog, *args, **e):
        log = os.path.join(work, prog + '.txt')
        with open(log, 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(log).read()[-400:]))

    def library(name):
        d = os.environ.get('RECORD_LIB')
        if d:
            return os.path.join(d, name + '.so')
        if not shutil.which(os.environ.get('CC', 'cc')):
            sys.exit('a C compiler is needed (cc, or the one that the variable CC names): nothing was written')
        p = os.path.join(work, name + '.so')
        subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off', '-march=x86-64-v3', '-fPIC', '-shared', '-o', p, os.path.join(HERE, name.replace('lib_', '') + '.c'), '-lm'], check=True)
        return p

    try:
        env['EXACT_CHECKS'] = library('exact_checks')
        env['LINEAR'] = library('lib_linear')
        env['LD_PRELOAD'] = library('lib_same_digits')   # numpy asks the C library for lengths and roots of complex numbers, and C libraries differ in the last digit
        end = [mine('start'), '3', *box, '8', '4', '12', procs, mine('made')]
        if kind == 'E':
            run('lp1_e2lowseeds_lab_v2.py', *box[:3], '1,2', mine('start'), LABEL='PM', T1MIN='0.12')
            run('lp1_gen_box_v12.py', data('twelve_root'), *end, 'NAs:NAs:' + data('twelve_NAs'), 'NBs:NBs:' + data('twelve_NBs'), KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', ROOTS=root,
                **(dict(UBITS='46', YBLOCK='1') if word == 'px6u46tw' else {}))
        else:
            with open(data('equations')) as f:
                equations = json.load(f)
            for k, e in equations.items():
                with open(mine(k), 'w') as f:
                    json.dump(e, f)
            run('start_near_the_root.py', data('solutions_at_the_reference_point'), *box[:3], mine('start'), box[5], E2MODE='skip', LAB='PM', SEEDROOTS='1,2', SEEDRES='1e-7')
            run('mm_gen_box_v4.py', mine('U'), *end, *('%s:%s:%s' % (k, k, mine(k)) for k in ('W' if kind == 'W' else 'LXBW')), KILLMENU='T3re,T2,S,T3ab,KillK,KillK2,KillK7,T3ab2', D2='1', D3='-1', ROOTS=root)
        with open(mine('made')) as f:
            made = json.load(f)
        record = name.replace('x', '_')
        if kind == 'E':
            text = box_text(module, 'rec_e_%s_%s.json' % (record, word), root, made, 'spsNearH1 gen/emit_tab_leaf_ns_v2.py', ('NAs', 'NBs'))
        elif kind == 'L':
            text = box_text(module, 'rec_b_%s.json' % record, root, made, 'gen/emit_tab_leaf_v8.py', 'LXB')
        else:
            base, edition = re.fullmatch(r'(.*?)((?:_u2)?)', word).groups()
            text = four_text(module, 'rec_b_%s%s.json' % (record, edition), root, made, '%sB%sr%s' % (base, name, root))
        with open(mine('text'), 'w', encoding='utf-8') as f:
            f.write(text)
        target = os.path.join(out, *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(target), exist_ok=True)
        place(mine('text'), target)
    finally:
        shutil.rmtree(work)


main()
