"""number_file.py MODULE OUT: the numbers of one box near one root (a file ..RecV1), made again from the box and the root.

data/number-files.tsv.xz has one line a file: module, record, tubes, way, writer.
  record  the name of the record as it stands in the head of the file; * stands for the box as it is written in the name of the module.
          Its first letters say which solutions are followed: b all classes near the root (or all but the twelve that run off when the third parameter tends to zero), g only
          those twelve, e the same twelve in a chart of their own, N boxes beside a curve on which two solutions run together (four classes have a chart of their own there; they are
          followed too, because the tube of the unknown u has to hold them, but their tubes stand in another file), fam.. only the classes named in the line, on a small box
  tubes   how many tubes the file has, or the names of the classes if they are few
  way     PROGRAM/PROCESSOR: PROGRAM 8 = lp1_gen_box_v8.py, 13 = lp1_gen_box_v13.py, 16 = lp1_gen_box_v16.py, N and NP = mm_gen_box_v4.py with the shorter and the longer list of tests (a third word f35:
          the radius of the tube of u is at least 2^-35; t0, t46: other least sizes in lp1_gen_box_v13.py; d and a number n: the disc of u has the
          radius 2^-n, d0 none; m and numbers: these tubes, counted from 0, stand at the end of the file, because they got their test in a second run; r: only this root is followed, the other one
          has a solution that is lost on the way).
          PROCESSOR = the kernels of the linear algebra library that numpy uses. They change the last digits of the numbers, so the setting belongs to the record.
  writer  the first word in the head of the file: which program printed it
Environment: PROCESSES how many processes (default 4); RECORD_LIB a folder with exact_checks.so, lib_linear.so and lib_same_digits.so. Without it exact_checks.c (the whole number arithmetic, faster),
linear.c (the few steps of linear algebra, with the last digits of either processor on every processor) and same_digits.c (length and root of a complex number, with the same last digits
under every C library) are compiled at every call. Without a C compiler Python and numpy do the same work; then a needs a
processor with AVX-512."""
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
PROCESSOR = {      # SKY is for linear.c; the other words are for numpy's own library, where there is no C compiler
    'a': dict(SKY='1', OPENBLAS_CORETYPE='SkylakeX'),
    'd': dict(SKY='0', OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'),
}
MEMORY = dict(MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456')
TESTS = 'T3re,T2,S,T3ab,KillK,KillK2,T3ab2'      # the tests that keep a tube away from the walls, in the order in which they are tried
SIZES = ('8', '4', '12')


def row(module):
    with lzma.open(os.path.join(DATA, 'number-files.tsv.xz'), 'rt') as f:
        for line in f:
            if line.startswith(module + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such file in data/number-files.tsv.xz: ' + module)


def data(x):
    return os.path.join(DATA, x)


def kind(letter, name):
    return '%s:%s:%s' % (letter, letter, data(name))


# ---- the text ----------------------------------------------------------------

def number(h):
    return '(nathex%% "%s")' % (h[2:] if h.startswith('0x') else h)


def pairs(q):
    return '[' + ', '.join('(%s, %s)' % (number(a), number(b)) for a, b in q) + ']'


def term(e):
    if e[0] == 'out':
        return '(.out %d)' % int(e[1])
    return '(.%s %s)' % (e[0], ' '.join(term(x) for x in e[1:]))


def test(a):
    n = {'ge': 1, 'lt': 2, 'imNe': 1, 'reNeg': 1, 'reNegS': 1, 'ltQ': 2}[a[0]]
    return ' '.join(['.' + a[0]] + [term(x) for x in a[1:1 + n]] + ['%d' % int(x) for x in a[1 + n:]])


def tube(r):
    """kind, centre (polynomials in the three parameters), radii, approximate inverse, start point, tests, keys that tell tubes apart"""
    return '⟨%d, %s, [%s], [%s], %s, [%s], [%s]⟩' % (
        int(r['kind']), pairs(r['cen']), ', '.join('%d' % int(x) for x in r['rad']), ', '.join(pairs(y) for y in r['Y']), pairs(r.get('seed') or []),
        ', '.join(test(a) for a in r.get('atoms') or []),
        ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (number(q[0]), number(q[1]), int(q[2]), int(q[3])) for q in r.get('keys') or []))


def text(module, record, root, made, writer, last=()):
    prefix, name = module.rsplit('.', 1)
    with open(made) as f:
        d = json.load(f)
    R = d['roots'][root]
    keep = [i for i, t in enumerate(R['tubes']) if t['kind'] != 'W' and int(t['rec']['kind']) != 4]
    keep = [i for n, i in enumerate(keep) if n not in last] + [keep[n] for n in last]
    new, k = {i: n for n, i in enumerate(keep)}, len(keep)
    same, near, sign = [[0] * k for _ in range(k)], [[0] * k for _ in range(k)], [[False] * k for _ in range(k)]
    met = set()
    for i, j, c in R.get('pairs') or []:
        if i in new and j in new:
            i, j = sorted((new[i], new[j]))
            same[i][j] = int(c)
            met.add((i, j))
    for i, j, c, s in R.get('quads') or []:
        if i in new and j in new:
            i, j = sorted((new[i], new[j]))
            near[i][j], sign[i][j] = int(c), bool(s)
    if len(met) != k * (k - 1) // 2:
        sys.exit('two tubes are not told apart')
    table = lambda m, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in line) + ']' for line in m) + ']'
    box = d['box']
    out = ['import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n',
           '/-! # %s (%s): far root %s of %s.json\n%d class records, 1 u-tube record. -/\n\n' % (module, writer, root, record, k),
           'namespace %s.D3PTMT.%s\n\nopen PTM PTMCore1\n\n' % (prefix, name[:-5]),
           'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in map(int, box['cs'])),
           'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % int(h) for h in box['hs']),
           'theorem box_ok : boxB LAY_n3d8s184 CS HS = true := by decide +kernel\n\n',
           'noncomputable def RU : TubeC := %s\n\n' % tube(R['utube'])]
    out += ['noncomputable def RC%d : TubeC := %s\n\n' % (n, tube(R['tubes'][i]['rec'])) for n, i in enumerate(keep)]
    out += ['noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(k)),
            'def KSM : List (List Nat) := %s\n\n' % table(same, str), 'def KNM : List (List Nat) := %s\n\n' % table(near, str),
            'def SGM : List (List Bool) := %s\n\n' % table(sign, lambda b: 'true' if b else 'false'), 'end %s.D3PTMT.%s\n' % (prefix, name[:-5])]
    return ''.join(out)


# ---- the numbers -------------------------------------------------------------

def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    _, record, tubes, way, writer = row(module)
    way = os.environ.get('WAY') or way      # another way, to try it
    box_name, root = re.fullmatch(r'.*?([0-9om]+(?:x[0-9om]+){5})[^.]*\.R([12])RecV1', module).groups()
    record = record.replace('*', box_name.replace('x', '_'))
    box, rest = re.fullmatch(r'rec_[A-Za-z]+_((?:[0-9om]+_){5}[0-9om]+)(.*)', record).groups()
    box = [x.replace('o', '/').replace('m', '-') for x in box.split('_')]      # centre and half widths in the three parameters
    program, processor, *special = way.split('/')
    last = [int(x) for s in special if s[0] == 'm' for x in s[1:].split('.')]
    disc = [s[1:] for s in special if s[0] == 'd']
    few = [] if tubes.isdigit() else tubes.split(',')
    count = len(few) or int(tubes)
    name = re.search(r'_(u?f)(\d+)', rest)
    if not disc and name and (name[1] == 'uf' or few):
        disc = [name[2]]
    if not disc and few:
        disc = ['35']
    disc = '' if not disc or disc == ['0'] else '%s:1/%d' % (root, 1000 if disc == ['3'] else 2 ** int(disc[0]))      # the disc of u is at least this large, so that a neighbour box can hold it
    roots = root if count < 12 or 'r' in special else '1,2'
    env = {k: v for k, v in os.environ.items() if not re.match(r'LD_PRELOAD|OPENBLAS_|NPY_|OMP_|MKL_|E2|SEED|ROOTS|UDISC|UFLOOR|UTUBE|YBLOCK|KILLMENU|KIDX|TRACKER|XYCHART|HTRK|BCUT|BFORCE|FAST|FULL', k)}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', **MEMORY, **PROCESSOR[processor])
    processes = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()

    def run(prog, *args, must=True, **e):
        log = os.path.join(work, prog + '.txt')
        with open(log, 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode and must:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(log).read()[-400:]))
        return r.returncode == 0

    def library(name, source, *options):
        d = os.environ.get('RECORD_LIB')
        if d:
            return os.path.join(d, name)
        p, cc = os.path.join(work, name), os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
        if cc and subprocess.run([cc, '-O3', '-march=x86-64-v3', *options, '-fPIC', '-shared', '-o', p, os.path.join(HERE, source), '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
            return p

    start, made = os.path.join(work, 'start.json'), os.path.join(work, 'record.json')

    def follow(prog, first, *modes):
        """the start points: the solutions followed from the reference point to the centre of the box; the first way that ends well counts"""
        for i, e in enumerate(modes):
            if run(prog, 'track', data('solutions_at_the_reference_point.json'), *box[:3], os.path.join(work, 'followed.json'), box[5], must=i + 1 == len(modes), VCROSS='off', SEEDROOTS=roots, **e):
                break
        run(first, os.path.join(work, 'followed.json'), start)

    def choose():
        """only this root, and only the classes of the line in its order"""
        with open(start) as f:
            s = json.load(f)
        s['seeds'] = [x for x in s['seeds'] if str(x['root']) == root]
        if few:
            name = {x['fam'] + str(int(x['cls'])): x for x in s['seeds']}
            s['seeds'] = [name[x] if x in name else dict(name['L' + x[3:]], fam='LPH') for x in few]      # LPH: a class of chart L with a longer list of tests
            s['roots'] = {root: s['roots'][root]}
        with open(start, 'w') as f:
            json.dump(s, f)

    try:
        for word, lib in (('EXACT_CHECKS', library('exact_checks.so', 'exact_checks.c')), ('LINEAR', library('lib_linear.so', 'linear.c', '-ffp-contract=off')),
                          ('LD_PRELOAD', library('lib_same_digits.so', 'same_digits.c', '-ffp-contract=off'))):      # the last: numpy asks the C library for lengths and roots of complex numbers, and C libraries differ there
            if lib:
                env[word] = lib
        end = (start, '3', *box, *SIZES, processes, made)
        if program == '13':
            floor = re.search(r'_f(\d+)', rest)
            run('lp1_e2lowseeds_v1.py', *box[:3], roots, start)
            choose()
            size = dict(UTUBE_EXP='40', YBLOCK='1', UFLOOR='1/%d' % 2 ** int(floor[1])) if floor else dict(UTUBE_EXP='46', YBLOCK='1') if special == ['t46'] else {}
            run('lp1_gen_box_v13.py', data('kind_U_twelve.json'), *end, kind('NAs', 'kind_NAs.json'), kind('NBs', 'kind_NBs.json'), KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', ROOTS=root, **size)
        elif program in ('N', 'NP'):
            for i, r in enumerate([root, ''] if few else ['']):
                if run('mm_seeds_v3.py', 'N', data('solutions_at_the_reference_point.json'), *box[:3], start, box[5], must=i == (1 if few else 0), SEEDROOTS=r, E2MODE='only' if count == 12 else 'skip'):
                    break
            choose()
            left = kind('L', 'kind_L_near_curve.json' if program == 'NP' else 'kind_L_first.json')
            charts = [left, kind('B', 'kind_B.json')] if count == 12 else [left, kind('X', 'kind_X_first.json'), kind('B', 'kind_B.json'), kind('W', 'kind_W.json')]
            run('mm_gen_box_v4.py', data('kind_U.json'), *end, *charts, KILLMENU=TESTS + (',Klt,Klt2,Opp1,Opp2' if program == 'NP' else ''), ROOTS=root,
                **(dict(UFLOOR='1/34359738368') if special == ['f35'] else {}))
        elif program == '16':
            follow('lp1_seedcont_v7.py', 'lp1_seeds2gen_v2.py', dict(E2MODE='skip', SEEDRES='1e-7'))
            choose()
            run('lp1_gen_box_v16.py', data('kind_U.json'), *end, kind('L', 'kind_L_first.json'), kind('X', 'kind_X_fourth.json'), kind('B', 'kind_B.json'), kind('LPH', 'kind_LPH.json'),
                KILLMENU=TESTS + ',Ss,Klt,Klt2,Hold', KIDX_EXTRA='LPH:3', UDISC=disc, ROOTS=root)
        else:
            modes = [dict(E2MODE='auto', E2SKIP_THI='0'), dict(E2MODE='skip')] if few else [dict(E2MODE='only' if count == 12 else 'auto' if count > 108 else 'skip')]
            follow('lp1_seedcont_v6.py', 'lp1_seeds2gen_v2.py', *[dict(m, SEEDRES=s) for s in ('1e-7', '1e9') for m in modes])
            choose()
            run('lp1_gen_box_v8.py', data('kind_U.json'), *end, kind('L', 'kind_L_first.json'), kind('X', 'kind_X_first.json'), kind('B', 'kind_B.json'), KILLMENU=TESTS,
                UDISC=disc, ROOTS=root)
        t = text(module, record, root, made, writer, last)
        target = os.path.join(out, *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, 'w', encoding='utf-8') as f:
            f.write(t)
    finally:
        shutil.rmtree(work)


main()
