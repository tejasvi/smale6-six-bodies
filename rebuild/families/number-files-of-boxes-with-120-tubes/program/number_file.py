"""number_file.py MODULE OUT: the numbers of one box with 120 tubes near one root (a file ..RecV1), made again from the box and the root.

data/number-files.tsv.xz has one line a file: module, record, chart, box, start, kinds, tests, processor, kind of u, writer.
  record     the name of the record as it stands in the head of the file; * stands for the name of the module between the package and the root
  chart      LABEL/BASE: LABEL MP or PM says which of the three points of the limit is followed at which root; BASE is the chart of the parameters: T (mu, theta, t), W, and twelve corner charts
  box        centre and half widths in the three parameters of the chart
  start      mu, theta, t of the centre for the start points in the corner charts, with the digits that were used then
  kinds      kinds of tubes behind the five kinds of the band, in the order of the file (data/equations.tsv.xz has the equations of every kind)
  tests      which list of tests keeps the tubes away from the points that do not count (LISTS below)
  processor  the kernels of the linear algebra library that numpy uses. They change the last digits of the numbers, so the setting belongs to the record. Two letters: the kinds of the
             band and the further kinds were made in two runs and then put together
  u          the number under which the kernel's table has the equations of the tube of u; an n behind it: the three tables of keys carry the word noncomputable;
             a p: behind the end stand lines that let Lean print the axioms of every definition
  writer     the first words in the head of the file: which program printed it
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
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
PROCESSOR = {      # SKY is for linear.c; the other words are for numpy's own library, where there is no C compiler
    'a': dict(SKY='1', OPENBLAS_CORETYPE='SkylakeX'),
    'd': dict(SKY='0', OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'),
}
MEMORY = dict(MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456')
FIRST = 'Kgt,Kgt2,T3re,T2,S,T3ab,'
CORNER = 'Kgt,Kgt2,T3re,T2a,T2ac,T2,S,T3ab,kHd,T2c,T2cc,Kgt1,SVim,SVimc,SVre,KillK2,T3ab2,KillK7'
LISTS = {
    'm12': FIRST + 'SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7',
    'm13': FIRST + 'SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7,T3c,T3cc,H0',
    'p16': FIRST + 'SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7,T2a,T2ac',
    'p18': 'Kgt,Kgt2,T3re,T2a,T2ac,T2,S,T3ab,SVim,SVimc,SVre,T2c,T2cc,Kgt1,T3ab2,KillK7',
    'w1': 'PHW3,PHW3r,Kgt,Kgt2,T3re,T2,S,T3ab,SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7,T2a,T2ac',
    'w4': 'PHW3,PHW3r,Kgt,Kgt2,T3re,S,T3ab,SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7,T2a,T2ac',
    'w5': 'PHW3,PHW3r,Kgt,Kgt2,T3re,T2a,T2ac,S,T3ab,SVim,SVimc,SVre,T2c,T2cc,KillK2,Kgt1,T3ab2,KillK7',
    'cA': CORNER,
    'cQ': CORNER + ',T3c,T3cc,H0',
}
BAND = ('BA', 'BBp', 'BBm', 'BC', 'BX')      # kinds 0 to 4: four charts of the band and the crossing
KIND = {11: 'XEL', 12: 'XEC', 13: 'XL', 14: 'XC', 16: 'XBL', 17: 'XBC', 18: 'XLV', 19: 'XLVT', 20: 'XCT', 22: 'XLVT22', 32: 'XLVT32'}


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
    if e[0] == 'out':
        return '(.out %d)' % int(e[1])
    return '(.%s %s)' % (e[0], ' '.join(term(x) for x in e[1:]))


def test(a):
    n = {'ge': 1, 'lt': 2, 'imNe': 1, 'reNeg': 1, 'reNegS': 1, 'ltQ': 2}[a[0]]
    return ' '.join(['.' + a[0]] + [term(x) for x in a[1:1 + n]] + ['%d' % int(x) for x in a[1 + n:]])


def tube(r, kind=None):
    """kind, centre (polynomials in the three parameters), radii, approximate inverse, start point, tests, keys that tell tubes apart"""
    return '⟨%d, %s, [%s], [%s], %s, [%s], [%s]⟩' % (
        int(r['kind']) if kind is None else kind, pairs(r['cen']), ', '.join('%d' % int(x) for x in r['rad']), ', '.join(pairs(y) for y in r['Y']), pairs(r.get('seed') or []),
        ', '.join(test(a) for a in r.get('atoms') or []),
        ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (number(q[0]), number(q[1]), int(q[2]), int(q[3])) for q in r.get('keys') or []))


def text(module, record, root, made, writer, u):
    word = 'noncomputable def' if 'n' in u else 'def'
    asked = 'p' in u
    u = u.rstrip('np')
    prefix, name = module.rsplit('.', 1)
    with open(made) as f:
        d = json.load(f)
    R = d['roots'][root]
    k = len(R['tubes'])
    same, near, sign = [[0] * k for _ in range(k)], [[0] * k for _ in range(k)], [[False] * k for _ in range(k)]
    met = set()
    for i, j, c in R.get('pairs') or []:
        i, j = sorted((i, j))
        same[i][j] = int(c)
        met.add((i, j))
    for i, j, c, s in R.get('quads') or []:
        i, j = sorted((i, j))
        near[i][j], sign[i][j] = int(c), bool(s)
    if k != 120 or len(met) != k * (k - 1) // 2:
        sys.exit('%d tubes, %d pairs told apart' % (k, len(met)))
    table = lambda m, f: '[' + ',\n  '.join('[' + ', '.join(f(x) for x in line) + ']' for line in m) + ']'
    box = d['box']
    band = 'corner' not in writer
    space = '%s.%s%s' % (prefix, 'D3PTMT.' if band else '', name[:-5])
    out = ['import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n',
           '/-! # %s (%s): %s %s of %s.json\n%d class records, 1 u-tube record%s. -/\n\n' % (module, writer, 'far root' if band else 'root', root, record, k, '' if band else ' (kind %s)' % u),
           'namespace %s\n\nopen PTM PTMCore1\n\n' % space,
           'def CS : List Int := [%s]\n' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in map(int, box['cs'])),
           'def HS : List Nat := [%s]\n\n' % ', '.join('(nat_lit %d)' % int(h) for h in box['hs']),
           'theorem box_ok : boxB LAY_n3d8s184 CS HS = true := by decide +kernel\n\n',
           'noncomputable def RU : TubeC := %s\n\n' % tube(R['utube'], int(u))]
    out += ['noncomputable def RC%d : TubeC := %s\n\n' % (n, tube(t['rec'])) for n, t in enumerate(R['tubes'])]
    out += ['noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(k)),
            '%s KSM : List (List Nat) := %s\n\n' % (word, table(same, str)), '%s KNM : List (List Nat) := %s\n\n' % (word, table(near, str)),
            '%s SGM : List (List Bool) := %s\n\n' % (word, table(sign, lambda b: 'true' if b else 'false')), 'end %s\n' % space]
    if asked:
        out.append('\n' + ''.join('#print axioms %s.%s\n' % (space, x) for x in ['CS', 'HS', 'box_ok', 'RU'] + ['RC%d' % i for i in range(k)] + ['R', 'KSM', 'KNM', 'SGM']))
    return ''.join(out)


# ---- the numbers -------------------------------------------------------------

def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    _, record, chart, box, start, kinds, tests, processor, u, writer = row(module)
    start, tests, processor = os.environ.get('START') or start, os.environ.get('TESTS') or tests, os.environ.get('PROCESSOR') or processor      # other settings, to try them
    stem, root = re.fullmatch(r'[^.]+\.(.*?)_?R([12])RecV1', module).groups()
    record = record.replace('*', stem)
    label, base = chart.split('/')
    box = box.split(' ')
    kinds = [int(x) for x in kinds.split(',')] if kinds else []
    env = {k: v for k, v in os.environ.items() if not re.match(r'LD_PRELOAD|OPENBLAS_|NPY_|OMP_|MKL_|SEED|ROOTS|KILLMENU|KINDIDX|FAST|FULL|DROP|FAMS|KEEPBASE|T3CUT|XBASE|TBASE|LAB$|PINC|DPS|MUSTEP|MINSTEP|NSUB|VSCT', k)}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', LAB=label, ROOTS=root, SEEDROOTS=root, **MEMORY)
    if base == 'T' or label == 'PM':
        env.update(T3CUT='1.0' if base == 'W' else '0.3', SEEDDROP='1')      # below this t the classes at the third solution come from the two later programs
    processes = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()

    def run(prog, *args, kernels=processor[0], **e):
        log = os.path.join(work, prog + '.txt')
        with open(log, 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **PROCESSOR[kernels], **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(log).read()[-400:]))
        os.rename(log, log + '.done')

    def library(name, source, *options):
        d = os.environ.get('RECORD_LIB')
        if d:
            return os.path.join(d, name)
        p, cc = os.path.join(work, name), os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
        if cc and subprocess.run([cc, '-O3', '-march=x86-64-v3', *options, '-fPIC', '-shared', '-o', p, os.path.join(HERE, source), '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
            return p

    try:
        for word, lib in (('EXACT_CHECKS', library('exact_checks.so', 'exact_checks.c')), ('LINEAR', library('lib_linear.so', 'linear.c', '-ffp-contract=off')),
                          ('LD_PRELOAD', library('lib_same_digits.so', 'same_digits.c', '-ffp-contract=off'))):      # the last: numpy asks the C library for lengths and roots of complex numbers, and C libraries differ there
            if lib:
                env[word] = lib
        place = lambda name: '%s/%s/%s' % (label, base, 'XL1' if name == 'XL' and tests.endswith('k') else name)
        asked, equations, specs = {place(name) for name in ('BU',) + BAND + tuple(KIND[i] for i in kinds)}, {}, []
        with lzma.open(os.path.join(DATA, 'equations.tsv.xz'), 'rt') as f:      # one line a kind; all of them at once would be 200 MB
            for line in f:
                name, _, e = line.partition('\t')
                if name in asked:
                    equations[name] = e

        def spec(name, family, number):
            """the equations of one kind as the certificate step wants them"""
            q = os.path.join(work, 'kind%s.json' % number)
            if place(name) not in equations:
                sys.exit('no equations for ' + place(name))
            with open(q, 'w') as g:
                g.write(equations[place(name)])
            return q

        for i, f in enumerate(BAND):
            specs.append('%s:%s:%s' % (f, f, spec(f, f, i)))
        for i in kinds:
            f = KIND[i]
            specs.append('%s:%s:%s' % (f, f[:4] if f.startswith('XLVT') else f, spec(f, f, i)))
        plain = [KIND[i][:4] if KIND[i].startswith('XLVT') else KIND[i] for i in kinds]
        if base == 'T':
            centre = box[:3]
        elif label == 'PM':
            mu, theta, w = (Fraction(x) for x in box[:3])
            centre = [repr(float(x)) for x in (mu, theta, w * mu ** 6)]
        else:
            centre = start.split(' ')
        now = os.path.join(work, 'start0.json')
        run('seeds_lab_v1.py', *centre, now)
        window = base == 'T' and 13 in kinds
        steps = [('xeb_seeds_lab_v2.py', [x for x in plain if x in ('XEL', 'XEC', 'XBL', 'XBC')]), ('xseeds_lab_v3.py', [x for x in plain if x in ('XLVT', 'XCT', 'XLV', 'XL', 'XC')])]
        where = base if base == 'T' or label == 'PM' else 'MAP:' + base
        for n, (prog, families) in enumerate(steps):
            if families:
                further = os.path.join(work, 'start%d.json' % (n + 1))
                drop = dict(DROP=','.join('2:%d' % c for c in list(range(60, 66)) + list(range(84, 90)))) if window and prog.startswith('xs') and 11 not in kinds and len(processor) == 1 else {}
                run(prog, now, further, ','.join(families), XBASE=where, TBASE=where, PINC=','.join(box[:3]), **drop)
                now = further
        index = ','.join('%s:%d' % (KIND[i], i) for i in KIND)
        made = os.path.join(work, 'record.json')
        certify = lambda out, some, **e: run('mm_band_gen_s3.py', spec('BU', 'BU', 'u'), now, '3', *box, '8', '4', '12', processes, out, *some, KINDIDX=index, KILLMENU=LISTS[tests.rstrip('k')], **e)
        if len(processor) == 1:
            certify(made, specs)
        else:
            one, two = os.path.join(work, 'band.json'), os.path.join(work, 'further.json')
            certify(one, specs[:5])
            certify(two, specs[5:], kernels=processor[1])
            run('mm_band_merge_v4.py', made, one, two, DROPCLS='2:BBm:60-65,2:BC:84-89' if window and 11 not in kinds else '')
        t = text(module, record, root, made, writer, u)
        target = os.path.join(out, *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target, 'w', encoding='utf-8') as f:
            f.write(t)
    finally:
        shutil.rmtree(work)


main()
