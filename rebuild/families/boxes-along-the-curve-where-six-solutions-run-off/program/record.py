"""record.py MODULE OUT: the Lean text of MODULE (package NPBS3X), made again from the box and written below OUT. For a number file ..RecV1 all 54 files of the box are written (some 20 minutes);
for any other file the 53 files without numbers (a second): they are the same for every box but for the names.
data/records.tsv has one line a box: name, chart, centre, half widths, digits.
  chart PW: mu = p q^2, theta = p^4 q^4; chart QW: mu = p q^2, theta = q^4; the third parameter is w = t / mu^6 in both
  digits: a = small linear systems are solved with the digits of a processor with AVX-512, d = without; linear.c gives both on every processor.
data/equations.json.xz has the equations, tests and keys of every kind of solutions in the two charts.
The three C parts are compiled at every call; RECORD_LIB may name a folder with exact_checks.so, lib_linear.so and lib_same_digits.so instead. PROCESSES: how many processes (default 4)."""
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
MEMORY = dict(MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456')
KINDS = dict(BA=0, BBp=1, BBm=2, BC=3, BX=4, XEL=11, XEC=12, XLW6PM=16, XC=14)      # the number of every kind in the kernel's table, in the order of the record
ORDER = ((0, 36), (1, 12), (2, 12), (3, 24), (4, 12), (11, 6), (12, 6), (16, 6), (14, 6))      # kinds of the 120 tubes in the order of every record, and how many of each
TESTS = 'T2v,Kgt,Kgt2,T3re,T2a,T2ac,T2,S,T3ab,kHd,T2c,T2cc,Kgt1,SVim,SVimc,SVre,KillK2,T3ab2,KillK7'      # the first of these tests that a tube passes is written into the record


def place(source, target):
    """copies a finished file to its place in one step, so that a call beside this one never reads half a file"""
    part = os.path.join(os.path.dirname(target), '.%s.part%d' % (os.path.basename(target), os.getpid()))
    shutil.copyfile(source, part)
    os.replace(part, target)


def row(name):
    with open(os.path.join(DATA, 'records.tsv')) as f:
        for line in f:
            if line.startswith(name + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such box in data/records.tsv: ' + name)


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    m = re.fullmatch(r'NPBS3X\.czPE_(\w+?)_R2(?:Rec|Ch\d+|Sep\d+)?V1', module) or sys.exit('not a module of this folder: ' + module)
    name, chart, centre, half, digits = row(m[1])
    centre, half = centre.split(), half.split()
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', SKY='1' if (os.environ.get('DIGITS') or digits) == 'a' else '0', **MEMORY)
    procs = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()
    data = lambda x: os.path.join(work, x + '.json')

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

    def numbers(made):
        env['EXACT_CHECKS'] = library('exact_checks')
        env['LINEAR'] = library('lib_linear')
        env['LD_PRELOAD'] = library('lib_same_digits')   # numpy asks the C library for lengths and roots of complex numbers, and C libraries differ in the last digit
        with lzma.open(os.path.join(DATA, 'equations.json.xz'), 'rt') as f:
            equations = json.load(f)
        for k in list(KINDS) + ['BU', 'XLW6PM/formulas']:
            with open(data(k.replace('/', '_')), 'w') as f:
                json.dump(equations[chart + '/' + k], f)
        p, q, w = (Fraction(x) for x in centre)
        mu, theta = p * q ** 2, p ** 4 * q ** 4 if chart == 'PW' else q ** 4
        at = dict(LAB='PM', ROOTS='2', PINC=','.join(centre), XBASE='MAP:' + chart, TBASE='MAP:' + chart)
        run('seeds_lab_v1.py', repr(float(mu)), repr(float(theta)), repr(float(w * mu ** 6)), data('start0'), LAB='PM', SEEDDROP='1')
        run('xeb_seeds_lab_v2.py', data('start0'), data('start1'), 'XEL,XEC', **at)
        run('xseeds_lab_v3.py', data('start1'), data('start2'), 'XL,XC', **at)
        run('seeds_with_sixteen_unknowns.py', data('start2'), data('XLW6PM_formulas'), *centre, chart, data('start3'))
        run('mm_band_gen_s3.py', data('BU'), data('start3'), '3', *centre, *half, '8', '4', '12', procs, made, *('%s:%s:%s' % (k, k, data(k)) for k in KINDS),
            ROOTS='2', KINDIDX=','.join('%s:%d' % (k, i) for k, i in KINDS.items() if i > 4), KILLMENU=TESTS)

    try:
        made, texts = data('rec_' + name), os.path.join(work, 'texts') + '/'
        os.makedirs(texts)
        if module.endswith('RecV1'):
            numbers(made)
        else:
            with open(made, 'w') as f:
                json.dump(dict(layout='LAY_n3d8s184', roots={'2': dict(tubes=[dict(rec=dict(kind=k)) for k, n in ORDER for _ in range(n)], pairs=[(i, j, 0) for i in range(120) for j in range(i + 1, 120)])}), f)
        table = 'NPBS3P.%sTabCornX16' + chart + 'V1'
        run('write_texts.py', made, '2', 'czPE_%s_R2' % name, table % 'CT.' + '.tab_n3d8', table % '', 'NPBS3P.KSX16%s.KT_%s' % (chart, chart), 'LAY_n3d8s184', 'PTMCore1.LayV1', '6', '0', '600',
            EMIT_PFX='NPBS3X', EMIT_BASE=texts, EMIT_UIX='19', EMIT_CHART=chart, EMIT_CHH='1', EMIT_KTMOD='NPBS3P.KTCornX16%sV1' % chart)
        target = os.path.join(out, 'NPBS3X')
        os.makedirs(target, exist_ok=True)
        for f in os.listdir(texts):
            place(os.path.join(texts, f), os.path.join(target, f))
    finally:
        shutil.rmtree(work)
    if not os.path.exists(os.path.join(out, module.replace('.', '/') + '.lean')):
        sys.exit('the box has no file ' + module)


main()
