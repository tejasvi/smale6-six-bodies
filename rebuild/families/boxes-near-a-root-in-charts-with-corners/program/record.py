"""record.py MODULE OUT: the Lean text of MODULE (packages TSW1L and TSH1L), and of all files of the same box, written below OUT, made again from the box.
data/records.tsv has one line a box: name, chart, centre, half widths, table of start values, name of the record in the heads, digits.
  chart: the folder data/<chart> has the equations, tests and keys of every kind of solutions in it
  start values: data/start/<table> has all 120 solutions at one point of the chart, they are followed to the centre of the box; for Q8In and Q8Out they come out of data/chain.tsv by way of the equations in data/S
  digits: a = small linear systems are solved with the digits of a processor with AVX-512; linear.c gives them on every processor.
The three C parts are compiled at every call; RECORD_LIB may name a folder with exact_checks.so, lib_linear.so and lib_same_digits.so instead. PROCESSES: how many processes (default 4)."""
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


def row(name):
    with open(os.path.join(DATA, 'records.tsv')) as f:
        for line in f:
            if line.startswith(name + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such box in data/records.tsv: ' + name)


def tables(chart):
    """names of the Lean tables of a chart"""
    if chart[:4] == 'Q11B':
        return 'TSH1', 'Q11BPM' + chart[-1], 'Q11B' + chart[-1]
    if chart[:2] == 'QW':
        return 'TSW1', 'Q11W' + chart + 'PM', 'Q11W' + chart
    return 'TSW1', chart + 'PM', chart


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    m = re.fullmatch(r'((TSW1L|TSH1L)\.\w+?)(?:Rec|Ch\d+|Sep\d+)?V1', module) or sys.exit('not a module of this folder: ' + module)
    name, chart, centre, half, start, record, digits = row(m[1])
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', SKY='1' if (os.environ.get('DIGITS') or digits) == 'a' else '0', **MEMORY)
    procs = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()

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
        made, texts = os.path.join(work, record), os.path.join(work, 'texts')
        os.makedirs(texts)
        q8 = chart[:2] == 'Q8'
        run('gen_chart_q8.py' if q8 else 'gen_chart.py', chart, *centre.split(), *half.split(), '8', '4', '12', procs, made, *([] if q8 else [os.path.join(DATA, 'start', start)]))
        lib, tab, core = tables(chart)
        glue, version = {'Q8In': (['N'], 'emit_tab_leaf_rf_v3.py'), 'Q8Out': ([], 'emit_tab_leaf_rf_v2.py')}.get(chart, (['N2'], 'emit_tab_leaf_rf_v4.py'))
        package, stem = name.split('.')
        run('emit_tab_leaf_rf_v4.py', made, stem, '%s.NPG.Tab%s.tab_n3d8' % (lib, tab), '%s.NPG.Tab%s.KT' % (lib, tab), '%s.KTCore%sV1.KT' % (lib, core), '%s.KTCore%sV1' % (lib, core), '%s.KTCore%sEqV1' % (lib, core),
            'LAY_n3d8s184', 'PTMCore1.LayV1', '10', texts, '1800', *glue, EMIT_PFX=package, EMIT_VERSION=version)
        target = os.path.join(out, package)
        os.makedirs(target, exist_ok=True)
        for f in os.listdir(texts):
            place(os.path.join(texts, f), os.path.join(target, f))
    finally:
        shutil.rmtree(work)
    if not os.path.exists(os.path.join(out, module.replace('.', '/') + '.lean')):
        sys.exit('the box has no file ' + module)


main()
