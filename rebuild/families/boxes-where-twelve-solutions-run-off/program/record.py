"""record.py MODULE OUT: the Lean text of MODULE (package SPSSL), and of the whole box it belongs to, written below OUT, made again from the box.
data/records.tsv has one line a box: name, kind, digits, half widths, centre, way.
  L, B: six solutions beside the curve s = 0 of the base (tau, sg, s). The centre field has the points at which the solutions are looked for, one after the other, from data/six_?_first_solutions.json on; the last one is the centre
        of the box (a box that did not pass was halved and its halves started from it). One module a box.
  E:    the twelve solutions that run off when the third parameter tends to zero, in a chart of their own, base (tau, m2, square root of t). One module a box.
  P:    96 (skip) or 108 (auto) solutions near the root, base (tau, m2, t); the way names the switch, the table of solutions to start from and the two lists of six solutions that are left to L and B.
        Its files ..RecV1, ..Ch0V1 to ..Ch3V1, ..Sep0V1, ..KbV1 and ..V1 are written together.
  digits: a = small linear systems are solved with the digits of a processor with AVX-512, d = with those of one without; linear.c gives both on every processor.
The three C parts are compiled at every call; RECORD_LIB may name a folder with exact_checks.so, lib_linear.so and lib_same_digits.so instead. PROCESSES: how many processes (default 4). DIGITS: another letter than the table has."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
MEMORY = dict(MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456')
TABLE = {'L': ('SPSP2.D3PTML.D3PTMTabPMSsLV4', 'SPSP2.D3PTMTabPMSsLV4', '5'), 'B': ('SPSP2.D3PTML.D3PTMTabPMSsBV1', 'SPSP2.D3PTMTabPMSsBV1', '5'), 'E': ('SPSNH1.D3PTML.D3PTMTabE2xPMV1', 'SPSNH1.D3PTMTabE2xPMV1', '4')}
LAY = ('PTMCore1.LAY_n3d8s184', 'PTMCore1.LayV1')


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
    m = re.fullmatch(r'SPSSL\.([LB]\d+[a-z]?|E\d+[A-Za-z]|P\d+[A-Za-z])((?:Rec|Ch\d+|Sep\d+|Kb)?V1)', module) or sys.exit('not a module of this folder: ' + module)
    name, kind, proc, half, centre, way = row(m[1])
    proc = os.environ.get('DIGITS') or proc
    half, points = half.split(), [x.split(',') for x in centre.split()]
    box = points[-1] + half
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', D2='1', D3='-1', ROOTS='2', SKY='1' if proc == 'a' else '0', **MEMORY)
    procs = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()
    parts = os.path.join(work, 'SPSSL')
    os.makedirs(parts)

    def run(prog, *args, **e):
        log = os.path.join(work, prog + '.txt')
        with open(log, 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(log).read()[-400:]))
        return open(log).read()

    def data(x):
        return os.path.join(DATA, x)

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
        made = os.path.join(work, 'rec.json')
        sizes = ['8', '4', '12', procs, made]
        if kind in 'LB':
            start = data('six_%s_first_solutions.json' % kind)
            for i, p in enumerate(points):
                run('start_slab.py', kind, start, *p, os.path.join(work, 'start%d.json' % i))
                start = os.path.join(work, 'start%d.json' % i)
            kinds = ['LR%d:LR%d:%s' % (i, i, data('six_L_%d.json' % i)) for i in range(10)] if kind == 'L' else ['VDB:VDB:' + data('six_B.json')]
            menu = 'KillK2,S,S_im,T2sq_im,T2sq_reS,T3sq_im,T3sq_reS,T3ab' if kind == 'L' else 'T2sq_im,T2sq_reS,T3sq_im,T3sq_reS,S,T3ab,KillK2'
            run('lp1_gen_box_v12.py', data('six_%s_root.json' % kind), start, '3', *box, *sizes, *kinds, KILLMENU=menu, UBITS='42')
        elif kind == 'E':
            start = os.path.join(work, 'start.json')
            run('lp1_e2lowseeds_lab_v2.py', *box[:3], '2', start, LABEL='PM', T1MIN='0.4', CORRTOL='1e-10')
            run('lp1_gen_box_v12.py', data('twelve_root.json'), start, '3', *box, *sizes, 'NAs:NAs:' + data('twelve_NAs.json'), 'NBs:NBs:' + data('twelve_NBs.json'), KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', UBITS='46', YBLOCK='1')
        else:
            switch, solutions, left_b, left_l = way.split()
            follow = dict(E2MODE='auto', E2SKIP_THI='0') if switch == 'auto' else dict(E2MODE='skip')
            run('lp1_seedcont_pmv_v1.py', 'track', data(solutions), *box[:3], os.path.join(work, 'followed.json'), box[5], SEEDROOTS='2', SEEDRES='1e-2', VCROSS='skip', VROOT='N2', VXB=left_b, VXL=left_l, **follow)
            run('lp1_seeds2gen_v2.py', os.path.join(work, 'followed.json'), os.path.join(work, 'start.json'))
            run('lp1_gen_box_v12.py', data('all_root.json'), os.path.join(work, 'start.json'), '3', *box, *sizes, 'L:L:' + data('all_L.json'), 'X:X:' + data('all_X.json'), 'B:B:' + data('all_B.json'), KILLMENU='T3re,T2,S,T3ab,KillK,KillK2,T3ab2')
            if json.load(open(made))['roots']['2'].get('killfail'):
                run('second_test.py', made, os.path.join(work, 'rec2.json'), 'X:' + data('all_X_second.json'), KILLMENU='Opp1,Opp2')
                made = os.path.join(work, 'rec.json')
                os.replace(os.path.join(work, 'rec2.json'), made)
        texts = dict(EMIT_PFX='SPSSL', EMIT_BASE=parts + '/')
        target = os.path.join(out, 'SPSSL')
        os.makedirs(target, exist_ok=True)
        if kind == 'P':
            tab = 'SPSP2.D3PTMNPT.tabsuPMXs'
            run('emit_tab_leaf_v15.py', made, '2', name, 'angsu', tab, 'SPSP2.D3PTMNPTXV1', 'SPSP2.D3PTML.D3PTMTabPMK7XV1.KT', *LAY, '30', '1', '-', DEC4='1', SEP1='1', SEPC='1', SEPG='1150', **texts)
            run('emit_kb_v3.py', made, '2', 'SPSSL', name, tab, 'SPSP2.D3PTMNPTXV1', LAY[0], 'P', parts)
            for f in os.listdir(parts):
                place(os.path.join(parts, f), os.path.join(target, f))
        else:
            tab, lib, columns = TABLE[kind]
            run('emit_tab_leaf_ns_v5.py', made, '2', name, 'e2g', tab + '.tab_n3d8', lib, tab + '.KT', *LAY, '1', '1', '-', **texts)
            run('emit_kb_v3.py', made, '2', 'SPSSL', name, tab, lib, LAY[0], columns, parts)
            run('merge_v1.py', parts, name, os.path.join(work, 'merged.lean'))
            place(os.path.join(work, 'merged.lean'), os.path.join(target, name + 'V1.lean'))
    finally:
        shutil.rmtree(work)
    if not os.path.exists(os.path.join(out, module.replace('.', '/') + '.lean')):
        sys.exit('the box has no file ' + module)


main()
