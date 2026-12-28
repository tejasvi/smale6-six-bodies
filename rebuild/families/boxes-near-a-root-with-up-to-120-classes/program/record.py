"""record.py MODULE OUT: the numbers of one box near one root (a file ..RecV1), made again from box and root.
data/records.tsv.xz has one line a file: module, name of the record (kind, centre and half widths of the box as fractions with o for /), root, form, classes.
  kind b: the 96 to 120 classes of solutions near the root; g: the twelve classes that run off when the third parameter tends to zero, in the same chart; e: the same twelve in a chart of their own;
  fam.. (and b.._u40): only the classes named in the last field, on a smaller box. The last field may go on with
    from=C0,C1,C2,H   the start values were followed from the reference point to the centre of the larger box C0, C1, C2 first, from there to this box
    disc=N            the disc of the root has the radius 2^-N (35 where nothing is said); disc=N,M: tested with 2^-N, then written with 2^-M
  and in place of classes the name of a curve on which two solutions meet stands for the four classes beside this curve and its twin.
  form = STEP/PROCESSOR: how the points are followed (8: numpy; 8c: tracker.c, twelve steps from the centre to the whole box and forty where these do not do; 13: numpy in the chart of the twelve) and how small linear systems are solved (a: with the digits of a processor with AVX-512, d: without; linear.c gives both on every processor).
The four C parts are compiled at every call; RECORD_LIB may name a folder with exact_checks.so, tracker.so, lib_linear.so and lib_same_digits.so instead. PROCESSES: how many processes (default 4). RECORD: a line to be taken in place of the table's."""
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
TABLE = {'nearx': ('SPSP1.D3PTML.D3PTMTabNV5.tab_n3d8', 'SPSP1.D3PTMTabNV5', 'SPSP1.D3PTML.D3PTMTabNV5.KT'),
         'e2sc': ('SPSNH1.D3PTML.D3PTMTabE2xV1.tabIn_n3d8', 'SPSNH1.D3PTMTabE2xV1', 'SPSNH1.D3PTML.D3PTMTabE2xV1.KT')}


TWIN = {'K00': 'K01', 'K02': 'K03', 'K04': 'K05', 'K06': 'K08', 'K07': 'K09', 'K10': 'K11', 'K12': 'K13', 'K14': 'K15', 'K16': 'K18', 'K17': 'K19'}   # curves on which two solutions meet go in twos


def place(source, target):
    """copies a finished file to its place in one step, so that a call beside this one never reads half a file"""
    part = os.path.join(os.path.dirname(target), '.%s.part%d' % (os.path.basename(target), os.getpid()))
    shutil.copyfile(source, part)
    os.replace(part, target)


def row(module):
    if os.environ.get('RECORD', '').startswith(module + '\t'):
        return os.environ['RECORD'].split('\t')
    with lzma.open(os.path.join(DATA, 'records.tsv.xz'), 'rt') as f:
        for line in f:
            if line.startswith(module + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such file in data/records.tsv.xz: ' + module)


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2])
    _, record, root, form, classes = row(module)
    target = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(target), exist_ok=True)
    step, proc = form.split('/')
    m = re.fullmatch(r'rec_([A-Za-z]+)_([0-9om]+)_([0-9om]+)_([0-9om]+)_([0-9om]+)_([0-9om]+)_([0-9om]+)(.*)', record)
    kind, box, rest = m[1], [x.replace('o', '/').replace('m', '-') for x in m.groups()[1:7]], m[8]
    roots = re.search(r'_r(\d)', rest)[1] if re.search(r'_r(\d)', rest) else '1,2'
    env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1', SKY='1' if proc == 'a' else '0', **MEMORY)
    procs = os.environ.get('PROCESSES') or str(min(4, os.cpu_count() or 1))
    work = tempfile.mkdtemp()

    def run(prog, *args, must=True, **e):
        log = os.path.join(work, prog + '.txt')
        with open(log, 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode and must:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(log).read()[-400:]))
        return r.returncode == 0

    def data(x):
        return os.path.join(DATA, x)

    def library(name):
        d = os.environ.get('RECORD_LIB')
        if d:
            return os.path.join(d, name + '.so')
        if not shutil.which(os.environ.get('CC', 'cc')):
            sys.exit('a C compiler is needed (cc, or the one that the variable CC names): nothing was written')
        p = os.path.join(work, name + '.so')
        name = name.replace('lib_', '')
        subprocess.run([os.environ.get('CC', 'cc'), '-O3', '-ffp-contract=off', '-march=x86-64-v3', '-fPIC', '-shared', '-o', p, os.path.join(HERE, name + '.c'), '-lm'], check=True)
        return p

    try:
        env['EXACT_CHECKS'] = library('exact_checks')
        env['LINEAR'] = library('lib_linear')
        env['LD_PRELOAD'] = library('lib_same_digits')   # numpy asks the C library for lengths and roots of complex numbers, and C libraries differ in the last digit
        start, made = os.path.join(work, 'start.json'), os.path.join(work, record + '.json')
        if kind == 'e':
            floor = int(re.search(r'_f(\d+)', rest)[1])
            run('lp1_e2lowseeds_v1.py', *box[:3], roots, start)
            s = json.load(open(start))
            s['seeds'] = [x for x in s['seeds'] if str(x['root']) == root]
            json.dump(s, open(start, 'w'))
            run('lp1_gen_box_v13.py', data('kind_U_twelve.json'), start, '3', *box, '8', '4', '12', procs, made, 'NAs:NAs:' + data('kind_NAs.json'), 'NBs:NBs:' + data('kind_NBs.json'),
                UTUBE_EXP='40', YBLOCK='1', KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', UFLOOR='1/%d' % 2 ** floor, ROOTS=root)
        else:
            names, *more = classes.split() or ['']
            more = dict(x.split('=') for x in more)
            disc = more.get('disc', '35' if names else '').split(',')
            if names in TWIN:
                run('nf_seedpair_v2.py', start, names + ',' + TWIN[names], *box[:3])
            else:
                source, mode = data('solutions_at_the_reference_point.json'), dict(VCROSS='off', SEEDROOTS=roots, SEEDRES='1e-7')
                if 'from' in more:
                    *centre, half = more['from'].split(',')
                    run('lp1_seedcont_v6.py', 'track', source, *centre, os.path.join(work, 'larger.json'), half, **mode)
                    source = os.path.join(work, 'larger.json')
                    modes = [dict(E2MODE='auto')]
                elif names:
                    modes = [dict(E2MODE='auto', E2SKIP_THI='0'), dict(E2MODE='skip')]
                else:
                    modes = [dict(E2MODE='only' if kind == 'g' else 'auto' if rest.endswith('_a') else 'skip')]
                for i, e in enumerate(modes):
                    if run('lp1_seedcont_v6.py', 'track', source, *box[:3], os.path.join(work, 'followed.json'), box[5], must=i + 1 == len(modes), **mode, **e):
                        break
                run('lp1_seeds2gen_v2.py', os.path.join(work, 'followed.json'), start)
                s = json.load(open(start))
                s['seeds'] = [x for x in s['seeds'] if str(x['root']) == root]
                if names:
                    by = {x['fam'] + str(int(x['cls'])): x for x in s['seeds']}
                    s['seeds'] = [by[x] for x in names.split(',')]
                    s['roots'] = {root: s['roots'][root]}
                json.dump(s, open(start, 'w'))
            if step == '8c':
                env['TRACKER'] = library('tracker')
            run('lp1_gen_box_v8.py', data('kind_U.json'), start, '3', *box, '8', '4', '12', procs, made, 'L:L:' + data('kind_L_first.json'), 'X:X:' + data('kind_X_first.json'), 'B:B:' + data('kind_B.json'),
                KILLMENU='T3re,T2,S,T3ab,KillK,KillK2,T3ab2', UDISC='%s:1/%d' % (root, 2 ** int(disc[0])) if names else '', ROOTS=root)
            if len(disc) > 1:
                d = json.load(open(made))
                d['roots'][root]['utube']['rad'] = [str(2 ** (60 - int(disc[1])))]
                json.dump(d, open(made, 'w'))
        prefix, name = module.rsplit('.', 1)
        base = os.path.join(work, 'texts') + '/'
        os.makedirs(base)
        table = 'e2sc' if kind == 'e' else 'nearx'
        run('emit_tab_leaf_ns_v3.py' if kind == 'e' else 'emit_tab_leaf_v16g.py', made, root, name[:-5], table, *TABLE[table], 'LAY_n3d8s184', 'PTMCore1.LayV1', '10', '1', '-', '600', EMIT_PFX=prefix, EMIT_BASE=base)
        place(base + name + '.lean', target)
    finally:
        shutil.rmtree(work)


main()
