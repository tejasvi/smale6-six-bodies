"""record.py MODULE OUT: the certificates of one box near one root, made from the name of the module and one line of data/records.tsv, written as Lean texts"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
MENU = 'T3re,T2,S,T3ab,KillK,KillK2,T3ab2'
KINDS = {   # the equations of the classes L and X, and the order of the tests that keep a tube away from the walls
    '1': ('kind_L_first.json', 'kind_X_first.json', MENU),
    '2': ('kind_L_second.json', 'kind_X_second.json', MENU + ',Klt,Klt2,Ss,E1,E2'),
    '3': ('kind_L_first.json', 'kind_X_third.json', 'T3re,T2,S,Ss,T3ab,KillK,KillK2,T3ab2'),
}
NV5 = ('SPSP1.D3PTML.D3PTMTabNV5.tab_n3d8', 'SPSP1.D3PTMTabNV5', 'SPSP1.D3PTML.D3PTMTabNV5.KT', 'SPSP4.PTKN5TabCoreV1', 'SPSP4.PTKN5.KTc', 'SPSP4.PTKN5TabEqV1', 'SPSP4.PTKN5.chunkBC_KT')
TABLE = {   # names of the Lean tables of the equations
    'NF2M': tuple('NFOLD2.TabSM' + x for x in ('.tab_n3d8', 'V1', '.KT', 'CoreV1', '.KTc', 'EqV1', '.chunkBC_KT')),
    'NF2S': tuple('NFOLD2.TabXS' + x for x in ('.tab_n3d8', 'V1', '.KT', 'CoreV1', '.KTc', 'EqV1', '.chunkBC_KT')),
}
TABLE['NF2T'] = TABLE['NF2S']
STRIP = {   # the charts of the twelve solutions in a strip beside a face: equations, Lean table, and the point (tau, m2, sig) that belongs to a point of the chart
    'TkW': ('_TE', 'SPSP1.D3PTML.D3PTMTabE2TV1', 'SPSP1.D3PTMTabE2TV1', 'cTEu46', lambda t, a, b: ((1 - t ** 3) / 2 + b ** 6 * a, b)),
    'VpW': ('_VpEp', 'SPSP1.D3PTML.D3PTMTabE2VppV2', 'SPSP1.D3PTMTabE2VppV2', 'cVpEpk78u46', lambda t, a, b: ((1 - t ** 3) / 2 + a ** 6, a * b)),
    'VmW': ('_VpEm', 'SPSP1.D3PTML.D3PTMTabE2VpmV2', 'SPSP1.D3PTMTabE2VpmV2', 'cVpEmk78u46', lambda t, a, b: ((1 - t ** 3) / 2 - a ** 6, a * b)),
    'NfE': ('', 'SPSNH1.D3PTML.D3PTMTabE2xPMV1', 'SPSNH1.D3PTMTabE2xPMV1', 'px6u46', lambda t, a, b: (a, b)),
}
TWELVE = ('SPSNH1.D3PTML.D3PTMTabE2xV1.tabIn_n3d8', 'SPSNH1.D3PTMTabE2xV1', 'SPSNH1.D3PTML.D3PTMTabE2xV1.KT')
NAME = {   # the name of the record as it stands in the head of the text, where the table has none
    'NF2M': 'rec_an_b_{box}_r{root}.json',
    'NF2N': 'rec_e_{box}_f{floor}{r1}.json',
}
TWIN = {'K00': 'K01', 'K02': 'K03', 'K04': 'K05', 'K06': 'K08', 'K07': 'K09', 'K10': 'K11', 'K12': 'K13', 'K14': 'K15', 'K16': 'K18', 'K17': 'K19'}   # curves on which two solutions meet go in twos
# The last digits of small linear systems depend on the processor on which a file was made: a = with AVX-512, c = without it. linear.c works both out on every processor;
# where it cannot be compiled, these settings make numpy do it (then a needs a processor with AVX-512). A capital letter: the solutions are followed by the small C library tracker.c.
FORM = {'a': dict(OPENBLAS_CORETYPE='SkylakeX'), 'c': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512')}
SIZES = ('8', '4', '12')


def table(name):
    with open(os.path.join(DATA, 'records.tsv')) as f:
        for line in f:
            if line.startswith(name + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('no such record: ' + name)


def data(x):
    return os.path.join(DATA, x)


def edit(path, change):
    with open(path) as f:
        d = json.load(f)
    change(d)
    with open(path, 'w') as f:
        json.dump(d, f)


def choose(names, root):
    """only these classes, in this order"""
    def change(d):
        by = {s['fam'] + str(s['cls']): s for s in d['seeds'] if str(s['root']) == root}
        d['seeds'] = [by[x] for x in names]
        d['roots'] = {root: d['roots'][root]}
    return change


def leave_out(names, root):
    """the record without these classes, the pairs of tubes numbered anew"""
    def change(d):
        q = d['roots'][root]
        keep = [i for i, t in enumerate(q['tubes']) if t['kind'] + str(t['cls']) not in names]
        new = {i: k for k, i in enumerate(keep)}
        q['tubes'] = [q['tubes'][i] for i in keep]
        for k in ('pairs', 'quads'):
            q[k] = [[new[p[0]], new[p[1]]] + list(p[2:]) for p in (q.get(k) or []) if p[0] in new and p[1] in new]
        for k in ('pairs_all', 'quads_all', 'nosep', 'nosep_all'):
            if k in q:
                q[k] = []
        d['roots'] = {root: q}
    return change


def begin(out, form):
    """the work folder, the number of processes, and a function that runs one step under the setting of this file"""
    env = {k: v for k, v in os.environ.items() if not k.startswith(('OPENBLAS_', 'NPY_', 'OMP_', 'MKL_')) and k not in ('EXACT_CHECKS', 'TRACKER', 'SAME_DIGITS', 'LINEAR')}
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MALLOC_MMAP_THRESHOLD_='33554432', MALLOC_TRIM_THRESHOLD_='4294967296', MALLOC_TOP_PAD_='268435456', **FORM[form.lower()])
    procs = os.environ.get('PROCESSES') or str(min(8, os.cpu_count() or 1))
    os.makedirs(out, exist_ok=True)
    work = tempfile.mkdtemp(prefix='.work_', dir=out)
    os.mkdir(os.path.join(work, 'lean'))   # the texts are written here first

    def step(prog, *args, **e):
        with open(os.path.join(work, prog + '.txt'), 'w') as f:
            r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, prog)] + list(args), cwd=work, env=dict(env, **e), stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if r.returncode:
            sys.exit('%s ended with %d: %s' % (prog, r.returncode, open(os.path.join(work, prog + '.txt')).read()[-300:]))

    def library(var, src, *flags):
        """a library that is there already (its path in the environment), or one made now"""
        lib = os.environ.get(var) or os.path.join(work, src + '.so')
        cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
        if not os.environ.get(var) and cc:
            subprocess.run([cc, *flags, '-fPIC', '-shared', '-o', lib, os.path.join(HERE, src), '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if os.path.exists(lib):
            env[var] = lib
        return os.path.exists(lib)

    library('EXACT_CHECKS', 'exact_checks.c', '-O3', '-march=x86-64-v3')
    library('LINEAR', 'linear.c', '-O3', '-march=x86-64-v3', '-ffp-contract=off')
    env['SKY'] = '0' if form.lower() == 'c' else '1'
    if library('SAME_DIGITS', 'same_digits.c', '-O2', '-ffp-contract=off', '-mfma'):   # hypot and the square root of a complex number as in a new C library
        env['LD_PRELOAD'] = env['SAME_DIGITS']
    if form.isupper() and not library('TRACKER', 'tracker.c', '-O2', '-ffp-contract=off', '-mfma'):
        sys.exit('this record needs a C compiler')
    return work, procs, step


def main():
    name, out = sys.argv[1], os.path.abspath(sys.argv[2])
    m = re.fullmatch(r'(N3BH1\.(?:E2|PE))\.((TkW|VpW|VmW|NfE)([0-9omx]+)r([12]))(\w*V1)', name)
    if m:
        return strip(name, out, *m.groups())
    m = re.fullmatch(r'(NF2[ADEGHMNSTX]|NFV)\.([BSG])([24]x)?([0-9omx]+?)(?:q[0-9a-f]{6})?(?:xf(\d+))?(\.?R)([12])(\w*V1)', name)
    if not m:
        sys.exit('not a module of this folder: ' + name)
    pack, _, ring, box, floor, _, root, _ = m.groups()
    prefix = name[:m.start(6)]
    _, form, head, kinds, classes, disc, total = table(name[:m.end(7)])
    form = os.environ.get('FORM', form)
    c = [x.replace('o', '/').replace('m', '-') for x in box.split('x')]
    record = (head or NAME.get(pack, 'record.json')).format(box=box.replace('x', '_'), root=root, floor=floor, r1='_r1' if root == '1' else '')
    work, procs, step = begin(out, form)
    try:
        if pack == 'NFV':
            pair(prefix + 'R' + root, os.path.join(work, 'lean'), c, root, ring[0], classes, disc, step)
            lay(name, name[:m.end(7)] + 'RecV1', work, out, total)
            return
        base = os.path.join(work, 'lean', *prefix.split('.')) + '/'
        os.makedirs(base, exist_ok=True)
        texts = ('LAY_n3d8s184', 'PTMCore1.LayV1', '10', '0' if pack == 'NF2T' else '1', '-', '600')   # 0: this one box holds all 120 classes, its last file is a whole piece
        where = dict(EMIT_PFX=prefix, EMIT_BASE=base)
        if pack == 'NF2N':
            step('lp1_e2lowseeds_v1.py', *c[:3], root, 'seeds.json')
            step('lp1_gen_box_v13.py', data('kind_U_twelve.json'), 'seeds.json', '3', *c, *SIZES, procs, record,
                 'NAs:NAs:' + data('kind_NAs.json'), 'NBs:NBs:' + data('kind_NBs.json'), UTUBE_EXP='40', YBLOCK='1',
                 KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', UFLOOR='1/%d' % 2 ** int(floor), ROOTS=root)
            step('emit_tab_leaf_ns_v3.py', record, root, 'R' + root, 'e2sc', *TWELVE, *texts, **where)
        else:
            if classes.startswith('K'):
                step('nf_seedpair_v2.py', 'start.json', classes + ',' + TWIN[classes], *c[:3])
            else:
                follow = dict(VCROSS='off', SEEDROOTS=root, SEEDRES='1e-7', E2MODE='skip' if pack == 'NF2M' else 'auto')
                some = classes and not classes.startswith('-')
                if some:
                    follow['E2SKIP_THI'] = '0'
                first = data('solutions_at_the_reference_point.json')
                if '|' in classes:   # these were followed to the centre of a larger box first (c: in front of it = on a processor without AVX-512)
                    larger, classes = classes.split('|')
                    p = [x.replace('o', '/') for x in larger.removeprefix('c:').split('x')]
                    step('lp1_seedcont_v6.py', 'track', first, *p[:3], 'larger.json', p[3], **dict(follow, E2SKIP_THI='0', **(dict(FORM['c'], SKY='0') if larger.startswith('c:') else {})))
                    first = 'larger.json'
                step('lp1_seedcont_v6.py', 'track', first, *c[:3], 'seeds.json', c[5], **follow)
                step('lp1_seeds2gen_v2.py', 'seeds.json', 'start.json')
                if some:
                    edit(os.path.join(work, 'start.json'), choose(classes.split(','), root))
            left, cross, menu = KINDS[kinds or ('2' if pack == 'NF2M' else '1')]
            step('lp1_gen_box_v8.py', data('kind_U.json'), 'start.json', '3', *c, *SIZES, procs, record,
                 'L:L:' + data(left), 'X:X:' + data(cross), 'B:B:' + data('kind_B.json'), KILLMENU=menu, UDISC='%s:%s' % (root, '%s/%d' % (disc[1:], 2 ** 60) if disc[0] == 'r' else '1/%d' % 2 ** int(disc)) if disc else '', ROOTS=root)
            if classes.startswith('-'):
                edit(os.path.join(work, record), leave_out(classes[1:].split(','), root))
            t = TABLE.get(pack, NV5)
            step('emit_tab_leaf_v16g.py', record, root, 'R' + root, 'nearx', *t[:3], *texts, SEPC='1', SEPG='600', DEC4='1', KTC_CORE=t[3], KTC_CONST=t[4], KTC_EQ=t[5], KTC_TRANS=t[6], **where)
        lay(name, name[:m.end(7)] + 'RecV1', work, out, total)
    finally:
        shutil.rmtree(work)


def lay(name, numbers, work, out, total):
    """the text asked for goes to its place in one step (ALL=1 in the environment: every text of the box); the sum of the number file is held against the first 16 digits of ours"""
    lean = os.path.join(work, 'lean')
    asked = os.path.join(lean, *name.split('.')) + '.lean'
    if not os.path.exists(asked):
        sys.exit('no text for ' + name)
    with open(os.path.join(lean, *numbers.split('.')) + '.lean', 'rb') as f:
        same = hashlib.sha256(f.read()).hexdigest()[:16] == total
    for top, _, files in os.walk(lean):
        for x in files:
            if os.environ.get('ALL') == '1' or os.path.join(top, x) == asked:
                to = os.path.join(out, os.path.relpath(top, lean))
                os.makedirs(to, exist_ok=True)
                os.replace(os.path.join(top, x), os.path.join(to, x))
    if not same:
        print(numbers + ': written, but with other last digits than the published file. The processor, the C library or the compiler is another one: see README.md', file=sys.stderr)
        sys.exit(3)


def strip(name, out, pack, stem, chart, box, root, _):
    """a box of one chart of the strip"""
    form, last, total = [table('%s.%s' % (pack, stem))[i] for i in (1, 2, 6)]
    side, lean, module, tag, point = STRIP[chart]
    c = [x.replace('o', '/').replace('m', '-') for x in box.split('x')]
    t = Fraction(c[0])
    m2, sig = point(t, Fraction(c[1]), Fraction(c[2]))
    record = 'rec_e_%s_%s%s.json' % (box.replace('x', '_'), tag, last)
    work, procs, step = begin(out, os.environ.get('FORM', form))
    try:
        base = os.path.join(work, 'lean', *pack.split('.')) + '/'
        os.makedirs(base, exist_ok=True)
        step('lp1_e2lowseeds_lab_v1.py', str(t), str(m2), str(sig), root, 'seeds.json', LABEL='PM', T1MIN='0.12')
        step('lp1_gen_box_v13.py', data('kind_U_PM%s.json' % side), 'seeds.json', '3', *c, *SIZES, procs, record, 'NAs:NAs:' + data('kind_NAs_PM%s.json' % side), 'NBs:NBs:' + data('kind_NBs_PM%s.json' % side),
             UTUBE_EXP='46', YBLOCK='1', KILLMENU='t3,t1a,t1b,Sa,Sb,t4,KillK', ROOTS=root)
        step('emit_tab_leaf_ns_v5.py', record, root, stem, 'e2g', lean + '.tab_n3d8', module, lean + '.KT', 'LAY_n3d8s184', 'PTMCore1.LayV1', '10', '1', '-', '600', EMIT_PFX=pack, EMIT_BASE=base)
        lay(name, '%s.%sRecV1' % (pack, stem), work, out, total)
    finally:
        shutil.rmtree(work)


def pair(stem, out, c, root, ring, curve, total, step):
    """two larger tubes, each around two solutions that come close to each other"""
    step('nf_seedpair_v2.py', 'start.json', curve + ',' + TWIN[curve], *c[:3])
    step('nf2_genpair_mk_v3.py', data('kind_U.json'), 'start.json', '3', *c, *SIZES, '1', 'record.json', 'L:L:' + data('kind_L_first.json'),
         KILLMENU='KillK,T3re,T2,S,T3ab,KillK2,T3ab2', PAIRVAR=ring, PAIRKPL=data('members_%s.json' % ring), PAIRKIND=data('kind_pair.json' if ring == '2' else 'kind_pair_4.json'), PAIRS='L0-L1,L2-L3', PAIRROOT=root, PAIRKIDX='11')
    step('nf2_emit_pairrec_mk_v3.py', stem.split('.')[1], 'record.json', out, 'D', RECORD_SUM=total)


main()
