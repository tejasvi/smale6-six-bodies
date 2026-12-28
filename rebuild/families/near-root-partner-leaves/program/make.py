"""make.py MODULE OUT: writes the Lean text of one module of the families NPGPME, NPKPME, NPGPMJ, NPKPMJ to OUT/<its path>.lean.

A partner leaf (NPGPME, NPKPME) is five texts: RecV1 holds the numbers (twelve records, a disc for the last unknown), Ch0V1, Ch1V1, Sep0V1 and V1 hold
the tests; the last four contain no digits of the record and are written at once. For RecV1 the record is searched anew out of the box alone:
start_points.py (start points of the twelve classes at the centre of the box, followed from a reference point), make_record.py (the record, tested exactly
with integers), leaf_texts.py (the texts). A join (NPGPMJ, NPKPMJ) is written from names."""
import builtins, hashlib, io, json, os, re, runpy, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import fast_build
# our records were made on two kinds of processors, and the last digits come in two forms: A as with AVX-512, B as with AVX2 only. fixed_order.c and linear.c
# write both forms out, on any processor; where no C compiler is found, the matrix library of numpy is asked for the routine of that name, and A needs AVX-512
SETTING = {'A': dict(FORM='A', OPENBLAS_CORETYPE='SKYLAKEX'), 'B': dict(FORM='B', OPENBLAS_CORETYPE='HASWELL')}
MENU = 't3,t1a,t1b,Sa,Sb,t4,KillK'


def table(name):
    with open(os.path.join(DATA, name)) as f:
        for line in f:
            if not line.startswith('#'):
                yield line.rstrip('\n').split('\t')


def find(name, *key):
    for row in table(name):
        if tuple(row[:len(key)]) == key:
            return row
    return None


def put(out, module, text):
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open('%s.part%d' % (path, os.getpid()), 'w', encoding='utf-8') as f:
        f.write(text)
    os.replace(f.name, path)                        # in one step: nobody sees half a text, also with calls side by side


def text_of(program, args, env):
    """runs a writer of this folder in this process and gives back the one text that it writes"""
    got = []

    class Page(io.StringIO):
        def close(self):
            got.append(self.getvalue())
            super().close()
    real, real_exists, argv, stdout = builtins.open, os.path.exists, sys.argv, sys.stdout
    made = os.makedirs
    for k in ('MODE', 'TEST'):
        os.environ.pop(k, None)
    os.environ.update(env)
    builtins.open = lambda p, m='r', *a, **k: Page() if m in ('x', 'w') else real(p, m, *a, **k)
    os.path.exists = lambda p: False
    os.makedirs = lambda *a, **k: None
    sys.argv, sys.stdout = [program] + args, io.StringIO()
    try:
        runpy.run_path(os.path.join(HERE, program), run_name='__main__')
    finally:
        builtins.open, os.path.exists, sys.argv, sys.stdout, os.makedirs = real, real_exists, argv, stdout, made
    assert len(got) == 1, (program, len(got))
    return got[0]


def join(row):
    pack, name, writer, mode, tab, tab2, lay, k1, k2, base_pack, base, part_pack, part, above, chart = row
    if writer in ('rows', 'whole', 'degrees'):
        return text_of('join_text_%s.py' % writer, [base_pack, base, part_pack, part, pack, name, tab, tab2, lay, 'LAY_n3d8s184', k1, k2, '/out'],
                       {'MODE': mode, 'TEST': '0' if above == '-' else '1'})
    if writer.startswith('chart_'):
        return text_of('chart_piece_%s.py' % writer[6:], ['ii', base_pack, base, part_pack, part, '%s.%s' % (pack, above), '%s.D3PTMJ.%s' % (pack, above),
                       chart + 'V1', chart, 'T_K', tab, tab2, lay, 'LAY_n3d8s184', k1, k2, pack, name, '/out'], {'MODE': mode})
    text = text_of('class_join_text.py', [mode, base, part, name, '/out'] + ([tab] if tab != '-' else []), {})
    return text.replace('mk_gx_inst_v7.py', 'mk_gx_inst_v%s.py' % writer[6:])


def quick(text):
    """the chunk tests in the form with the faster evaluator"""
    pat = re.compile(r'^(theorem t\d+ : chunkBC [^\n]*? = true := )by decide \+kernel$', re.M)
    new, n = pat.subn(r'\1FPTMD.chunkBC_of_V (by decide +kernel)', text)
    assert n and n == text.count('by decide +kernel')
    i = new.index('import ')
    return new[:i] + 'import FPTMD.ChunkSoundV1\n' + new[i:]


def image(chart, a, b, c):
    """the centre of a chart box as (tau, m2, sig), exact fractions"""
    from fractions import Fraction as F
    t, a, b = F(a), F(b), F(c)
    m = (1 - t ** 3) / 2
    return [str(x) for x in (t,) + {'TE': (m + b ** 6 * a, b), 'VpEp': (m + a ** 6, a * b), 'VpEm': (m - a ** 6, a * b),
                                    'VpSp': (m + a ** 6, b), 'VpSm': (m - a ** 6, b)}[chart]]


def fixed_order(work):
    """compiles fixed_order.c; gives back the setting for the programs, empty without a C compiler"""
    path = os.path.join(work, 'fixed_order.so')
    for cc in (os.environ.get('CC'), 'cc', 'gcc', 'clang'):
        for quick in (['-march=native'], []):
            if cc and shutil.which(cc) and not subprocess.run([cc, '-O2', '-ffp-contract=off'] + quick + ['-shared', '-fPIC', '-o', path, os.path.join(
                    HERE, 'fixed_order.c'), '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
                return dict(FIXED_ORDER=path)
    return {}


def record(rec, root, group, kernel, work):
    """the record of one box and one root, searched anew; gives back the path of its file"""
    _, label, chart, tmin, uexp, block, tol = group
    box = [re.match(r'm?\d+(o\d+)?', x).group(0).replace('m', '-').replace('o', '/') for x in rec.split('_')[1:7]]
    env = dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', LABEL=label, T1MIN=tmin,
               CORRTOL=tol, KILLMENU=MENU, UTUBE_EXP=uexp, YBLOCK=block, ROOTS=root)
    env.update(SETTING[kernel])
    made = fixed_order(work)
    env.update(made)
    if made:    # both forms are written out in C, so numpy's library may take its own routines; asked for those with AVX-512 it would break off where there are none
        del env['OPENBLAS_CORETYPE']
    env.update(fast_build.build(HERE, work, (8,)))      # the search in compiled steps, some six times faster; without a compiler the same in python
    seeds, out = os.path.join(work, 'start.json'), os.path.join(work, 'rec_%s.json' % rec)
    centre = image(chart, *box[:3]) if chart != '-' else box[:3]
    kind = lambda k: os.path.join(DATA, 'kind_%s_%s.json' % (k, chart if chart != '-' else label))
    py = [sys.executable, '-I', '-B']
    subprocess.run(py + [os.path.join(HERE, 'start_points.py')] + centre + [root, seeds], env=env, check=True, stdout=subprocess.DEVNULL)
    subprocess.run(py + [os.path.join(HERE, 'make_record.py'), kind('U'), seeds, '3'] + box + ['8', '4', '12', '1', out, 'NAs:NAs:' + kind('E2NAx'),
                         'NBs:NBs:' + kind('E2NBx')], env=env, check=True, stdout=subprocess.DEVNULL)
    return out


def stand_in(rec, work):
    """a file in the place of a record, for the texts that hold no digits of it"""
    r = dict(kind=8, cen=[], rad=[], Y=[], seed=[], atoms=[], keys=[])
    one = dict(utube=r, tubes=[dict(rec=r)] * 12, pairs=[[i, j, 0] for i in range(12) for j in range(i + 1, 12)], quads=[])
    path = os.path.join(work, 'rec_%s.json' % rec)
    with open(path, 'w') as f:
        json.dump(dict(box=dict(cs=[1, 1, 1], hs=[1, 1, 1]), roots={'1': one, '2': one}), f)
    return path


def leaf(module, out):
    m = re.fullmatch(r'(NPGPME|NPKPME)\.(.*?)(RecV1|Sep0V1|Ch0V1|Ch1V1|V1)', module)
    row = m and find('leaves.tsv', m.group(1), m.group(2))
    if not row:
        return False
    pack, stem, rec, root, tab, chunks, group, kernel, digits = row
    tabs = {'PM': ('SPSNH1', 'E2xPMV1'), 'MP': ('SPSNH1', 'E2xMPV1'), 'TE': ('SPSP1', 'E2TV1'), 'VpEp': ('SPSP1', 'E2VppV2'), 'VpEm': ('SPSP1', 'E2VpmV2'),
            'VpSp': ('SPSP1', 'E2VpSpV1'), 'VpSm': ('SPSP1', 'E2VpSmV1')}[tab]
    t = '%s.D3PTML.D3PTMTab%s' % tabs

    def texts(js, lean):
        os.makedirs(lean)
        subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'leaf_texts.py'), js, root, stem, 'e2g', t + '.tab_n3d8', '%s.D3PTMTab%s' % tabs, t + '.KT',
                        'LAY_n3d8s184', 'PTMCore1.LayV1', '10', '1', '-', '600'], env=dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', EMIT_PFX=pack,
                       EMIT_BASE=lean + '/'), check=True, stdout=subprocess.DEVNULL)
    work = tempfile.mkdtemp(prefix='leaf_')
    try:
        lean = os.path.join(work, 'tests')
        texts(stand_in(rec, work), lean)
        for part in ('Sep0V1', 'Ch0V1', 'Ch1V1', 'V1'):
            with open(os.path.join(lean, stem + part + '.lean'), encoding='utf-8') as f:
                text = f.read()
            if part.startswith('Ch') and chunks[int(part[2])] == 'q':
                text = quick(text)
            put(out, '%s.%s%s' % (pack, stem, part), text)
        if m.group(3) == 'RecV1':
            only = os.environ.get('KERNEL')
            for k in only or kernel + ''.join(x for x in 'AB' if x not in kernel):
                lean = os.path.join(work, 'record_' + k)
                try:
                    texts(record(rec, root, find('groups.tsv', group), k, work), lean)
                except subprocess.CalledProcessError:
                    sys.stderr.write('%s: setting %s broke off (without a C compiler, A needs a processor with AVX-512)\n' % (module, k))
                    continue
                with open(os.path.join(lean, stem + 'RecV1.lean'), encoding='utf-8') as f:
                    text = f.read()
                put(out, module, text)
                if hashlib.sha256(text.encode()).hexdigest()[:16] == digits:
                    break
                sys.stderr.write('%s: setting %s gives other last digits than ours\n' % (module, k))
            else:   # the text of the last setting stands in OUT; the code tells a script that it is not ours
                sys.exit(3)
    finally:
        shutil.rmtree(work)
    return True


def main():
    module, out = sys.argv[1:3]
    pack, _, name = module.partition('.')
    if pack in ('NPGPMJ', 'NPKPMJ'):
        row = find('joins.tsv', pack, name)
        if row:
            put(out, module, join(row))
            return
    elif leaf(module, out):
        return
    sys.exit('no such module in the tables of this folder: ' + module)


main()
