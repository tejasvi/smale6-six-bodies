# make_cell.py MODULE_OR_CELL OUT [--jobs N] [--work DIR] [--processor KIND] [--form FORM] [--keep]: writes all Lean files of the cell to which the module belongs, below OUT.
# make_cell.py list:NAMES OUT [--jobs N]: every module that the file NAMES names, one a line: each cell is made once, N cells at a time; files that are there already stay as they are.
#
# One cell = one box in (w, q, t) and one of two slots. data/cells.tsv says for each cell: form, processor kind, box, slot, table of start values, pairs.
# Steps: (1) start values: the 120 solutions of the nearest grid point are followed to the centre of the box; (2) one record a solution: a cubic centre in the
# three parameters, an approximate inverse, rectangles and a sign of exclusion, each tested in exact integer arithmetic; (3) only in the forms c*, w*: a
# certificate over the whole box for the solutions whose record fails, or one for two solutions that come close to each other; (4) the texts.
import atexit, glob, json, lzma, os, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.dirname(HERE)
KINDS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
# the last digits depend on the processor on which a cell was first written: 512 = AMD with AVX-512, 512i = Intel with AVX-512, 256 = with AVX2 only
# (the switches are those of OpenBLAS and of numpy 2.5.3; the size of the second cache decides how OpenBLAS cuts larger matrices)
CPU = {'512': {'OPENBLAS_CORETYPE': 'SKYLAKEX'}, '512i': {'OPENBLAS_CORETYPE': 'SKYLAKEX', 'OPENBLAS_L2_SIZE': '2048'},
       '256': {'OPENBLAS_CORETYPE': 'HASWELL', 'OPENBLAS_L2_SIZE': '512', 'NPY_DISABLE_CPU_FEATURES': 'X86_V4 AVX512_ICL AVX512_SPR'},
       '512.1024': {'OPENBLAS_CORETYPE': 'SKYLAKEX', 'OPENBLAS_L2_SIZE': '1024'}}
P = lambda *a: os.path.join(HERE, *a)
RUN = P('core', 'kt4fast', 'run', 'kt4run_v1.py'); REC = P('cubic', 'kdag', 'py', 'emit', 'npa_kt4_emit_pm_v5c.py'); INV = P('inverted', 'py', 'npa_kt4_emit_pm_inv_v1.py')
GEN = os.path.join(TOP, 'data', 'gen_NR_PM_K.json')
C = {'cb_tm2k_v1': P('core', 'kt4fast', 'run', 'cb_tm2k_v1.c'), 'tm4k_v2': P('core', 'kt4fast', 'run', 'tm4k_v2.c'), 'pk2k_v3': P('box', 'snap1', 'kit', 'pk2k', 'pk2k_v3.c'),
     'same_digits': P('same_digits.c'), 'same_linear': P('same_linear.c')}
# on a processor without AVX-512 the cells of the kinds 512 and 512i go through same_linear.py: linear algebra and powers in fixed steps, whatever the processor is; the constant
# matrices of the certificates come out of data/fit_matrices.txt.xz, the last digits of the start values out of data/start_digits.txt.xz; an Intel processor takes this way for the certificates of kind 512 (its library cuts large matrices in another way)
STEPS = {'512': 'avx512', '512.1024': 'avx512', '512i': 'avx512intel'}


# files of a kind of solution that many cells share (equations and charts): written together with this cell
SHARED = {'PNf': 'K57i1_N2_t00_w8q1_2_0_c3', 'PairPNb': 'K56i0_N1_t31_w8q1_6_0_m110_101_p10', '': 'K58i0_N2_t03_w8q1_7_0_nonea'}

# three files stand in the published list with the lines '#print axioms' of a second check at their end (the compiled file is the same with and without them)
AXIOM_LINES = {'K56i0_N1_t00_w8q1_0_0', 'K57i0_N1_t27_w8q1_7_0_w0', 'K57i1_N2_t26_w8q1_1_0_w1_q0'}


class Stop(Exception):
    pass


def has512():
    try:
        return ' avx512f ' in open('/proc/cpuinfo').read(200000)
    except OSError:
        return False


def intel():
    try:
        return 'GenuineIntel' in open('/proc/cpuinfo').read(5000)
    except OSError:
        return False


def cells():
    for l in open(os.path.join(TOP, 'data', 'cells.tsv')):
        if l[0] != '#':
            p = l.rstrip('\n').split('\t')
            yield p[0], dict(form=p[1], cpu=p[2], box=p[3:9], slot=p[9], start=p[10], pairs=p[11], first=p[12])


DIGITS, LOCK = {}, threading.Lock()


def start_digits(name):
    """the line of this cell in data/start_digits.txt.xz (None for a cell that starts from a table directly)"""
    with LOCK:
        if not DIGITS:
            for l in lzma.open(os.path.join(TOP, 'data', 'start_digits.txt.xz'), 'rt'):
                n, w = l.split()
                DIGITS[n] = w
    return DIGITS.get(name)


def find(m, T=None):
    T = T or dict(cells())
    if m in T:
        return m, T[m]
    q = m.split('.')
    if q[0] == 'NPPC1':
        q = q[1:]
    if q[0] == 'NPAPM1' and len(q) > 2:
        q = ['', q[1] + '.' + q[2]]
    n = q[1] if len(q) > 1 else q[0]
    s = re.match(r'(Ch|Rows)(PairPNb|PNa|PNb|PNeP|PNeM|PNf)(H|J|J_ok)?$', n)
    if q[0] == 'NPAPMC1C' and s:
        n = SHARED.get(s.group(2), SHARED[''])
    names = [n]
    if q[0] == 'NPAPMCL':
        names = [re.sub(r'(K|R\d+)$', '', n[1:])]
    if q[0] == 'NPAPMC1C':
        n = n[3:] if n.startswith('W2_') else n
        names = [n[:i] for i in range(len(n), 0, -1) if i == len(n) or n[i] == '_']
    for x in names:
        if x in T:
            return x, T[x]
    raise Stop('no cell for %s' % m)


def mine():
    """ending of a temporary name: no other process and no other thread uses it"""
    return '.%d-%d.part' % (os.getpid(), threading.get_ident())


def plain(d):
    """LD_PRELOAD ends a name at a space or a colon: below such a path the compiled helpers go into a temporary folder"""
    if not re.search(r'[\s:]', d):
        return d
    t = tempfile.mkdtemp(prefix='cell-lib-')
    atexit.register(shutil.rmtree, t, True)
    for n in C:
        if os.path.exists(os.path.join(d, n + '.so')):
            shutil.copy(os.path.join(d, n + '.so'), t)
    return t


def lines(f, rel, W, env, last):
    """a helper that rewrites lines of the texts below src; it has run to its end when its last line is `last FOLDER total NUMBER`"""
    r = subprocess.run(['bash', P('near', 'box', 'npfast', f), os.path.join('src', rel)], cwd=W, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, env=env)
    if r.returncode or not re.match(last + r' \S+ total \d+$', r.stdout.rstrip().rsplit('\n', 1)[-1]):
        raise Stop('%s did not run to its end, see %s' % (f, W))


def libs(d):
    """the helpers in C, compiled once (any C compiler for x86-64): three with exact integer arithmetic; same_digits = hypot, cabs, csqrt with one fixed rounding;
    same_linear = linear algebra and powers in fixed steps"""
    d = plain(d)
    os.makedirs(d, exist_ok=True)
    for n, s in C.items():
        o = os.path.join(d, n + '.so')
        if not os.path.exists(o):
            t = o + mine()
            how = {'same_digits': ['-O2', '-march=x86-64', '-mtune=generic', '-ffp-contract=off'], 'same_linear': ['-O2', '-ffp-contract=off']}.get(n, ['-O3', '-march=x86-64-v3'])
            subprocess.run([os.environ.get('CC', 'cc'), *how, '-fvisibility=default', '-shared', '-fPIC', '-o', t, s, '-lm'], check=True)
            os.replace(t, o)
    if not os.path.exists(os.path.join(d, 'same_digits.looked')):
        look = "import os; m = '/proc/self/maps'; print(abs(17 + 27j).hex(), not os.path.exists(m) or 'same_digits.so' in open(m).read())"
        r = subprocess.run([sys.executable, '-c', look], env=dict(os.environ, LD_PRELOAD=os.path.join(d, 'same_digits.so')), capture_output=True, text=True).stdout.strip()
        if r != '0x1.fe7f6f939a553p+4 True':                         # the usual builds of the C library give .. a554p+4
            raise Stop('same_digits.so has no effect here, the last digits would differ (%s); it lies in %s, LD_PRELOAD takes no path with a space or a colon' % (r, d))
        open(os.path.join(d, 'same_digits.looked'), 'w').close()
    return d


def make(name, c, out, jobs, work, keep):
    W = os.path.join(work, name)
    shutil.rmtree(W, ignore_errors=True)
    os.makedirs(W)
    lib = libs(os.environ.get('CELL_LIB') or os.path.join(work, 'lib'))
    env = {k: v for k, v in os.environ.items() if not k.startswith(('PYTHON', 'KT4', 'CB_', 'U4', 'CERTMAP', 'PAIRMAP', 'W2'))}
    foreign = c.get('foreign') or c['cpu'] == '512' and c['form'][0] in 'cw' and intel()
    steps = [P('same_linear.py'), STEPS[c['cpu']]] if foreign and c['cpu'] in STEPS else []
    env.update(CPU['256' if steps else c['cpu']], CELL_LIB=lib, PYTHONDONTWRITEBYTECODE='1', SAME_LIB=os.path.join(lib, 'same_linear.so'))
    env.pop('FIT_KIND', None)
    env.pop('START_DIGITS', None)
    if steps:
        env['FIT_KIND'] = '512i' if c['cpu'] == '512i' else '512'
        if start_digits(name):
            env['START_DIGITS'] = os.path.join(W, 'start_digits.txt')
            open(env['START_DIGITS'], 'w').write(start_digits(name))
    for k in ('OMP', 'OPENBLAS', 'MKL'):
        env[k + '_NUM_THREADS'] = '1'
    env['LD_PRELOAD'] = ':'.join(x for x in (os.path.join(lib, 'same_digits.so'), env.get('LD_PRELOAD')) if x)
    box, form = c['box'], c['form']
    mod = c['first'] + '.' + name
    rel = mod.replace('.', os.sep)

    def py(log, *a, **e):
        with open(os.path.join(W, log), 'a') as f:
            r = subprocess.run([sys.executable, '-B'] + steps + [str(x) for x in a], cwd=W, stdout=f, stderr=subprocess.STDOUT, env=dict(env, **e)).returncode
        return r, open(os.path.join(W, log)).read()

    inv = form in ('ai', 'li') or form[0] == 'b' and form[2] == 'I'
    if c['start'].endswith('.json'):
        shutil.copyfile(os.path.join(TOP, 'data', c['start']), os.path.join(W, 'seeds.json'))
    else:
        py('start.out', P('near', 'py', 'pmc_seeds_v2.py'), 'cellauto', GEN, os.path.join(glob.escape(os.path.join(TOP, 'data', c['start'], c['slot'])), 'start_*.json'), *box, 'seeds.json')
    if not os.path.exists(os.path.join(W, 'seeds.json')):
        raise Stop('no start values, see ' + W + '/start.out')
    J = [('%s.out' % k, RUN, REC, 'recsC', GEN, 'seeds.json', *box, k, k + '.jsonl') for k in KINDS if not (k == 'PNa' and inv)]
    if inv:
        geni = os.path.join(lib, 'GENI.json')
        if not os.path.exists(geni):
            t = os.path.join(W, 'GENI.json')
            py('inv.out', P('inverse', 'py', 'npamh_invlean_v2.py'), GEN, 'PNa', 'INVT.json', '5,6')
            py('inv.out', INV, 'geninv', GEN, 'INVT.json', t)
            shutil.copy(t, geni + mine())
            os.replace(geni + mine(), geni)
        py('inv.out', P('inverse', 'py', 'npamh_inv_v2.py'), 'seeds', 'seeds.json', 'PNa', 'seeds_inv23.json', '2,3')
        J.append(('PNaI.out', RUN, INV, 'recsCI', geni, 'seeds_inv23.json', *box, 'PNa', 'PNaI.jsonl'))
    with ThreadPoolExecutor(max(1, jobs)) as ex:
        list(ex.map(lambda a: py(*a), J))
    rec = ['PNaI.jsonl' if inv else 'PNa.jsonl'] + [k + '.jsonl' for k in KINDS[1:]]
    if not all(os.path.exists(os.path.join(W, r)) for r in rec):
        raise Stop('records missing, see ' + W)
    src = os.path.join(W, 'src')
    os.makedirs(src, exist_ok=True)
    ok = lambda mark, t: mark in t and os.path.exists(os.path.join(src, rel, 'Piece.lean'))
    give = [src]
    if form in ('a3', 'a4', 'a5'):
        e = {'U4RHI': '0.5'} if form == 'a5' else {}
        r, t = py('text.out', RUN, P('near', 'py', 'emit_xu4_v3.py'), GEN, *box, 'src', mod, '0.03', '20', *rec, **e)
        if not ok('XU4 LAYER rewrites', t):
            raise Stop('no texts, see ' + W + '/text.out')
        if form != 'a3':
            r, t = py('shift.out', P('near', 'py', 'shiftdef_v1.py'), os.path.join('src', rel), os.path.join('src3', rel))
            if 'SHIFTDEF OK' not in t:
                raise Stop('shift, see ' + W)
        if name in AXIOM_LINES:
            with open(os.path.join(src, rel, 'B0.lean'), 'r+') as f:
                for x in re.findall(r'(?m)^namespace (.*\.R[0-9]+)$', f.read()):
                    f.write(''.join('#print axioms %s.%s\n' % (x, y) for y in ('ok', 'cPh', 'rect', 'qT')))
    elif form[0] == 'b':
        older(form, box, W, py, rec, src, rel, mod, lib, env)
    elif form in ('ai', 'li'):
        r, t = py('text.out', RUN, P('near', 'py', 'emit_xu4i_v1.py'), 'emitCRFI', '--cubic', '--twin-dir=' + P('cubic', 'kdag', 'py', 'p43c'), '--twin-ext=' + P('cubic', 'kdag', 'py', 'ext'),
                  os.path.join(lib, 'GENI.json'), *box, 'src', mod, '0.03', '20', *rec, U4RHI='0.5')
        if not ok('XU4I LAYER rewrites', t):
            raise Stop('no texts, see ' + W + '/text.out')
        lines('fastlines_v1.sh', rel, W, dict(env, ROWSHIFT='1'), 'ROWSHIFT2')
        for f in os.listdir(os.path.join(src, rel)):
            if not f.endswith('.lean'):
                os.remove(os.path.join(src, rel, f))
        if form == 'li':
            os.makedirs(os.path.join(W, 'lsrc'))
            py('join.out', P('near', 'py', 'xl', 'pmc_light_v1.py'), 'src', rel, 'lsrc', 'L' + name, os.path.join(lib, 'GENI.json'), 'B2', 'NPAPMCL')
            py('join.out', P('near', 'py', 'xl', 'hjoin_v8.py'), os.path.join('src', rel), mod, 'lsrc/NPAPMCL', 'NPAPMCL.L' + name, 'NPPI1.FPI2.kfPI2', 'NPAPMCT.' + name, 'lsrc', 'copy')
            if not os.path.exists(os.path.join(W, 'lsrc', 'NPAPMCT', name, 'Piece.lean')):
                raise Stop('join, see ' + W + '/join.out')
            give.append(os.path.join(W, 'lsrc'))
    elif form in ('l1', 'l2'):
        r, t = py('text.out', RUN, P('near', 'py', 'emit_xu4l_v%s.py' % form[1]), GEN, *box, 'src', mod, '0.03', '24', *rec, U4RHI='0.5')
        if not ok('XU4L LAYER rewrites', t):
            raise Stop('no texts, see ' + W + '/text.out')
    else:
        light(name, c, W, py, rec, src, rel, mod, ok)
    n = 0
    for g in give:
        for r, ds, fs in os.walk(g):
            for f in fs:
                if f.endswith('.lean'):
                    d = os.path.join(out, os.path.relpath(r, g))
                    os.makedirs(d, exist_ok=True)
                    t = os.path.join(d, '.' + f + mine())
                    shutil.copyfile(os.path.join(r, f), t)
                    os.replace(t, os.path.join(d, f))
                    n += 1
    if not keep:
        shutil.rmtree(W)
    return n


def older(form, box, W, py, rec, src, rel, mod, lib, env):
    """the cells NPAPM1.*: form b + writer + N or I (one kind of solution with inverted unknowns) + state of the rewriting of the proofs.
    Writer: c centre of degree three, s shifted, m squared test of pairs, u tube of order four, x and y tube of order four with the ratio test of pairs (y: largest radius)"""
    how, inverted, state = form[1], form[2] == 'I', form[3]
    g = os.path.join(lib, 'GENI.json') if inverted else GEN
    m = 'emitCRFI' if inverted else 'emitCRF'
    twin = ['--cubic', '--twin-dir=' + P('cubic', 'kdag', 'py', 'p43c'), '--twin-ext=' + P('cubic', 'kdag', 'py', 'ext')]
    a = {'c': [P('cubic', 'kdag', 'py', 'emit', 'npa_kt4_emit_pm_v5c2.py'), m] + twin + [g], 's': [P('cubic', 'kdag', 'py', 'emit', 'npa_kt4_emit_pm_v5c2.py'), m, g],
         'm': [P('order4u', 'py', 'emit_m2_v2.py'), m, g], 'u': [P('order4u', 'py', 'emit_u4i_v1.py'), m] + twin + [g],
         'x': [P('near', 'py', 'emit_xu4_v3.py'), GEN], 'y': [P('near', 'py', 'emit_xu4_v3.py'), GEN]}[how]
    py('text.out', RUN, *a, *box, 'src', mod, '0.03', '20', *rec, **({'U4RHI': '0.5'} if how == 'y' else {}))
    if not os.path.exists(os.path.join(src, rel, 'Piece.lean')):
        raise Stop('no texts, see ' + W + '/text.out')
    if state != '0':
        lines('fastlines_v1.sh', rel, W, dict(env, ROWSHIFT='1' if state == '3' else '0'), 'ROWSHIFT2' if state == '3' else 'FASTLINES')
    if state == '2':
        lines('rowshift_v1.sh', rel, W, env, 'ROWSHIFT')
    for f in os.listdir(os.path.join(src, rel)):
        if not f.endswith('.lean'):
            os.remove(os.path.join(src, rel, f))


def light(name, c, W, py, rec, src, rel, mod, ok):
    """forms c2, c3, c5, w6: records where they pass, else a certificate over the whole box, else (c5, w6) one certificate for two neighbouring solutions"""
    form, start = c['form'], os.path.join(TOP, 'data', c['start'])
    drop = set()
    for z in c['pairs'].split(',') if c['pairs'] else []:
        a, k, b = z.split(':')
        drop |= {'PNb' + a, k + b}
    want = []
    for k in KINDS:
        for l in open(os.path.join(W, k + '.jsonl')):
            r = json.loads(l)
            z = '%s%d' % (r['key'], r['idx'])
            if not r.get('good') and z not in drop:
                want.append(z)
    line = ' '.join([name] + c['box'] + [c['slot']])
    crt = lambda z: os.path.join(W, 'certs', name, 'cert_%s.json' % z)
    paired, pairfiles = set(), []
    for rnd in range(5):
        need = [z for z in want if not os.path.exists(crt(z))]
        if need:
            open(os.path.join(W, 'certs_cells.txt'), 'w').write(line + ' ' + ','.join(need) + '\n')
            py('certs.out', P('near', 'py', 'wbc_cert_v2.py'), 'certs_cells.txt', start, 'certs.jsonl', 'certs')
            miss = [z for z in want if not os.path.exists(crt(z)) and z not in paired]
            if miss:
                if form not in ('c5', 'w6'):
                    raise Stop('no certificate for ' + ' '.join(miss))
                open(os.path.join(W, 'pairs_cells.txt'), 'w').write(line + ' ' + ','.join(miss) + '\n')
                py('pairs.out', P('near', 'py', 'pair_cert_v3.py'), 'pairs_cells.txt', start, 'pairs.jsonl', 'pairs')
                got = sorted({(r['file'], r['classP'], r['classM']) for r in map(json.loads, open(os.path.join(W, 'pairs.jsonl'))) if r.get('result') == 'PASS'})
                paired = {x for g in got for x in g[1:]}
                pairfiles = [g[0] for g in got]
                miss = [z for z in want if not os.path.exists(crt(z)) and z not in paired]
                if miss:
                    raise Stop('no certificate for ' + ' '.join(miss))
        json.dump({z: crt(z) for z in want}, open(os.path.join(W, 'certmap.json'), 'w'))
        json.dump(pairfiles, open(os.path.join(W, 'pairmap.json'), 'w'))
        shutil.rmtree(src, ignore_errors=True)
        os.makedirs(src)
        e = dict(CERTMAP=os.path.join(W, 'certmap.json'), U4RHI='0.5')
        if form in ('c5', 'w6'):
            e['PAIRMAP'] = os.path.join(W, 'pairmap.json')
        if form == 'w6':
            os.makedirs(os.path.join(W, 'w2'), exist_ok=True)
            e.update(W2PAIRS=c['pairs'], W2SEEDS=os.path.join(W, 'seeds.json'), W2WORK=os.path.join(W, 'w2'))
        r, t = py('text%d.out' % rnd, RUN, P('near', 'py', 'emit_xu4lc_v%s.py' % form[1]), GEN, *c['box'], 'src', mod, '0.03', '24', *rec, **e)
        if ok('XU4LC LAYER certificate classes', t) and (form != 'w6' or 'W2 ENTRIES' in t):
            return
        more = [a + b for x in re.findall(r'LIGHT FAIL light ALL.*', t)[-1:] for a, b in re.findall(r'([A-Za-z]+):(\d+):', x)]
        more = [z for z in dict.fromkeys(more) if z not in want]
        if not more:
            raise Stop('no texts, see %s/text%d.out' % (W, rnd))
        want += more
    raise Stop('five rounds without texts')


def room():
    """how many cells at a time: one a processor, and half a gigabyte of free memory for each"""
    n = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count() or 1
    try:
        m = [int(l.split()[1]) for l in open('/proc/meminfo') if l.startswith('MemAvailable:')][0]
        n = min(n, m // 500000)
    except (OSError, IndexError):
        pass
    return max(1, n)


def many(names, out, jobs, work, keep, few):
    """every module of the list, each cell once; returns the messages of what could not be made"""
    T, todo, bad, there = dict(cells()), {}, [], 0
    for m in names:
        if os.path.exists(os.path.join(out, m.replace('.', os.sep) + '.lean')):
            there += 1
            continue
        try:
            n, c = find(m, T)
            todo[n] = c
        except Stop as e:
            bad.append(str(e))
    print('%d names, %d there already, %d cells to make, %d at a time' % (len(names), there, len(todo), jobs), flush=True)
    if not todo:
        if not os.listdir(work):
            os.rmdir(work)
        return bad
    os.environ['CELL_LIB'] = libs(os.environ.get('CELL_LIB') or os.path.join(work, 'lib'))
    failed = []

    def one(x):
        n, c = x
        try:
            k = make(n, dict(c, foreign=few), out, 1, work, keep)
            print('%s: %d files, form %s' % (n, k, c['form']), flush=True)
        except (Stop, OSError, subprocess.SubprocessError) as e:
            print('STOP %s %s' % (n, e), file=sys.stderr, flush=True)
            bad.append('%s: %s' % (n, e))
            failed.append(n)

    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, todo.items()))
    if not failed and not keep:
        shutil.rmtree(work, ignore_errors=True)
    return bad


if __name__ == '__main__':
    a = sys.argv[1:]
    o = {}
    for k in ('--jobs', '--work', '--processor', '--form'):
        if k in a:
            i = a.index(k)
            o[k] = a[i + 1]
            del a[i:i + 2]
    keep, few = '--keep' in a, '--no-avx512' in a or not has512()          # --no-avx512: work as on a processor without AVX-512 (for a test)
    a = [x for x in a if x not in ('--keep', '--no-avx512')]
    out = os.path.abspath(a[1])
    work = os.path.abspath(o.get('--work') or os.path.join(out, '.work-%d' % os.getpid()))
    os.makedirs(work, exist_ok=True)
    if a[0].startswith('list:'):
        bad = many(list(dict.fromkeys(l.split()[0] for l in open(a[0][5:]) if l.strip())), out, int(o.get('--jobs') or room()), work, keep or '--work' in o, few)
        if bad:
            print('%d not made, the first: %s' % (len(bad), bad[0]), file=sys.stderr)
        sys.exit(1 if bad else 0)
    try:
        name, c = find(a[0])
        c['cpu'] = o.get('--processor', c['cpu'])
        c['form'] = o.get('--form', c['form'])
        c['foreign'] = few
        n = make(name, c, out, int(o.get('--jobs', os.cpu_count() or 1)), work, keep)
        print('%s: %d files, form %s' % (name, n, c['form']))
    except Stop as e:
        print('STOP', a[0], e)
        sys.exit(1)
    if '--work' not in o and not keep:
        shutil.rmtree(work, ignore_errors=True)
