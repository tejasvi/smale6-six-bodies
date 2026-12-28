"""make.py MODULE OUT: writes the Lean text of one module of the families PVF1L and PMVCL to OUT/<its path>.lean.

A leaf is one text RecV1 with the numbers (120 or 108 records and a disc for the last unknown) and some twenty texts with the tests (Ch..V1, Sep..V1, V1); the
tests contain no digits of the record and are written at once. For RecV1 the record is searched anew out of the box alone: follow.py leads the classes of
solutions from a reference point to the centre of the box, start_list.py and start_crossing.py put the start points into their charts, make_record.py makes
the record and tests it exactly with integers, leaf_texts.py writes the texts."""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import fast_build
# our records were made on two kinds of processors, and the last digits come in two forms: A as with AVX-512, B as with AVX2 only. fixed_order.c and linear.c
# write both forms out, on any processor; where no C compiler is found, the matrix library of numpy is asked for the routine of that name, and A needs AVX-512
SETTING = {'A': dict(FORM='A', OPENBLAS_CORETYPE='SKYLAKEX'), 'B': dict(FORM='B', OPENBLAS_CORETYPE='HASWELL')}
MENU = 'T3re,T2,S,T3ab,KillK,KillK2,T3ab2,imNeS,SV,T3abV,imNeSV,KillK2V'
TABLE = 'PMVC1.D3PTML.D3PTMTabPMVC2V1'


def find(*key):
    with open(os.path.join(DATA, 'leaves.tsv')) as f:
        for line in f:
            row = line.rstrip('\n').split('\t')
            if tuple(row[:2]) == key:
                return row
    return None


def fixed_order(work):
    """compiles fixed_order.c; gives back the setting for the programs, empty without a C compiler"""
    path = os.path.join(work, 'fixed_order.so')
    for cc in (os.environ.get('CC'), 'cc', 'gcc', 'clang'):
        for quick in (['-march=native'], []):
            if cc and shutil.which(cc) and not subprocess.run([cc, '-O2', '-ffp-contract=off'] + quick + ['-shared', '-fPIC', '-o', path, os.path.join(
                    HERE, 'fixed_order.c'), '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
                return dict(FIXED_ORDER=path)
    return {}


def record(numbers, kernel, crossing, start, work, name):
    """the record of one box, searched anew; gives back the path of its file"""
    box = [x.replace('o', '/') for x in numbers]
    env = dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', D2='1', D3='-1', KILLMENU=MENU,
               VCROSS='on', VROOT='N2', VXB='31,35,38,39,42,44', VXL=crossing, SEEDROOTS='2', SEEDRES='1e-5', E2MODE='auto', ROOTS='2')
    env.update(SETTING[kernel])
    made = fixed_order(work)
    env.update(made)
    if made:    # both forms are written out in C, so numpy's library may take its own routines; asked for those with AVX-512 it would break off where there are none
        del env['OPENBLAS_CORETYPE']
    env.update(fast_build.build(HERE, work, (8,)))      # the search in compiled steps, some six times faster; without a compiler the same in python
    at = lambda n: os.path.join(work, n)
    kind = lambda k: os.path.join(DATA, 'kind_%s.json' % k)

    def run(program, *args):
        subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, program)] + list(args), env=env, check=True, stdout=subprocess.DEVNULL)
    run('follow.py', 'track', os.path.join(DATA, 'reference_PM.json'), *box[:3], at('a.json'), box[5])
    run('start_list.py', at('a.json'), at('b.json'), '0.3')
    run('start_crossing.py', at('b.json'), at('c.json'))
    if start != '-':        # 78 leaves: the last unknown starts at the value of our first computation, otherwise a last digit comes out differently
        with open(at('c.json')) as f:
            points = json.load(f)
        points['roots']['2']['U2'] = [float(x) for x in start.split()]
        with open(at('c.json'), 'w') as f:
            json.dump(points, f)
    run('make_record.py', kind('U'), at('c.json'), '3', *box, '8', '4', '12', '1', at(name), *['%s:%s:%s' % (k, k, kind(k)) for k in ('L', 'X', 'B', 'VL', 'VB')])
    return at(name)


def stand_in(tubes, work, name):
    """a file in the place of a record, for the texts that hold no digits of it"""
    r = dict(kind=0, cen=[], rad=[], Y=[], seed=[], atoms=[], keys=[])
    one = dict(utube=r, tubes=[dict(rec=r)] * tubes, pairs=[[i, j, 0] for i in range(tubes) for j in range(i + 1, tubes)], quads=[])
    with open(os.path.join(work, name), 'w') as f:
        json.dump(dict(box=dict(cs=[1, 1, 1], hs=[1, 1, 1]), roots={'2': one}), f)
    return os.path.join(work, name)


def twin(part, text):
    """the tests in the form with the faster evaluator"""
    short, module = ('CT', 'PVFT.ChTwinV1') if part.startswith('Ch') else ('ST', 'PVFT.SepTwinV1')
    return 'import %s\n' % module + re.sub(r':= by decide \+kernel$', ':= PVFT.%s.ok (by decide +kernel)' % short, text, flags=re.M)


def main():
    module, out = sys.argv[1:3]
    m = re.fullmatch(r'(PVF1L|PMVCL)\.((?:PVFB|PVC)([0-9ox]+?)(?:r2)?)(RecV1|Ch\d+V1|Sep\d+V1|V1)', module)
    row = m and find(m.group(1), m.group(2))
    if not row:
        sys.exit('no such module in the table of this folder: ' + module)
    pack, leaf, tubes, form, crossing, kernel, digits, start = row
    numbers = m.group(3).split('x')
    name = 'rec_b_%s.json' % '_'.join(numbers)
    home = os.path.join(out, pack)

    def texts(js, lean):
        os.makedirs(lean)
        subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'leaf_texts.py'), js, '2', leaf, 'angsu', TABLE + '.tabsu_n3d8', 'PMVC1.D3PTMTabPMVC2V1',
                        TABLE + '.KT', 'LAY_n3d8s184', 'PTMCore1.LayV1', '15', '1' if tubes == '108' else '0', '-', '600'],
                       env=dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', EMIT_KINDS='0,1,2,3,4', EMIT_PFX=pack, EMIT_BASE=lean + '/'), check=True,
                       stdout=subprocess.DEVNULL)

    def put(part, text):
        path = os.path.join(home, leaf + part + '.lean')
        with open('%s.part%d' % (path, os.getpid()), 'w', encoding='utf-8') as f:
            f.write(text)
        os.replace(f.name, path)                    # in one step: nobody sees half a text, also with calls side by side
    work = tempfile.mkdtemp(prefix='leaf_')
    try:
        os.makedirs(home, exist_ok=True)
        lean = os.path.join(work, 'tests')
        texts(stand_in(int(tubes), work, name), lean)
        for file in sorted(os.listdir(lean)):
            part = file[len(leaf):-5]
            if part != 'RecV1':
                with open(os.path.join(lean, file), encoding='utf-8') as f:
                    text = f.read()
                put(part, twin(part, text) if form == 't' and part != 'V1' else text)
        if m.group(4) == 'RecV1':
            only = os.environ.get('KERNEL')
            for k in only or kernel + ''.join(x for x in 'AB' if x not in kernel):
                lean = os.path.join(work, 'record_' + k)
                try:
                    texts(record(numbers, k, crossing, start, work, name), lean)
                except subprocess.CalledProcessError:
                    sys.stderr.write('%s: setting %s broke off (without a C compiler, A needs a processor with AVX-512)\n' % (module, k))
                    continue
                with open(os.path.join(lean, leaf + 'RecV1.lean'), encoding='utf-8') as f:
                    text = f.read()
                put('RecV1', text)
                if hashlib.sha256(text.encode()).hexdigest()[:16] == digits:
                    break
                sys.stderr.write('%s: setting %s gives other last digits than ours\n' % (module, k))
            else:   # the text of the last setting stands in OUT; the code tells a script that it is not ours
                sys.exit(3)
    finally:
        shutil.rmtree(work)


main()
