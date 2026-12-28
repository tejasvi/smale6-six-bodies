#!/usr/bin/env python3
"""leaf.py MODULE OUT

Writes the Lean text of MODULE to OUT/<its path>.lean.  A leaf (the name up to r1 or r2) has these files:
  NPGPML.<leaf>RecV1                 the record: box, tubes, keys (numbers, needs the search)
  NPGPML.<leaf>Ch<i>V1, Sep0V1, V1   the checks and the piece (follow from the name and one line of data/leaves.tsv)
  NPGPML.<leaf>WxV1                  what the W part needs of the leaf (names PM..)
  NKW2.KWT.<leaf>.R<r>RecV1          the four tubes of chart W (numbers, needs the search); NKW3 the same with one more way to decide
  NKW2.KWT.<leaf>.R<r>ChV1, R<r>V1, NKW2.P.<leaf>V1
  NPGOWNH<n>.W.KWT.<leaf>.R<r>.. (names PM..), NPGOWNH<n>.MPW.KWT.<leaf>.R<r>.. (names MP..), NPGOWNH<n>.W.P.<leaf>V1   the same three files and the piece under other package names (n = 1, 3, 4, 6)
The box stands in the name: ..B<c1>x<c2>x<c3>x<h1>x<h2>x<h3>r<root>, o is the fraction bar, m a minus sign.
A file that needs no numbers is written with an empty record in place of the search (0.3 seconds).
For a RecV1 the table holds the first digits of the SHA-256 of our text and the processor kernels of our search (A = AVX-512, H = AVX2). When the digits
are not ours the program searches once more under the other kernels; it also takes the edition of the writer that gives them, and says at the end whether the text is ours.
One search gives all RecV1 files of its leaf: the program writes them all. The records of two leaves came out of another program, they go along in data/texts.
Our C library was glibc 2.43 in its build for x86-64-v3. Where another one gives other last digits the program compiles same_digits.c (hypot, cabs, csqrt with the digits of ours) and lays it in front of the search.
With a C compiler (or LINEAR) the search takes one to two minutes of processor time, without it about ten; the digits are the same.
LEAF_PROCESSES = processes of the search (any number gives the same digits); LEAF_KERNELS = A or H: only these; SAME_DIGITS = FILE.so: same_digits.c compiled already; LINEAR = FILE.so: near/core/linear.c compiled already."""
import hashlib, json, lzma, math, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); KINDS = os.path.join(DATA, 'kinds')
PY = sys.executable
MODULE = re.compile(r'^(NPGPML|(?:NKW[23]|NPGOWNH[1346]\.(?:MPW|W))\.KWT|(?:NKW[23]|NPGOWNH[1346]\.W)\.P)\.((?:PM|MP)[A-Za-z0-9]*?[BX]([0-9m][0-9omx]*)r([12]))(?:\.R[12])?((?:Rec|Ch\d*|Sep\d+|Wx)?V1)$')
AVX2 = dict(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')
AVX512 = dict(OPENBLAS_CORETYPE='SkylakeX')
ONE = {k: '1' for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS')}


def table(name):
    with open(os.path.join(DATA, name)) as fh:
        for l in fh:
            if l.strip() and not l.startswith('#'):
                yield l.rstrip('\n').split('\t')


def run(cmd, env, log):
    with open(log, 'w') as fh:
        r = subprocess.run([PY, '-I', '-B'] + cmd, env=env, stdout=fh, stderr=subprocess.STDOUT).returncode
    if r:
        sys.exit('step %s ended with %d: %s' % (os.path.basename(cmd[0]), r, open(log).read().strip()[-300:]))


def val(s):
    a = s.split('/')
    return float(a[0]) / float(a[1]) if len(a) > 1 else float(a[0])


def reference(lab, c):
    """route S: the reference set of start points nearest to the box: first tau, then the size of m2, then t"""
    d = os.path.join(DATA, 'starts'); ct, cm, cz = val(c[0]), val(c[1]), val(c[2]); L = []
    for f in sorted(os.listdir(d)):
        m = re.match(r'^ref_([A-Z]+)_([0-9]+)o([0-9]+)_([0-9.]+)_([0-9.]+)\.json$', f)
        if m and m.group(1) == lab and not (lab == 'PM' and float(m.group(5)) == 1):
            L.append((int(m.group(2)) / int(m.group(3)), float(m.group(4)), float(m.group(5)), f))
    near = lambda M, key: min(M, key=key)
    a = near(L, lambda x: abs(x[0] - ct))[0]; L = [x for x in L if x[0] == a]; sc = cm / ct ** 1.5
    a = near(L, lambda x: abs(math.log(x[1]) - math.log(sc)))[1]; L = [x for x in L if x[1] == a]
    return os.path.join(d, near(L, lambda x: abs(math.log(x[2]) - math.log(cz if cz > 0 else 1e-9)))[3])


def library(w):
    """what the search needs in its environment so that these three functions have the last digits of our C library; one number tells whether they have them already (the version does not: one version is built in two ways)"""
    so = os.environ.get('SAME_DIGITS')
    if abs(17 + 27j).hex() == '0x1.fe7f6f939a553p+4' and not so: return {}
    if not so:
        so = os.path.join(w, 'same_digits.so'); cc = next((x for x in (shutil.which(y) for y in ('cc', 'gcc', 'clang')) if x), None)
        if cc is None or subprocess.run([cc, '-O2', '-march=x86-64', '-mtune=generic', '-ffp-contract=off', '-fPIC', '-shared', '-o', so, HERE + '/same_digits.c', '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            print('no C compiler here: with this C library some last digits can be other ones'); return {}
    return dict(LD_PRELOAD=os.path.abspath(so))


def kind(*p):
    return os.path.join(KINDS, *p) + '.json'


def record(lab, box, root, route, setting, w, lib={}):
    """start points, then the record of one root: the programs of the search, one process"""
    c, h = box[:3], box[3:]; hard = (lab == 'PM') == (root == '2')
    e = {k: v for k, v in os.environ.items() if k in ('PATH', 'LANG', 'HOME', 'TMPDIR')}
    e.update(ONE); e.update(AVX2 if setting == 'H' else AVX512); e.update(lib); e['FORM'] = '1' if setting == 'H' else '0'
    e.update(LAB=lab, D2='1' if lab == 'PM' else '-1', D3='-1' if lab == 'PM' else '1')
    g, s, j = w + '/g.json', w + '/s.json', w + '/record.json'; o = route; way = o['way']; mode = 'auto' if o.get('e2', 'auto') == 'auto' else 'skip'
    ref = kind('start_' + lab); near = HERE + '/near/'; U, L, X, B = [kind(o['set'], lab + '_' + x) for x in 'ULXB']
    K = ['L:L:' + L, 'X:X:' + (kind(o['x'], lab + '_X') if 'x' in o else X), 'B:B:' + B]; box6 = list(c) + list(h); deg = [o.get('deg', '8'), {'8': '4', '6': '3', '4': '2'}[o.get('deg', '8')]]
    if way in ('N', 'S', 'M'):
        es = dict(e, VCROSS='off', SEEDROOTS=root, E2MODE=mode, SEEDRES=o.get('res', '1e-2'))
        if 'thi' in o and mode == 'auto': es['E2SKIP_THI'] = o['thi']
        if way == 'M': es['CORRTOL'] = '1e-10'; es['E2SKIP_THI'] = '0'; e['E2SKIP_THI'] = '0'; e['CORRTOL'] = '1e-10'
        run([near + ('starts_v8.py' if way == 'M' else 'starts_v7.py'), 'track', reference(lab, c) if way == 'S' else ref] + c + [s, h[2]], es, w + '/starts.log')
        run([near + 'starts_to_search.py', s, g], e, w + '/s2g.log'); gen = near + o.get('gen', 'search_v17' if way == 'M' else 'search_v9') + '.py'
        if 'ut' in o: e['UTUBE_EXP'] = o['ut']
    elif way == 'W':
        es = dict(e, SEEDROOTS=root, E2MODE=mode, SEEDRES=o.get('res', '1e-2'), KEEPRES='1e-5')
        if 'thi' in o and mode == 'auto': es['E2SKIP_THI'] = o['thi']
        run([HERE + '/startw/starts_w.py', ref] + c + [g, h[2]], es, w + '/starts.log'); K.append('W:W:' + kind(o['w'], lab + '_W')); gen = HERE + '/nearw/search_w.py'
    else:
        uhi = val(c[2]) + val(h[2]); cut = '2.0' if hard and val(c[0]) - val(h[0]) >= 0.08 and uhi > 0.955 else '0.3'
        e['DEPS_ROOT'] = HERE; es = dict(e, E2MODE='auto', SEEDROOTS=root, KEEPRES='1e-1', SEEDRES='1e-1', BCUT=cut, WRES='1e-6')
        if uhi > 61 / 64 and o.get('above') != 'neck': run([HERE + '/neck/starts_continued.py', lab, root] + c + [g, '15/16'], es, w + '/starts.log')
        else: run([HERE + '/neck/starts_neck.py', ref] + c + [g, h[2]], es, w + '/starts.log')
        K.append('W:W:' + kind(o['w'], lab + '_W')); gen = None
    e['ROOTS'] = root; e['KILLMENU'] = o['menu']; tail = [U, g, '3'] + box6 + deg + ['12', os.environ.get('LEAF_PROCESSES', str(min(8, os.cpu_count() or 1))), j] + K
    if way == 'K':
        if o['set'] == 'nkr': e['NKR'] = '1'
        run([HERE + '/neck/search_neck.py', HERE, HERE + ('/nearw/search_rcp.py' if o['set'] == 'nkr' else '/nearw/search_w.py')] + tail, e, w + '/search.log')
    else:
        run([gen] + tail, e, w + '/search.log')
    if 'again' in o:
        j2 = w + '/record2.json'; e['KILLMENU'] = o['menu2']; run([near + o['again'] + '.py', j, j2, 'X:' + kind(o['x2'], lab + '_X')], e, w + '/again.log'); j = j2
    return j


def empty(k, deg, keys):
    """a record without numbers: k tubes and the four tubes of chart W with their pair keys"""
    t = lambda a, n: dict(kind=a, cls='', kill_note='', rec=dict(kind=n, cen=[], rad=[], Y=[], seed=[], atoms=[], keys=[]))
    P = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    pairs = [(i, j, 0) for i in range(k) for j in range(i + 1, k)] + [(i, k + j, 0) for i in range(k) for j in range(4)] + [(k + a, k + b, int(x)) for (a, b), x in zip(P, keys)]
    return dict(layout='LAY_n3d%ss184' % deg, box=dict(cs=[1, 1, 1], hs=[1, 1, 1]), kinds=[dict(name='W', index=4, json='')],
                roots=dict(r=dict(utube=dict(kind=10, cen=[], rad=[], Y=[]), tubes=[t('L', 0)] * k + [t('W', 4)] * 4, pairs=pairs, quads=[])))


def texts(pack, leaf, part, lab, root, js, src, writer, k, test, deg, chunk, wrow, T, env, v):
    """the original writers, called as we called them; returns the file that was asked for"""
    if pack == 'NPGPML':
        e = dict(env, EMIT_BASE=src + '/')
        if writer != 'text0': e.update(SEPC='1', SEPG='1150', SEP1='1', DEC4='1')
        run([HERE + '/texts/%s.py' % writer, js, root, leaf, 'angsu' if lab == 'PM' else 'ang', T[1], T[2], T[3], 'LAY_n3d%ss184' % deg, 'PTMCore1.LayV1', chunk, test, '-', '600'], e, v + '/text.log')
        if part == 'WxV1': run([HERE + '/texts/export%s.py' % deg, leaf, k, src], dict(e, WXTAB=T[1]), v + '/export.log')
        return os.path.join(src, leaf + part + '.lean')
    if pack.endswith('KWT'):
        a = ['NPGPML.%sRecV1' % leaf] + (['NPGPML.%sWxV1' % leaf] if lab == 'PM' else []) + ['NPGPML.D3PTMT.' + leaf]
        run([HERE + '/texts/w/%s.py' % wrow[1], js, root, leaf, src] + a, dict(env, KWTPFX=pack, W_KIND_JSON=kind(wrow[1].split('_')[1], lab + '_W')), v + '/text.log')
        return os.path.join(src, leaf, 'R%s%s.lean' % (root, part))
    q = '%s.KWT.%s.R%s' % (wrow[0], leaf, root)
    run([HERE + '/texts/piece.py', 'i', 'NPGPML.%sV1' % leaf, 'NPGPML.D3PTMT.' + leaf, q + 'V1', q, 'T_K', T[1], 'PTMCore1.LAY_n3d%ss184' % deg, k, pack, leaf + 'V1', src],
        dict(env, MODE='su' if lab == 'PM' else 's'), v + '/text.log')
    return os.path.join(src, leaf + 'V1.lean')


def cut(js, to, root):
    """the record cut to its tubes of kind W: some of our W files were written from such a short record, their heads count the tubes from 0"""
    with open(js) as fh: d = json.load(fh)
    r = d['roots'][root]; at = {i: n for n, i in enumerate(i for i, t in enumerate(r['tubes']) if str(t['kind']) == 'W')}
    d['roots'] = {root: dict(utube=r['utube'], tubes=[r['tubes'][i] for i in at], pairs=[[at[int(p[0])], at[int(p[1])], int(p[2])] for p in r['pairs'] if int(p[0]) in at and int(p[1]) in at])}
    with open(to, 'w') as fh: json.dump(d, fh)


def blocks(row, lab, pack):
    """the W entry of a leaf that belongs to the package of the module: package, writer, keys of the six pairs, name of the record, first digits of RecV1; without a package any entry (they all stand for one record)"""
    L = [x.split(':') for x in row[2].split(',')] if row[2] != '-' else []; p = pack.rsplit('.', 1)[0]
    if pack == 'NPGPML': return L[0] if L else None
    if pack.endswith('.P') and lab == 'MP' and p.endswith('.W'): p = p[:-1] + 'MPW'
    return next((x for x in L if x[0] == p), None)


def main():
    module, out = sys.argv[1], os.path.abspath(sys.argv[2]); m = MODULE.match(module)
    if not m: sys.exit('not a module of this folder: ' + module)
    pack, leaf, b, root, part = m.groups(); lab = leaf[:2]; box = [x.replace('m', '-').replace('o', '/') for x in b.split('x')]
    row = next((r for r in table('leaves.tsv') if r[0] == leaf), None)
    if row is None: sys.exit('no such leaf: ' + leaf)
    form = next(r for r in table('forms.tsv') if r[0] == row[1]); (writer, tset, deg, core, chunk, k, test, rec) = form[1:9]
    if pack != 'NPGPML' and blocks(row, lab, pack) is None: sys.exit('this leaf has no such file: ' + module)
    w = tempfile.mkdtemp(prefix='leaf_')
    try:
        t = b.replace('x', '_'); names = dict(b='rec_b_%s.json' % t, r='rec_b_%s_r%s.json' % (t, root), s='stdin', p='p_b_%s_r%s.json' % (t, root), n=leaf + '.json', z='rec_b_%s.json.zst' % t)
        T = {r[0]: r for r in table('tables.tsv')}[lab + ' ' + tset + ' ' + deg]
        env = dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', EMIT_PFX='NPGPML')
        if core == '1': env.update(zip(('KTC_CORE', 'KTC_CONST', 'KTC_EQ', 'KTC_TRANS'), T[4:8]))

        def one(pack, js, v):
            """one file out of a record: where it stands, and whether it begins with our digits (without numbers: always)"""
            wrow = blocks(row, lab, pack); w_file = pack.endswith('KWT'); want = (wrow[4] if w_file else row[5]) if part == 'RecV1' else ''; first = None
            forms = [(writer, wrow[3] if w_file else rec)]
            # what the numbers cannot tell stands in the head of a text; the table names the form that we know or think right, the others are tried when the digits are not ours
            if part == 'RecV1' and pack == 'NPGPML' and writer == 'text3': forms.append(('text4', rec))
            if part == 'RecV1' and w_file: forms += [(writer, x) for x in ([wrow[3][0], wrow[3][0] + 'c'] if lab == 'PM' else 'rbnspz') if x != wrow[3]]
            for q, code in forms:
                src = os.path.join(v, pack, q + '_' + code); os.makedirs(src); r = os.path.join(src, names[code[0]])
                if code.endswith('c'): cut(js, r, root)
                else: shutil.copyfile(js, r)
                made = texts(pack, leaf, part, lab, root, r, src, q, k, test, deg, chunk, wrow, T, env, v)
                if not os.path.exists(made): sys.exit('this leaf has no such file: ' + module)
                first = first or made
                if hashlib.sha256(open(made, 'rb').read()).hexdigest().startswith(want):
                    if part == 'RecV1': print('form', pack, q, code)
                    return made, True
            return first, False

        records = {'%s.%s%sRecV1' % (p, leaf, '' if p == 'NPGPML' else '.R' + root): p for p in ['NPGPML'] + [x.split(':')[0] + '.KWT' for x in row[2].split(',') if x != '-']}
        if part == 'RecV1' and row[3] == 'text':
            files = {}
            for n, x in enumerate(records):
                made = os.path.join(w, '%d.lean' % n); files[x] = made, True
                with lzma.open(os.path.join(DATA, 'texts', *x.split('.')) + '.lean.xz') as fh, open(made, 'wb') as to: shutil.copyfileobj(fh, to)
        elif part != 'RecV1':
            wrow = blocks(row, lab, pack); d = empty(int(k), deg, wrow[2] if wrow else '555555'); d['roots'] = {root: d['roots']['r']}; js = os.path.join(w, 'empty.json')
            with open(js, 'w') as fh: json.dump(d, fh)
            files = {module: one(pack, js, w)}
        else:
            ways = {r[0]: dict(x.split('=', 1) for x in r[1].split(' ')) for r in table('routes.tsv')}; js = None; said = ''; sys.path.insert(0, HERE + '/near/core'); import fast_build; lib = dict(library(w), **(fast_build.build(HERE + '/near/core', w, (8, 6, 4)) or {x: os.environ[x] for x in ('LINEAR',) if x in os.environ}))
            # first the way and the kernels of the table; the others only when the digits are not ours
            for way, setting in [(x, y) for x in row[3].split('/') for y in os.environ.get('LEAF_KERNELS') or {'H': 'HA'}.get(row[4], 'AH')]:
                v = os.path.join(w, way + setting); os.makedirs(v)
                try: j = record(lab, box, root, ways[way], setting, v, lib)
                except SystemExit as e: said = str(e); continue  # a way that is not that of this leaf can end without a record
                f = one(pack, j, v)
                if js is None or f[1]: js = j; files = {module: f}
                if f[1]: break
            if js is None: sys.exit(said)
            print('searched on the way %s with the kernels %s' % (way, setting) if files[module][1] else 'searched on every way of the table')
            for x, p in records.items():  # the other record files of this leaf come out of the same search
                if x not in files: files[x] = one(p, js, v)
        for name in sorted(files, key=lambda x: (x == module, x)):
            made, same = files[name]; to = os.path.join(out, *name.split('.')) + '.lean'; os.makedirs(os.path.dirname(to), exist_ok=True); shutil.copyfile(made, to)
            if not same: print('NOTE: the digits are not those of our text (another processor or another library version, see README.md): ' + name)
            print('wrote', to, os.path.getsize(to))
    finally:
        shutil.rmtree(w, ignore_errors=True)


if __name__ == '__main__':
    main()
