#!/usr/bin/env python3
"""cells.py MODULE OUT       writes the two Lean texts of the ten cells that MODULE belongs to into the folder OUT
cells.py --list           prints the names of all modules, two a line (the file with the theorems, the file with the long numbers)
cells.py --sums [FAMILY.NUMBER ..]      writes nothing; prints module TAB SHA-256 of its text (all modules without a name)

data/<family>.jsonl.xz: one line a cell: "cell": [centre, half widths, a solution near the centre, a number that only the search used, degrees].
Ten cells in the order of the list make one module; the last module of a family can have fewer.  A cell whose certificate fails by the rounding of double precision is left out (its place in the numbering stays empty).
data/digits.tsv: family TAB one letter a module: on which kind of processor it was made, a = AMD with AVX-512, b = Intel with AVX-512, d = with AVX2 only.  kit/kit_fast/digits.c does every step whose last
digit depends on the processor in the order of that kind, data/fit.xz has the constant matrices of the fits, data/cubes.tsv.xz the third powers that were not rounded once."""
import hashlib, lzma, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
KIND = {'a': 'a', 'b': 'b', 'd': 'c'}      # the names of these kinds in digits.py
LETTERS = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'digits.tsv')) if not l.startswith('#'))
CUBES = dict(l.rstrip('\n').split('\t') for l in lzma.open(os.path.join(DATA, 'cubes.tsv.xz'), 'rt'))      # family TAB signs of every cell, see writer/nodes_e3f_v1.py
POLISHED = ('SV8U', 'SV9U')      # families whose solutions are improved with 80 bit residuals

def names(fam, n): return 'Gam2Sq1.SVC.%sB%04d' % (fam, n), 'Gam2Sq1.SVL.%sL%04d' % (fam, n)

def stop(words): print('cells.py: ' + words, file=sys.stderr); sys.exit(3)

def fast(tmp):      # the C programs (exact integers; steps in double precision in a fixed order): from the folder CELLS_FAST, or compiled now
    d = os.environ.get('CELLS_FAST')
    if d and all(os.path.exists(os.path.join(d, x)) for x in ('pk2k_v1.so', 'pk2k_v2.so', 'digits.so')): return d
    cc = next((c for c in ('cc', 'gcc', 'clang') if shutil.which(c)), None)
    if not cc: stop('a C compiler (cc, gcc or clang) is needed for the programs in program/kit/kit_fast, or a folder with the compiled ones in CELLS_FAST')
    for x in ('pk2k_v1', 'pk2k_v2'):
        if subprocess.run([cc, '-O3', '-shared', '-fPIC', '-o', os.path.join(tmp, x + '.so'), os.path.join(HERE, 'kit', 'kit_fast', x + '.c')]).returncode: stop('the C compiler %s cannot compile program/kit/kit_fast/%s.c' % (cc, x))
    K = os.path.join(HERE, 'kit', 'kit_fast'); so = os.path.join(tmp, 'digits.so'); c = [os.path.join(K, x) for x in ('digits.c',)]      # -ffp-contract=off keeps the order; -march=native changes the speed, not the digits
    for own in (['-march=native'], []):
        if subprocess.run([cc, '-O3', '-ffp-contract=off', *own, '-shared', '-fPIC', '-o', so, *c, '-lm'], stderr=subprocess.DEVNULL if own else None).returncode == 0: break
    else: stop('the C compiler %s cannot compile program/kit/kit_fast/digits.c' % cc)
    if subprocess.run([sys.executable, '-I', '-B', os.path.join(K, 'digits.py')], env=dict(os.environ, DIGITS=so)).returncode: sys.exit(3)
    return tmp

def write(fam, n):      # the two texts as bytes
    with tempfile.TemporaryDirectory(prefix='cells') as t:
        L = os.path.join(t, fam + '.jsonl'); src, work, out = (os.path.join(t, x) for x in ('src', 'work', 'out')); [os.mkdir(x) for x in (src, work, out)]
        with lzma.open(os.path.join(DATA, fam + '.jsonl.xz')) as f, open(L, 'wb') as g: shutil.copyfileobj(f, g)
        open(os.path.join(t, fam + '.cubes'), 'w').write(CUBES[fam])
        env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', CHART='F', CELLS_KIT=os.path.join(HERE, 'kit'), CELLS_FAST=fast(t), KIND=KIND[LETTERS[fam][n]]); env['DIGITS'] = os.path.join(env['CELLS_FAST'], 'digits.so')
        W = os.path.join(HERE, 'writer'); py = [sys.executable, '-I', '-B']
        subprocess.run(py + [os.path.join(W, 'emit_sv_v2.py' if fam in POLISHED else 'emit_sv_v1.py'), L, fam, '10', src, work, str(n), str(len(LETTERS[fam]))], check=True, env=env, stdout=subprocess.DEVNULL)
        subprocess.run(py + [os.path.join(W, 'light_sv_v1.py'), os.path.join(src, 'SVC', '%sB%04d.lean' % (fam, n)), out, 'SV'], check=True, env=env, stdout=subprocess.DEVNULL)
        return [open(os.path.join(out, m.replace('.', '/') + '.lean'), 'rb').read() for m in names(fam, n)]

def main(a):
    if a == ['--list']: [print('\t'.join(names(f, n))) for f in LETTERS for n in range(len(LETTERS[f]))]; return
    if a and a[0] == '--sums':
        for x in a[1:] or ['%s.%d' % (f, n) for f in LETTERS for n in range(len(LETTERS[f]))]:
            f, n = x.split('.')[:2]; [print(m + '\t' + hashlib.sha256(b).hexdigest(), flush=True) for m, b in zip(names(f, int(n)), write(f, int(n)))]
        return
    if len(a) < 2: sys.exit(__doc__)
    m = re.fullmatch(r'Gam2Sq1\.SV[CL]\.(SV[0-9D][A-Z])[BL]([0-9]{4})', a[0])
    if not m or m[1] not in LETTERS or int(m[2]) >= len(LETTERS[m[1]]): sys.exit('no such module here: ' + a[0])
    for x, b in zip(names(m[1], int(m[2])), write(m[1], int(m[2]))):
        p = os.path.join(a[1], x.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid())); open(q, 'wb').write(b); os.replace(q, p); print(p)
main(sys.argv[1:])
