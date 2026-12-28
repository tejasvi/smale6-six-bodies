#!/usr/bin/env python3
"""make_leaf.py MODULE OUT: Lean texts of one leaf with own boxes, to OUT/<path>.lean. Two ways, the tables say which one a leaf takes.
A. FROM THE START POINTS (data/leaves.tsv.gz has a row for the leaf); all files of the leaf come out:
1. make_records.py makes the records of the start box anew (start points and halvings stand in data/records.xz);
2. prepare_<a, b or c>.py turns the records into one file of whole numbers: the tube of the shared unknown, the hulls, the order of the tests;
3. the writer writes the Lean files. One writer, four switches, each gives back what an earlier edition wrote: the number in the first comment (HEAD_WORD), a word in it, one line of the base files,
   the old name of a low box (LOWNAME). Where an earlier edition held the solutions of the last chart apart in another way, that edition itself (write_08.py) is used;
4. cut_sides.py cuts a long file of side checks into parts, where our file was cut.
data/leaves.tsv.gz, one row a leaf, TAB: leaf | start box | preparation (a, b, c) | number of the writer's edition (08 = write_08.py) | edition of the cut (0 = whole) |
processor kind of the machine that wrote it (1 = with AVX-512, 0 = without; it matters for fitted numbers of some files only).
B. OUT OF TABLES (data/tables.index.tsv.xz has rows for the leaf): the records of these leaves were not kept, or their boxes are oblique. leaf_code.py computes every tube from its box and its zero at the centre,
corrects the last digits by the stored small numbers and puts it into its line; the files of the block that holds MODULE come out (at most 24).
Every text is held against the published SHA-256 (data/sums.tsv.xz, first 16 digits). Exit code 3: texts were written, but some with other last digits."""
import gzip, hashlib, lzma, os, re, subprocess, sys, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data')
OLD = dict(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')


def helpers(tmp):
    """the two C helpers out of their assembler texts"""
    if os.environ.get('TUBE_HELPERS'): return os.environ['TUBE_HELPERS']
    for so, s in (('libnpgng_v1.so', 'npg_ngfast_v1.s'), ('libptmc1cf_v2.so', 'ptmc1_cfast_v2.s')):
        subprocess.run([os.environ.get('CC', 'gcc'), '-shared', '-o', os.path.join(tmp, so), os.path.join(HERE, s), '-lm'], check=True)
    return tmp


def published(leaf):
    """module -> first 16 digits of the SHA-256 of our text, for the files of one leaf"""
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: return dict(l.split() for l in f if leaf in l)


def avx512():
    try: return ' avx512f ' in open('/proc/cpuinfo').read()
    except OSError: return True


def from_tables(leaf, module, out, tmp):
    """way B: the block with the module, or None when the leaf has no table"""
    rows = [l.rstrip('\n').split('\t') for l in lzma.open(os.path.join(DATA, 'tables.index.tsv.xz'), 'rt') if l.startswith(leaf + '\t')]
    if not rows: return None
    rel = module.replace(leaf, '*'); rows = [r for r in rows if rel in r[5].split(' ')]
    if not rows: sys.exit('%s: the leaf %s has no such file' % (module, leaf))
    for var, src in (('TUBE_NUMBERS', 'tube_numbers'), ('SMALL_NUMBERS', 'small_numbers')):
        if not os.environ.get(var):
            os.environ[var] = os.path.join(tmp, src + '.so'); subprocess.run([os.environ.get('CC', 'gcc'), '-O2', '-ffp-contract=off', '-fno-fast-math', '-shared', '-fPIC', '-o', os.environ[var], os.path.join(HERE, src + '.c')], check=True)
    sys.path.insert(0, HERE); import leaf_code
    at = list(map(int, rows[0][1:5]))
    with open(os.path.join(DATA, 'tables_text.xz'), 'rb') as f: f.seek(at[0]); stored = lzma.decompress(f.read(at[1]))
    with open(os.path.join(DATA, 'tables_numbers.gz'), 'rb') as f: f.seek(at[2]); numbers = bytes.fromhex(gzip.decompress(f.read(at[3])).decode())
    texts = {k.replace('*', leaf): v for k, v in leaf_code.read_leaf(leaf, stored, numbers).items()}; sums = published(leaf); other = []
    for name, text in sorted(texts.items()):
        q = os.path.join(out, name.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(q), exist_ok=True); b = text.encode()
        with open(q, 'wb') as o: o.write(b)
        if hashlib.sha256(b).hexdigest()[:16] != sums.get(name): other.append(name)
    return len(texts), other


def call(args, env, log):
    p = subprocess.run([sys.executable, '-B'] + args, env=env, capture_output=True, text=True); log.append((p.stdout + p.stderr).strip()); return p.returncode


def main():
    module, out = sys.argv[1:3]; m = re.search(r'(?:PM|MP)m[rf]B[0-9ox]+r\d+', module)
    if not m: sys.exit('no leaf with own boxes: ' + module)
    leaf = m.group(0); row = next((l.rstrip('\n').split('\t') for l in gzip.open(os.path.join(DATA, 'leaves.tsv.gz'), 'rt') if l.startswith(leaf + '\t')), None)
    if row is None:
        with tempfile.TemporaryDirectory() as tmp: r = from_tables(leaf, module, out, tmp)
        if r is None: sys.exit('no row and no table for ' + leaf)
        if r[1]: print('%s: %d texts out of tables, %d of them with OTHER BYTES than the published ones: %s' % (leaf, r[0], len(r[1]), ' '.join(r[1]))); sys.exit(3)
        print('%s: %d texts out of tables, all with the published SHA-256' % (leaf, r[0])); return
    _, box, prepare, word, cut, made_with = row[:6]; n = os.environ.get('PROCESSES', '4'); log = []; prog = lambda f: os.path.join(HERE, f); writer = 'write_08.py' if word == '08' else 'write_texts.py'
    with tempfile.TemporaryDirectory() as tmp:
        texts = os.path.join(tmp, 'out'); env = dict(os.environ, TUBE_HELPERS=helpers(tmp), OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', PREP_NP='1', OBL='0',
            PAIR_TABLES=os.path.join(DATA, 'pairs'), NKW_SRC=texts, HEAD_WORD='emit_mrnb_v%s.py' % word.lstrip('0'), **({} if leaf[2:4] == 'mf' else {'LOWNAME': '0'}))
        code = call([prog('make_records.py'), leaf, tmp, n], env, log)
        if code == 3: print(log[-1]); sys.exit(3)   # a processor without AVX-512, and the leaf needs it
        if code: sys.exit(log[-1])
        if made_with == '0': env.update(OLD)
        f = os.path.join(tmp, 'numbers.json.gz')
        call([prog('prepare_%s.py' % prepare), os.path.join(tmp, box), f], env, log)   # its exit code 4 means: the last chart is still to be held apart, the writer does that
        if not os.path.exists(f) or call([prog(writer), f, texts], env, log): sys.exit('\n'.join(log)[-3000:])
        if cut != '0' and call([prog('cut_sides.py'), texts, leaf], dict(env, CUT=cut), log): sys.exit(log[-1][-1000:])
        sums = published(leaf); other = []
        for module_, sum_ in sorted(sums.items()):
            f = os.path.join(texts, module_.replace('.', '/') + '.lean'); q = os.path.join(out, module_.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(q), exist_ok=True)
            if not os.path.exists(f): sys.exit('%s was not written' % module_)
            with open(f, 'rb') as t: same = hashlib.sha256(t.read()).hexdigest()[:16] == sum_
            if not same: other.append(module_)
            shutil.move(f, q)
    if module not in sums: sys.exit('%s: the leaf %s has %d texts, but not this one' % (module, leaf, len(sums)))
    if other:
        print('%s: %d texts, %d of them with OTHER LAST DIGITS than the published ones: %s' % (leaf, len(sums), len(other), ' '.join(other)))
        print('Needed for the same digits: numpy 2.5.3 with its own OpenBLAS, python-flint 0.9.0, and for most leaves a processor with AVX-512 (this one: %s). The statements are the same, and Lean tests the numbers by itself.' % ('yes' if avx512() else 'no'))
        sys.exit(3)
    print('%s: %d texts, all with the published SHA-256' % (leaf, len(sums)))


if __name__ == '__main__':
    main()
