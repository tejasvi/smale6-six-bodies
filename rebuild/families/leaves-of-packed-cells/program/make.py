"""make.py MODULE [MODULE ..] OUT : writes the Lean text of sheet files  HpH2R.<cell>.S<k>  to OUT/HpH2R/<cell>/S<k>.lean
make.py --all CELL OUT          : all sheet files of one cell (much faster for each file than one by one)

data/<cell>.tab.zst holds the table of a cell, a text: the first line is a head (JSON), then comes one line of hexadecimal digits for each kind of entry, a
stream of small numbers with seven bits in a byte. The head names for every file: its number, how many leaves, which form of the text, the processor setting, and how long its piece of every
stream is. table.py and leaves.py say what the entries are; core.py computes everything that is not kept.

The last digits of the numbers are those that numpy gives with one of two sets of kernels of its matrix library: "a" (for processors with AVX-512) or "d"
(AVX2). Where numpy and such a processor are there, this program starts itself once for each setting that is needed; else, or with WAY=plain in the
environment, plain.py takes every step by itself, with the same digits on every machine (Python 3.13 or newer), about twice as slow. The first two leaves
of every file are computed both ways; if a numpy gives other digits, the program says so and goes on without it."""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SETTING = {'a': {'OPENBLAS_CORETYPE': 'SkylakeX'}, 'd': {'OPENBLAS_CORETYPE': 'Haswell', 'NPY_DISABLE_CPU_FEATURES': 'X86_V4 AVX512_ICL AVX512_SPR'}}


def load(cell):
    b = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(HERE, '..', 'data', cell + '.tab.zst')], stdout=subprocess.PIPE, check=True).stdout.split(b'\n')
    head = json.loads(b[0]); return head, {k: bytes.fromhex(b[1 + i].decode()) for i, k in enumerate(head['streams'])}


def fast(setting):                   # can numpy give the digits of this setting here?
    try:
        import numpy
        have = numpy._core._multiarray_umath.__cpu_features__
        return bool(have.get('FMA3') and have.get('AVX2') and (setting == 'd' or have.get('AVX512F') and have.get('AVX512_SKX')))
    except Exception: return False


def write(cell, numbers, out, setting, way):
    sys.path.insert(0, HERE)
    import streams
    head, S = load(cell); at = {k: 0 for k in head['streams']}; todo = []
    for f in head['files']:                      # [number, leaves, form, setting, lengths of the pieces]
        piece = {}
        for k, m in zip(head['streams'], f[4]): piece[k] = S[k][at[k]:at[k] + m]; at[k] += m
        if f[3] == setting and (numbers is None or f[0] in numbers): todo.append((f[0], f[1], f[2], piece))
    os.makedirs(os.path.join(out, 'HpH2R', cell), exist_ok=True)
    for i in range(0, len(todo), 16):
        some = todo[i:i + 16]; leaves = None
        if way == 'fast':
            import plain, table
            leaves = table.decode([(t[1], streams.In(t[3])) for t in some])
            for t, L in zip(some, leaves):       # two leaves of every file the plain way as well: another numpy may give other last digits
                box, rec = streams.read(t[1], streams.In(t[3]))
                if [list(f) for f in plain.follow(rec[:2], box[:2], setting == 'a')] != [list(f) for f in L[:2]]: way = 'plain'
            if way == 'plain': leaves = None; print('the matrix library of this numpy gives other last digits: going on without it', file=sys.stderr)
        if leaves is None:
            import plain
            leaves = (plain.follow(r, b, setting == 'a') for b, r in (streams.read(t[1], streams.In(t[3])) for t in some))
        for (k, n, form, _), L in zip(some, leaves):
            neg, imports, proof = head['forms'][form]; name = 'HpH2R.%s.S%d' % (cell, k)
            with open(os.path.join(out, 'HpH2R', cell, 'S%d.lean' % k), 'w') as o: o.write(streams.text(name, [streams.pack(f) for f in L], neg, imports, proof))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] == '--as': write(a[2], None if a[3] == '-' else set(map(int, a[3].split(','))), a[4], a[1], 'fast'); sys.exit(0)
    if len(a) < 2: sys.exit(__doc__)
    want = {}
    if a[0] == '--all': want[a[1]] = None
    else:
        for m in a[:-1]:
            p = m.split('.')
            if len(p) != 3 or p[0] != 'HpH2R' or not p[2].startswith('S'): sys.exit('not a sheet file of this family: ' + m)
            want.setdefault(p[1], set()).add(int(p[2][1:]))
    for cell, numbers in want.items():
        head, _ = load(cell); have = {f[0]: f[3] for f in head['files']}
        for k in numbers or ():
            if k not in have: sys.exit('no such file in the table: HpH2R.%s.S%d' % (cell, k))
        for s in sorted({v for k, v in have.items() if numbers is None or k in numbers}):
            if os.environ.get('WAY') == 'plain' or not fast(s): write(cell, numbers, a[-1], s, 'plain'); continue
            env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', **SETTING[s])
            r = subprocess.run([sys.executable, os.path.abspath(__file__), '--as', s, cell, '-' if numbers is None else ','.join(map(str, sorted(numbers))), a[-1]], env=env)
            if r.returncode: sys.exit(r.returncode)
