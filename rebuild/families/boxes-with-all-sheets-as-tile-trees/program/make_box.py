"""Writes the Lean texts of one box of the family HXLC:   python3 make_box.py MODULE OUT [PROCESSES]

MODULE is HXLC_<box>_S<number> (certificates of the tiles) or HXLC_<box>_Tree (the trees over the tiles).
All files of the box are written to OUT; if the text of MODULE stands there already, nothing is done.
A line of data/boxes.tsv holds: name | x2 from | x2 to | x3 from | x3 to | greatest depth | greatest number of tiles of a sheet |
tiles in a file | form of the tree file (1 or 2) | kernel of the linear algebra library | roots whose sheets are left out."""
import os, sys, json, tempfile, gzip, pathlib, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = os.path.join(os.path.dirname(HERE), 'data', 'boxes.tsv')
KERNELS = {'zen4': {'OPENBLAS_CORETYPE': 'SkylakeX', 'OPENBLAS_L2_SIZE': '1024'}, 'avx2': {'OPENBLAS_CORETYPE': 'Haswell', 'OPENBLAS_L2_SIZE': '512'}}


NEEDS = {'zen4': ('avx512f', 'avx512bw', 'avx512dq', 'avx512vl'), 'avx2': ('avx2', 'fma')}


def abilities():
    """What the processor can do, in the words of Linux; None where that is not known."""
    if os.path.exists('/proc/cpuinfo'):
        with open('/proc/cpuinfo') as f:
            for l in f:
                if l.startswith('flags'):
                    return set(l.split(':', 1)[1].split())
    return None


def setting(kernel):
    """The setting of the linear algebra library for a kernel. A processor that cannot run it would stop at its first step; there the library chooses by itself."""
    have = abilities()
    return KERNELS[kernel] if have is not None and have.issuperset(NEEDS[kernel]) else {}


def missing(kernel):
    """What this system lacks for the published last digits, in words; empty when nothing is known to be missing."""
    words = []
    have = abilities()
    if have is None:
        words.append('it is not known what the processor can do')
    elif not have.issuperset(NEEDS[kernel]):
        words.append('the processor has no ' + [n for n in NEEDS[kernel] if n not in have][0])
    if abs(17 + 27j).hex() != '0x1.fe7f6f939a553p+4':
        words.append('the C library ends the absolute value of a complex number on another digit, and same_digits_v2.c does not lie in front of it')
    import numpy
    if numpy.__version__ != '2.5.3':
        words.append('numpy is %s and not 2.5.3' % numpy.__version__)
    return '; '.join(words)


def end(kernel):
    words = missing(kernel)
    if words:
        print('other last digits than the published sums: ' + words, file=sys.stderr)
        sys.exit(3)


def line_of(name):
    with open(TABLE) as f:
        for l in f:
            if l.startswith(name + '\t'):
                return l.rstrip('\n').split('\t')
    raise SystemExit('no such box in the table: ' + name)


def sheets_of(box, depth, budget, left_out):
    """One piece of work for every sheet over the box: its root at the centre, the box, the limits of its tree."""
    from fractions import Fraction
    import numpy as np
    import fast_exact_tile_v1 as FET
    import gen_cell_hxl_v2 as V2
    a2, b2, a3, b3 = (Fraction(v) for v in box)
    roots = np.asarray(V2.get_cell_368_roots(a2, b2, a3, b3))
    sheets = FET.build_sheets_np(roots, a2, b2, a3, b3)
    for g in left_out:
        z = np.array([complex(c[0], c[1]) for c in g])
        m = np.conj(z[[0, 1, 3, 2, 5, 4, 6]])
        near = [i for i, s in enumerate(sheets) if float(np.max(np.abs(s[3] - z))) < 1e-6 or (bool(s[2]) and float(np.max(np.abs(s[3] - m))) < 1e-6)]
        if near:
            del sheets[near[0]]
    return [(i, s[1], s[2], s[3], a2, b2, a3, b3, depth, budget) for i, s in enumerate(sheets)]


def trees(box, depth, budget, left_out, processes):
    """Trees of all sheets over the box (single sheets, paired sheets) and the roots of the sheets that got none."""
    import multiprocessing as mp
    import gen_cell_hxl_v1 as V1
    work = sheets_of(box, depth, budget, left_out)
    if processes > 1:
        with mp.get_context('fork').Pool(processes) as pool:
            res = pool.map(V1._sheet_worker, work, chunksize=1)
    else:
        res = [V1._sheet_worker(w) for w in work]
    bad = [[[round(float(v.real), 7), round(float(v.imag), 7)] for v in work[r[0]][3]] for r in res if r[3] is None]
    return [r[3] for r in res if r[3] is not None and not r[2]], [r[3] for r in res if r[3] is not None and r[2]], bad


def write(name, box, reg, sym, per_file, form, out):
    """The texts of the box: certificates of the tiles, per_file in each file, and the tree file."""
    import gen_cell_hxl_v1 as V1
    os.makedirs(out, exist_ok=True)
    tmp = pathlib.Path(tempfile.mkdtemp(prefix='box_', dir=out))
    try:
        if form == 2:
            with gzip.open(tmp / ('HXLC_%s_trees.json.gz' % name), 'wt', compresslevel=1) as f:
                json.dump(dict(box=box, reg=reg, sym=sym), f, default=int)
        V1.emit_faceA_shards_r3('HXLC_' + name, box, reg, sym, tmp, tiles_per_shard=per_file)
        if form == 2:
            import reemit_tree_hxl_v2 as T2
            sys.argv = ['tree', str(tmp), name, str(per_file), '16']
            stdout, sys.stdout = sys.stdout, open(os.devnull, 'w')
            try:
                T2.main()
            finally:
                sys.stdout = stdout
        for p in sorted(tmp.glob('*.lean')):
            os.replace(p, os.path.join(out, p.name))
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def make(name, box, depth, budget, per_file, form, left_out, out, processes):
    reg, sym, bad = trees(box, depth, budget, left_out, processes)
    if bad:
        raise SystemExit('%d sheets without a tree' % len(bad))
    write(name, box, reg, sym, per_file, form, out)
    return sum(t['n_tiles'] for t in reg + sym)


def main():
    module, out = sys.argv[1:3]
    processes = int(sys.argv[3]) if len(sys.argv) > 3 else min(8, os.cpu_count() or 1)
    if not module.startswith('HXLC_') or os.path.exists(os.path.join(out, module + '.lean')):
        return
    l = line_of(module[5:].rsplit('_', 1)[0])
    os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', **setting(l[9]))
    sys.path.insert(0, HERE)
    make(l[0], l[1:5], int(l[5]), int(l[6]), int(l[7]), int(l[8]), json.loads(l[10]) if l[10] else [], out, processes)
    if not os.path.exists(os.path.join(out, module + '.lean')):
        raise SystemExit('the box has no file ' + module)
    end(l[9])


if __name__ == '__main__':
    main()
