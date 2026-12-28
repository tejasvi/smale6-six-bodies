"""make_cells.py DATA MODULE OUT, or make_cells.py DATA @NAMES OUT: writes the Lean text of MmInt1.EndData_<tag> to OUT/MmInt1/.

DATA/cells.tsv   tag TAB form TAB box TAB root TAB m1c TAB m2c TAB hq TAB Tc TAB dT      one line a file; the numbers over 2^30 (end_cell.py says what they are)
DATA/boxes.tsv   box TAB root TAB m1 TAB m2 TAB u2 (two numbers) TAB u3 (two numbers) TAB twelve labels      the point at T = 0 from which the solutions start
NAMES is a file with one module a line; LANES=<n> cells at a time (else one a processor). A text that stands in OUT is left alone.
NEWTON_LIB names the compiled newton.c. With another numpy than 2.5 or without AVX2 it says so and ends with code 3."""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def versions():
    """the last digits of the first steps hang on numpy and on the kernels for AVX2: without them another text would come out, so nothing is written"""
    import numerics
    np = numerics.np
    missing = [] if np.__version__.startswith('2.5.') else ['numpy 2.5 (this is %s)' % np.__version__]
    if not missing and not np._core._multiarray_umath.__cpu_features__.get('AVX2'):
        missing.append('a processor with AVX2')
    if missing:
        print('nothing is written: the published last digits need ' + ' and '.join(missing), file=sys.stderr)
        sys.exit(3)


def job(a):
    import end_cell as E
    tag, form, box, root, n, b, out = a
    t = E.text(tag, form, box, root, b[4], (b[2], b[3]), E.Cell(b[0], b[1], *n))
    f = os.path.join(out, 'MmInt1', 'EndData_%s.lean' % tag)
    part = '%s.part%d' % (f, os.getpid())
    with open(part, 'w', encoding='utf-8') as g:
        g.write(t)
    os.replace(part, f)


def main():
    data, what, out = sys.argv[1:4]
    names = [what]
    if what.startswith('@'):
        with open(what[1:], encoding='utf-8') as f:
            names = [l.split()[0] for l in f if l.strip()]
    P = 'MmInt1.EndData_'
    os.makedirs(os.path.join(out, 'MmInt1'), exist_ok=True)
    want = {n[len(P):] for n in names if n.startswith(P)}
    want = {t for t in want if not os.path.exists(os.path.join(out, 'MmInt1', 'EndData_%s.lean' % t))}
    boxes = {}
    with open(os.path.join(data, 'boxes.tsv'), encoding='utf-8') as f:
        for l in f:
            q = l.rstrip('\n').split('\t')
            boxes[(q[0], q[1])] = (int(q[2]), int(q[3]), q[4].split(), q[5].split(), [int(x) for x in q[6].split()])
    jobs = []
    with open(os.path.join(data, 'cells.tsv'), encoding='utf-8') as f:
        for l in f:
            q = l.rstrip('\n').split('\t')
            if q[0] in want:
                jobs.append((q[0], q[1], q[2], q[3], [int(x) for x in q[4:9]], boxes[(q[2], q[3])], out))
    if len(jobs) < len(want):
        raise SystemExit('no module of this folder: ' + ' '.join(sorted(want - {j[0] for j in jobs})[:5]))
    if jobs:
        versions()
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or (os.cpu_count() or 1))
    if lanes <= 1:
        for j in jobs:
            job(j)
    else:
        from multiprocessing import Pool
        with Pool(lanes) as p:
            for _ in p.imap_unordered(job, jobs, chunksize=1):
                pass


if __name__ == '__main__':
    main()
