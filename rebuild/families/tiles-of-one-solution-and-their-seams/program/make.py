"""make.py MODULE OUT, or make.py --many NAMES OUT: the Lean text of one module, or of every module named in a file, at OUT/<its path>.lean

C143HRA1.<run>.B.. and .U..         tiles of a run (tiles.py)
C143HRA1.SeamW.<run>.U.. and P..G   tiles of the second chart joined to pieces (seams.py)
C143HRA1.AgreeW, AgreeBW, BorderW, BorderBW, CovW   small files on two neighbouring pieces: stored as they are (data/other_files.xz)
C143HRLO1H1.<run>.M.., S.., T..     tiles of a run of the first chart (tiles.py)
G7H4TSeam.<run>.U.., P..G, P..G.C..   these tiles and the tiles B.. joined to pieces (joins.py)

The numbers come out of a C program (tiles.c, compiled at the first call); LANES = how many processes a list gets (default: one a processor).
End code 3: the files are written, but this machine gives other last digits than the published texts have."""
import lzma, multiprocessing, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import joins, numbers_c, seams, tiles
from settings import DATA, RUNS


def text(module):
    """the text of a module, None if its kind is stored"""
    a = module.split('.')
    if len(a) == 3 and a[1] in RUNS and (a[0] == 'C143HRLO1H1' and a[2][0] in 'MST' or a[0] == 'C143HRA1' and a[2][0] in 'BU'):
        return tiles.text(a[1], a[2], a[0] == 'C143HRLO1H1')
    if len(a) in (3, 4) and a[0] == 'G7H4TSeam' and a[1] in RUNS and a[2][0] in 'UP':
        return joins.text(a[1], '.'.join(a[2:]))
    if len(a) == 4 and a[1] == 'SeamW' and a[2] in RUNS:
        return seams.text(a[2], a[3])


def put(module, s, out):
    p = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    part = '%s.part%d' % (p, os.getpid())
    with open(part, 'w', encoding='utf-8') as f:
        f.write(s)
    os.replace(part, p)


def run_of(module):
    a = module.split('.')
    return a[2] if a[1] == 'SeamW' else a[1]


def work(job):
    """files of one run"""
    names, out = job
    global LAST
    if LAST != run_of(names[0]):                        # the tables of one run at a time
        for m in (tiles, seams, joins):
            m.CACHE.clear()
        joins.WIDE.clear()
        LAST = run_of(names[0])
    for m in names:
        put(m, text(m), out)


LAST = None


def stored(names, out):
    left = set(names)
    with lzma.open(os.path.join(DATA, 'other_files.xz'), 'rt', encoding='utf-8') as f:
        for part in f.read().split('\n#### '):
            m, s = part.split('\n', 1)
            if m in left:
                put(m, s, out)
                left.remove(m)
    if left:
        sys.exit('not modules of this folder: ' + ' '.join(sorted(left)[:5]))


def main():
    out = sys.argv[-1]
    if sys.argv[1] != '--many':
        s = text(sys.argv[1])
        return stored([sys.argv[1]], out) if s is None else put(sys.argv[1], s, out)
    with open(sys.argv[2]) as f:
        names = f.read().split()
    known = [m for m in names if len(m.split('.')) > 2 and run_of(m) in RUNS and m.split('.')[1] not in ('AgreeW', 'AgreeBW', 'BorderW', 'BorderBW', 'CovW')]
    rest = set(names) - set(known)
    if rest:
        stored(rest, out)
    runs = {}
    for m in known:
        runs.setdefault(run_of(m), []).append(m)
    lanes = int(os.environ.get('LANES') or len(os.sched_getaffinity(0)))
    jobs = [(sorted(L)[i:i + n], out) for L in runs.values() for n in [max(8, min(200, len(L) // lanes + 1))] for i in range(0, len(L), n)]
    with multiprocessing.get_context('fork').Pool(min(lanes, len(jobs) or 1)) as pool:
        for _ in pool.imap_unordered(work, jobs):
            pass


if __name__ == '__main__':
    main()
    sys.exit(0 if numbers_c.as_known() else 3)
