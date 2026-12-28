"""make_many.py CELLS NAMES OUT [LANES]      the Lean texts of all modules that stand in the file NAMES, one name a line, written by the functions of texts.py; make_many.sh calls it
The names are divided into parts, each part out of one pack of texts, and LANES processes take the parts. End code 1 when a name is not in this folder (all others are written),
or when a text has another sum than in data/SUMS.tsv.zst."""
import multiprocessing, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import texts

ROWS = {}


def part(a):
    """the texts of one part: gives the names with another sum and all names that were written"""
    program, out, names = a
    texts.lines = lambda table: (ROWS[table][m] for m in names)   # so the functions of texts.py see these modules only
    bad, written = [], []
    for job in texts.pieces(program, out, ''):
        _, b, w = texts.work(job)
        bad += b
        written += [m for m, _ in w]
    return bad, written


def main():
    program, names, out = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count() or 1
    with open(names, encoding='utf-8') as f:
        wanted = {l.split()[0] for l in f if l.strip()}
    os.makedirs(out, exist_ok=True)
    for table in ('where.tsv.zst', 'SUMS.tsv.zst'):
        ROWS[table] = {r[0]: r for r in texts.lines(table) if r[0] in wanted}
    packs = {}
    for m, r in ROWS['where.tsv.zst'].items():
        packs.setdefault(r[1], []).append(m)
    size = max(8, min(400, len(wanted) // (4 * lanes)))
    parts = [(program, out, p[i:i + size]) for p in packs.values() for i in range(0, len(p), size)]
    bad, written = [], set()
    if parts:
        with multiprocessing.get_context('fork').Pool(min(lanes, len(parts))) as x:
            for b, w in x.imap_unordered(part, parts):
                bad += b
                written.update(w)
    print('%d of %d texts written' % (len(written), len(wanted)))
    missing = sorted(wanted - written)
    if bad:
        print('another sum than in the list: %d, for instance %s' % (len(bad), ' '.join(sorted(bad)[:3])), file=sys.stderr)
    if missing:
        print('names that are not in this folder: %d, for instance %s' % (len(missing), ' '.join(missing[:3])), file=sys.stderr)
    sys.exit(1 if bad or missing else 0)


if __name__ == '__main__':
    main()
