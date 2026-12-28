"""write.py MODULE OUT | all OUT [BEGINNING ..] | list FILE OUT | sums OUT      (see README.md)
Writes the joining files UG.., UI.., UT.. and UinfPTopN4 from the trees in data/ and holds every text against its SHA-256 in data/new_sums.tsv.xz; end code 3: a text differs."""
import hashlib, lzma, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import joins
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')


def packs(line, slab):
    """5aab 5b 7-9 -> UK000_00005aab, UK000_00005b, UK000_00007, UK000_00008, UK000_00009; a line with '-' alone: none"""
    out = []
    for x in line.split() if line != '-' else ():
        a, _, b = x.partition('-'); n = a.rstrip('ab'); s = a[len(n):]
        out += ['UK%s_%05d%s' % (slab, k, s) for k in range(int(n), int(b or n) + 1)]
    return out


def slab_data(slab):
    with lzma.open(os.path.join(DATA, slab + '.xz'), 'rt') as f:
        first, units, numbers, lists = f.read()[:-1].split('\n\n')
    limits, tree = first.split('\n')
    return dict(limits=tuple(map(int, limits.split())), tree=tree, units=units.split('\n'), numbers=numbers.split('\n'), packs=[packs(x, slab) for x in lists.split('\n')])


def first_box():
    with open(os.path.join(DATA, 'first.txt')) as f:
        line, box = f.read().split('\n')[:2]
    return line, tuple(map(int, box.split()))


def published():
    with lzma.open(os.path.join(DATA, 'new_sums.tsv.xz'), 'rt') as f:
        return {a[0]: a[2] for a in (l.split() for l in f)}


def files(job):
    """the wanted files of one slab, or the last file; answers with the sums of the texts"""
    slab, wanted, out = job; line, box = first_box(); sums = []; know = published()
    if slab: texts = joins.slab_files(slab, joins.Tree(line, box).box[slab], slab_data(slab), wanted)
    else: texts = [joins.last_file(line, box)]
    for name, text in texts:
        b = text.encode(); s = hashlib.sha256(b).hexdigest(); sums.append((name, s, know.get(name) == s))
        if out:
            with open(os.path.join(out, name + '.lean'), 'wb') as f: f.write(b)
    return sums


def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    what, out = sys.argv[1:3]; every = published()
    if what in ('all', 'sums'): names = [n for n in every if not sys.argv[3:] or n.startswith(tuple(sys.argv[3:]))]
    elif what == 'list':
        with open(out, encoding='utf-8') as f: names, out = f.read().split(), sys.argv[3]
    else: names = [what]
    unknown = sorted(set(names) - set(every))
    if unknown or not names: sys.exit('no such module: ' + ' '.join(unknown[:5]))
    os.makedirs(out, exist_ok=True); by = {}
    for n in names: by.setdefault(n[2:5] if n[:2] in ('UG', 'UT', 'UI') else '', set()).add(n)
    jobs = [(s, by[s], None if what == 'sums' else out) for s in sorted(by)]; lanes = min(int(os.environ.get('LANES', '1')), len(jobs))
    if lanes > 1:
        import multiprocessing
        with multiprocessing.get_context('fork').Pool(lanes) as pool: R = [x for r in pool.imap(files, jobs, 1) for x in r]
    else: R = [x for j in jobs for x in files(j)]
    if what == 'sums':
        with open(os.path.join(out, 'sums.tsv'), 'w') as f: f.writelines('%s\t%s\n' % (n, s) for n, s, _ in sorted(R))
    bad = [n for n, _, ok in R if not ok]; print(len(R), 'files written,', len(R) - len(bad), 'with the published sum')
    if bad or len(R) != len(set(names)): print('OTHER TEXT:', *bad[:5]); sys.exit(3)


if __name__ == '__main__':
    main()
