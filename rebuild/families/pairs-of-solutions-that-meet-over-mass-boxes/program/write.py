"""write.py MODULE OUT | all OUT [BEGINNING ..] | list FILE OUT | sums OUT [BEGINNING ..]     LANES=8 in the environment: eight processes      (see README.md)
Every text is held against its SHA-256 in data/new_sums.tsv.xz; end code 3: a text differs."""
import hashlib, lzma, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import blocks, boxes
BLOCKS = None


def library(folder):
    """fold.c, compiled for this run (or the library named in the variable FOLD)"""
    if os.environ.get('FOLD'): return os.environ['FOLD']
    cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if not cc: sys.exit('a C compiler is needed (cc, gcc or clang; name it in the variable CC)')
    p = os.path.join(folder, 'fold.so'); call = [cc, '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', p, os.path.join(HERE, 'fold.c'), '-lm']
    if subprocess.run(call[:1] + ['-march=native'] + call[1:], stderr=subprocess.DEVNULL).returncode: subprocess.run(call, check=True)       # -march only for speed
    return p


def published():
    with lzma.open(os.path.join(boxes.DATA, 'new_sums.tsv.xz'), 'rt') as f: return {a[0]: a[2] for a in (l.split() for l in f)}


def block(name):
    """data/blocks.xz: name, form, then E F or B with the members (step from file to file in the band's list : number in the file), then the pieces: a member again (its number) or l2 l3 i2 i3"""
    global BLOCKS
    if BLOCKS is None: BLOCKS = {l.split(' ', 1)[0]: l for l in boxes.read('blocks.xz').decode('ascii').split('\n')[:-1]}
    head, *parts = BLOCKS[name].split(';'); form = int(head.split()[1]); pairs = []; every = []
    for p in parts[:-1]:
        kind, *w = p.split(); L = []; module = None
        for x in w:
            if ':' in x: module, x = x.split(':'); module = boxes.TOP + module
            L.append((module, int(x)))
        pairs.append((kind, L)); every += L
    got = {}

    def member(m, k):
        if (m, k) not in got: got[m, k] = boxes.member(m, k)
        return got[m, k]
    pieces = []
    for x in parts[-1].split():
        if ',' in x: l2, l3, i2, i3 = map(int, x.split(',')); pieces.append((i2 << l2, 1 << l2, i3 << l3, 1 << l3))
        else: b = member(*every[int(x)]); pieces.append((b.m2, b.h2, b.m3, b.h3))
    t = blocks.text(name, form, pairs, pieces, member, boxes.certificate)
    with open(os.path.join(boxes.DATA, 'one_number.tsv')) as f:
        for l in f:
            m, a, b = l.rstrip('\n').split('\t')
            if m == name: assert t.count(a) == 1; t = t.replace(a, b)
    return t


def some(job):
    names, out, know = job; R = []
    for n in names:
        t = (block(n) if n.startswith(boxes.TOP + 'Blk') else boxes.text(n)).encode(); s = hashlib.sha256(t).hexdigest(); R.append((n, s, know[n] == s))
        if out:
            p = os.path.join(out, n + '.lean')
            with open(p + '.part', 'wb') as f: f.write(t)
            os.replace(p + '.part', p)
    return R


def main():
    if len(sys.argv) < 3 or (sys.argv[1] == 'list' and len(sys.argv) < 4): sys.exit(__doc__)
    what, out = sys.argv[1:3]; know = published()
    if what in ('all', 'sums'): names = [n for n in know if not sys.argv[3:] or n.startswith(tuple(sys.argv[3:]))]
    elif what == 'list':
        with open(out, encoding='utf-8') as f: names, out = f.read().split(), sys.argv[3]
    else: names = [what]
    unknown = sorted(set(names) - set(know))
    if unknown or not names: sys.exit('no such module: ' + ' '.join(unknown[:5]))
    os.makedirs(out, exist_ok=True); names = sorted(set(names)); lanes = int(os.environ.get('LANES', '1')); jobs = []; i = 0
    while i < len(names):
        k = 4 if names[i].startswith(boxes.TOP + 'Blk') else 32; c = names[i:i + k]
        if k == 32: g = boxes.split(c[0])[0]; c = [n for n in c if not n.startswith(boxes.TOP + 'Blk') and boxes.split(n)[0] == g]
        jobs.append((c, None if what == 'sums' else out, {n: know[n] for n in c})); i += len(c)
    with tempfile.TemporaryDirectory() as d:
        boxes.start(library(d))
        if lanes < 2 or len(jobs) < 2: R = [x for j in jobs for x in some(j)]
        else:
            import multiprocessing
            with multiprocessing.get_context('fork').Pool(min(lanes, len(jobs))) as pool: R = [x for r in pool.imap_unordered(some, jobs, 1) for x in r]
    if what == 'sums':
        with open(os.path.join(out, 'sums.tsv'), 'w') as f: f.writelines('%s\t%s\n' % (n, s) for n, s, _ in sorted(R))
    bad = [n for n, _, ok in R if not ok]; print(len(R), 'texts,', len(R) - len(bad), 'with the published sum')
    if bad or len(R) != len(names): print('OTHER TEXT:', *bad[:5]); sys.exit(3)


if __name__ == '__main__':
    main()
