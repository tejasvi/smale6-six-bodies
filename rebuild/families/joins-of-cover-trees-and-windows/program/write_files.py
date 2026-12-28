"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = @LIST: the modules of the file LIST, one a line; all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum; the end code is 3 when one differs.
data/trees.tsv: tree; place and bytes in codes.xz; number of its certificate files; pieces a file (0: see plans.json); the first boxes, each as number of the piece:mask:ends of the intervals;
the cells, each as name:number of its pieces (only where the pieces are called c<cell>_k<n>).
data/codes.xz: one xz stream a tree: the codes of the pieces 0, 1, .., one after the other: byte 128 + digit, 144 x, 145 y, 146 r, 147 end of the piece.
data/rows.xz: the files, in blocks of trees, one xz stream a block; data/blocks.tsv: first tree, place, bytes and size of the texts of each block. A row is a line: file; tree; kind; sum; lines of the first comment; then
  kind J (joining theorems): number of the form; the first pieces; the pieces where it stops, because another file has them; or, in place of both, stretches of pieces as from-to; for a window the number of its lines
  kind P (windows): number of the imports; the windows, each as [number of the box left over, number of the window's lines, pieces of its certificate files, forms, codes]
  kind F (closing file): number of the form; for each box left over the number of its window's lines
data/plans.json: for some trees which certificate file holds which pieces (12-23,30). data/forms.json: the running texts."""
import bisect, hashlib, json, lzma, os, sys
from multiprocessing import get_context
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C, joins as J
LETTER = bytes.maketrans(bytes(range(128, 148)), b'0123456789abcdefxyr\n'); D = H + '/data/'
T = {}; FORMS = json.load(open(D + 'forms.json')); PLANS = json.load(open(D + 'plans.json')); BLOCKS = [l.rstrip('\n').split('\t') for l in open(D + 'blocks.tsv') if l[0] != '#']
for i, l in enumerate(open(D + 'trees.tsv')):
    if l[0] != '#': r = l.rstrip('\n').split('\t'); T[r[0]] = (i, r)


def part(name, at, size):
    with open(D + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


def tree(name):
    _, at, size, files, a, first, cells = T[name][1]; codes = part('codes.xz', at, size).translate(LETTER).decode().split('\n')[:-1]; a = int(a); roots = {}
    for q in first.split(';'): k, m, b = q.split(':'); roots[int(k)] = (tuple([int(x) for x in b.split()]), int(m))
    of = {k: i // a for i, k in enumerate(range(len(codes)))} if a else {k: i for i, ids in PLANS[name] for q in ids.split(',') for k in range(int(q.split('-')[0]), int(q.split('-')[-1]) + 1)}
    x = J.Tree(name, roots, codes, of)
    if cells: x.names = C.names([(c, int(k)) for c, k in [q.split(':') for q in cells.split(' ')]])
    return x


def head(name, kind, n, x):
    """the first comment, with n lines"""
    a = {'J': '%s: from the certificates of the tree %s to the statements about its boxes, from the last piece to the first' % (name, x.name),
         'P': '%s: windows of the tree %s: certificates and joining theorems for boxes that it leaves over' % (name, x.name), 'F': '%s: the windows and the tree %s together: the statement about its first box' % (name, x.name)}[kind]
    return '/- %s. -/\n' % a if n == 1 else '/- %s.\n%s   ok_c<k> is the statement about piece number k. -/\n' % (a, '\n' * (n - 2))


def text(r, x):
    name, _, kind, _, n = r[:5]; h = head(name, kind, int(n), x)
    if kind == 'J':
        f = FORMS['joins'][int(r[5])]; f = {k: v.replace('\x07', r[9]) if isinstance(v, str) else [w.replace('\x07', r[9]) for w in v] for k, v in f.items()} if r[9] else f
        return x.text(f, [int(k) for k in r[6].split()], [int(k) for k in r[7].split()], h, [[int(k) for k in q.split('-')] for q in r[8].split()] or None)
    if kind == 'F': f = FORMS['closings'][int(r[5])]; return J.closing(x.name, dict(f, window=f['window'].replace('\x04', x.name)), [int(w) for w in r[6].split()], h)
    return J.pack(h, FORMS['imports'][int(r[5])], [(J.window_tree('%sW%d' % (x.name, j), x.outer[j][0], codes, files), codes, files, w, FORMS['window certificates'][c], FORMS['window joins'][f]) for j, w, files, c, f, codes in json.loads(r[6])])


def block(n):
    return [l.split('\t') for l in part('rows.xz', BLOCKS[n][1], BLOCKS[n][2]).decode().split('\n') if l]


def put(job):
    """one block, all rows or the named ones (or every k-th row of a block with one large tree)"""
    n, names, first, step = job; bad = 0; done = []; x = None
    for i, r in enumerate(block(n)):
        if names is not None and r[0] not in names or i % step != first: continue
        if x is None or x.name != r[1]: x = tree(r[1])
        b = text(r, x).encode(); h = hashlib.sha256(b).hexdigest(); done.append(r[0] + '\t' + h)
        if h != r[3]: bad += 1; print(r[0] + ': this text differs from the published one', file=sys.stderr)
        if TEXTS: q = '%s/%s.lean' % (OUT, r[0]); z = '%s.part%d' % (q, os.getpid()); open(z, 'wb').write(b); os.replace(z, q)
    return bad, done


def tree_of(m):
    """the tree of a file: the longest beginning of its name that is the name of a tree"""
    for k in range(len(m), 0, -1):
        if m[:k] in T: return m[:k]
    sys.exit('no module of this folder: ' + m)


def main(module, out, lanes='1'):
    global OUT, TEXTS
    OUT, TEXTS = out, module != 'sums'; first = [T[b[0]][0] for b in BLOCKS]
    if module in ('all', 'sums'): w = {n: None for n in range(len(BLOCKS))}
    else:
        names = [l.strip() for l in open(module[1:]) if l.strip()] if module[0] == '@' else [module]; w = {}
        for m in names: w.setdefault(bisect.bisect_right(first, T[tree_of(m)][0]) - 1, set()).add(m)
    jobs = []
    for n, s in w.items():                                      # a block with much text goes to several processes
        k = 1 if s is not None and len(s) < 20 else 1 + int(BLOCKS[n][3]) // 1000000000; jobs += [(n, s, i, k) for i in range(k)]
    jobs.sort(key=lambda j: -int(BLOCKS[j[0]][3]) // j[3])
    if int(lanes) > 1: R = get_context('fork').Pool(int(lanes)).imap_unordered(put, jobs)
    else: R = map(put, jobs)
    bad, done = 0, []
    for b, d in R: bad += b; done += d
    if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(l + '\n' for l in sorted(done)))
    if module not in ('all', 'sums') and len(done) != len(set(names)): sys.exit('no module of this folder: ' + min(set(names) - {l.split('\t')[0] for l in done}))
    sys.exit(3 if bad else 0)


if __name__ == '__main__': main(*sys.argv[1:])
