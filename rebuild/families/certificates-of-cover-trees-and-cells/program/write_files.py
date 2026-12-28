"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = the name of a tree (a module without its number): all its files; @LIST: the modules of the file LIST, one a line;
all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/trees.tsv: tree; place and bytes in codes.xz; place and bytes in sums.tsv.xz; number of files; number of pieces; pieces a file; number of the form in forms.json; place and bytes in plans.xz (0 0: the files
0, 1, .. hold the pieces one after the other, as many in each as said, all in this form); the first boxes, each as number of its piece:mask:ends of the intervals; the cells, each as name:number of its pieces
(only where the pieces are called c<cell>_k<n>).
data/codes.xz: one xz stream a tree: the codes of the pieces 0, 1, .., one after the other: byte 128 + digit, 144 x, 145 y, 146 r, 147 end of the piece.
data/plans.xz: one xz stream for each other tree, one line a file: number of the file, number of its form, its pieces (12-23,30)."""
import bisect, hashlib, itertools, json, lzma, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C
T = [l.rstrip('\n').split('\t') for l in open(H + '/data/trees.tsv') if l[0] != '#']; FORMS = json.load(open(H + '/data/forms.json')); LETTER = bytes.maketrans(bytes(range(128, 148)), b'0123456789abcdefxyr\n')


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


class Tree:
    def __init__(self, row):
        self.name = row[0]; self.roots = {int(k): (tuple([int(x) for x in b.split()]), int(m)) for k, m, b in [q.split(':') for q in row[11].split(';')]}; n, size = int(row[5]), int(row[7]); self.plan = {}
        self.names = C.names([(c, int(k)) for c, k in [q.split(':') for q in row[12].split(' ')]]) if row[12] else None
        self.codes = part('codes.xz', row[1], row[2]).translate(LETTER).decode().split('\n')[:-1]
        if row[10] == '0':
            for i in range(n): self.plan[i] = (int(row[8]), range(size * i, min(size * (i + 1), len(self.codes))))
        else:
            for l in part('plans.xz', row[9], row[10]).decode().splitlines():
                i, f, s = l.split(' '); ids = []
                for x in s.split(','): a, _, b = x.partition('-'); ids += range(int(a), int(b or a) + 1)
                self.plan[int(i)] = (int(f), ids)

    def all(self):
        """every file: number, form, numbers of its pieces, pieces"""
        order = sorted(self.plan, key=lambda i: self.plan[i][1][-1]); at, there = 0, {}; want = {k for f, ids in self.plan.values() for k in ids}
        for k, p in enumerate(C.pieces(self.roots, self.codes)):
            if k in want: there[k] = p
            while at < len(order) and self.plan[order[at]][1][-1] <= k: i = order[at]; at += 1; f, ids = self.plan[i]; yield i, f, ids, [there.pop(x) for x in ids]

    def one(self, i):
        """one file: its boxes are found on the way from the first ones"""
        f, ids = self.plan[i]; left = [k for k in range(len(self.codes)) if k not in self.roots]; before = [0] + list(itertools.accumulate([c.count('x') for c in self.codes])); known = dict(self.roots)
        for k in ids:                                          # left[j] = number of the piece that box j left over becomes; before[p] = how many boxes the pieces before p leave over
            way = []
            while k not in known: p = bisect.bisect_right(before, bisect.bisect_left(left, k)) - 1; way.append(p); k = p
            for p in reversed(way):
                for j, x in enumerate([x for x in C.walk(self.codes[p], *known[p])[0] if x[2]]): known[left[before[p] + j]] = x[:2]
        return i, f, ids, [(*known[k], self.codes[k], *C.walk(self.codes[k], *known[k])) for k in ids]


def put(out, row, only, texts):
    """only: None = all files of the tree; one number; or a set of numbers"""
    t = Tree(row); want = dict([l.split('\t') for l in part('sums.tsv.xz', row[3], row[4]).decode().split('\n') if l]); bad = 0; some = only if isinstance(only, set) else None
    for i in some or ([] if only is None else [only]):
        if i not in t.plan: sys.exit('no module of this folder: ' + C.module(t.name, i))
    for i, f, ids, group in (t.all() if only is None or some else [t.one(only)]):
        if some and i not in some: continue
        m = C.module(t.name, i); b = C.file_text(t.name, i, [t.names[k] for k in ids] if t.names else ids, group, FORMS[f], C.head).encode(); h = hashlib.sha256(b).hexdigest()
        if h != want.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if texts: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums') or module[0] == '@':
        if first is not None:
            jobs = [(r, None) for r in T]
            if module[0] == '@':
                rows = {r[0]: r for r in T}; some = {}
                for l in open(module[1:]):
                    if l.strip(): tree, i = C.tree_of(l.strip()); some.setdefault(tree, set()).add(i)
                for tree in some:
                    if tree not in rows: sys.exit('no module of this folder: ' + tree)
                jobs = [(rows[tree], i) for tree, i in some.items()]
            sys.exit(3 if sum([put(out, r, i, module != 'sums') for r, i in sorted(jobs, key=lambda j: -int(j[0][6]))[int(first)::int(lanes)]]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    rows = {r[0]: r for r in T}; tree, i = (module, None) if module in rows else C.tree_of(module)
    if tree not in rows or i is not None and C.module(tree, i) != module: sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, rows[tree], i, True) else 0)


main(*sys.argv[1:])
