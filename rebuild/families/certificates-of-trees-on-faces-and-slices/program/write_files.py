"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean, a point in the name as a folder (OUT/GBIN1NC/SDNCLYKTrD58222V1.lean). MODULE = the name of a tree (a module without its number): all its files; all: every file of this folder; sums: no texts, only OUT/sums.tsv
(module TAB SHA-256). Every text is compared with its published sum in data/sums.tsv.xz; the end code is 3 when one differs.
data/trees.tsv: tree; place and bytes in codes.xz; place and bytes in sums.tsv.xz; number of files; number of pieces; pieces a file; number of the form in forms.json; place and bytes in plans.xz (0 0: the files
0, 1, .. hold the pieces one after the other, as many in each as said, all in this form); the first boxes, each as number of its piece:mask:ends of the intervals; how many digits the
number of a file has at least (names with a point); place and bytes in joins.xz, number of the line there (0 0 0: no joining files).
data/codes.xz: one xz stream a tree: the codes of the pieces 0, 1, .., one after the other: byte 128 + digit, 144 x, 145 y, 146 r, 147 end of the piece.
data/plans.xz: one xz stream for each other tree, one line a file: number of the file, number of its form, its pieces (12-23,30).
data/joins.xz: one xz stream for some hundred trees, one line a tree: [series, marks, files of their own] for joins.py. A series = [kind, group, style, pieces a file, number of files, first piece, last piece + 1 (null, null: by marks),
[[how many files, numbers in joins.json of: imports before the others, fixed lines, the two wordings, words behind ok_c<k>, last lines; joining files imported, certificate files imported, order, lines of the comment], ..], order of the
pieces]."""
import bisect, hashlib, itertools, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C, joins as J
T = [l.rstrip('\n').split('\t') for l in open(H + '/data/trees.tsv') if l[0] != '#']; FORMS = json.load(open(H + '/data/forms.json')); WORDS = json.load(open(H + '/data/joins.json')); LETTER = bytes.maketrans(bytes(range(128, 148)), b'0123456789abcdefxyr\n')


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return lzma.decompress(f.read(int(size)))


class Tree:
    def __init__(self, row):
        self.row = row; self.name = row[0]; self.digits = int(row[12]); self.roots = {int(k): (tuple([int(x) for x in b.split()]), int(m)) for k, m, b in [q.split(':') for q in row[11].split(';')]}; n, size = int(row[5]), int(row[7]); self.plan = {}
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

    def boxes(self, ids):
        """boxes and open labels of these pieces, found on the way from the first ones"""
        left = [k for k in range(len(self.codes)) if k not in self.roots]; before = [0] + list(itertools.accumulate([c.count('x') for c in self.codes])); known = dict(self.roots)
        for k in ids:                                          # left[j] = number of the piece that box j left over becomes; before[p] = how many boxes the pieces before p leave over
            way = []
            while k not in known: p = bisect.bisect_right(before, bisect.bisect_left(left, k)) - 1; way.append(p); k = p
            for p in reversed(way):
                for j, x in enumerate([x for x in C.walk(self.codes[p], *known[p])[0] if x[2]]): known[left[before[p] + j]] = x[:2]
        return known

    def one(self, i):
        """one file"""
        f, ids = self.plan[i]; known = self.boxes(ids); return i, f, ids, [(*known[k], self.codes[k], *C.walk(self.codes[k], *known[k])) for k in ids]

    def joins(self, want=None):
        """the joining files, or only the one with this name: (module, text)"""
        if self.row[14] == '0': return
        S, marks, own = json.loads(part('joins.xz', self.row[13], self.row[14]).decode().split('\n')[int(self.row[15])]); kids = J.children(self.codes, self.roots); filed = {k: i for i, (f, ids) in self.plan.items() for k in ids}
        series = [dict(kind=s[0], group=s[1], style=s[2], size=s[3], files=s[4], order=s[8], **({} if s[5] is None else {'from': s[5], 'to': s[6]})) for s in S]; M = J.members(series, marks, kids); masks = None
        if want is None: masks = [p[1] for p in C.pieces(self.roots, self.codes)]
        for s, m, z in zip(series, M, S):
            i = -1
            for how, *w in z[7]:
                for _ in range(how):
                    i += 1
                    if not w: continue                                                                 # this file stands among the ones of their own
                    q = J.name(self.name, s, i)
                    if want not in (None, q): continue
                    pre, mid, a, b, args, tail, glue, certs, order, lines = w; K = J.numbers(s, m, i); X = [WORDS[x] if x >= 0 else '' for x in (pre, mid, a, b, args, tail)]
                    if masks is None: known = self.boxes(K); given = {k: known[k][1] for k in K}
                    else: given = masks
                    yield q, J.text(self.name, s, i, m, kids, given, filed, dict(pre=X[0].split('\n'), mid=X[1], F=X[2:4], args=X[4], tail=X[5], glue=glue, certs=certs, order=order), J.head(self.name, q[len(self.name):], lines, sorted(K, reverse=True)))
        for rest, lines, r in own:
            if want in (None, self.name + rest): yield self.name + rest, J.own_text(r, J.head(self.name, rest, lines, sorted([x[0] for x in r[4]], reverse=True)))


JOIN = re.compile(r'(.*?)((?:Glue|GB|G(?=\d)).*)')


def tree_of(module, rows):
    """the tree of a file, the number of a certificate file or None"""
    m = JOIN.fullmatch(module) if '.' not in module else None
    if m and m.group(1) in rows: return m.group(1), None
    return C.tree_of(module)


def put(out, row, only, texts):
    """only: the name of one file, None = all files of the tree"""
    t = Tree(row); want = dict([l.split('\t') for l in part('sums.tsv.xz', row[3], row[4]).decode().split('\n') if l]); bad = 0
    if only is not None and only not in want: sys.exit('no module of this folder: ' + only)
    number = None if only is None else tree_of(only, {t.name})[1]

    def files():
        if only is None or number is not None:
            for i, f, ids, group in (t.all() if only is None else [t.one(number)]): yield C.module(t.name, i, t.digits), C.file_text(t.name, i, ids, group, FORMS[f], C.head)
        if only is None or number is None: yield from t.joins(only)

    for m, x in files():
        b = x.encode(); h = hashlib.sha256(b).hexdigest()
        if h != want.get(m): bad += 1; print(m + ': this text differs from the published one', file=sys.stderr)
        if texts: q = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(q), exist_ok=True); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def main(module, out, lanes='1', first=None):
    if module in ('all', 'sums'):
        if first is not None: sys.exit(3 if sum([put(out, r, None, module == 'all') for r in sorted(T, key=lambda r: -int(r[6]))[int(first)::int(lanes)]]) else 0)
        P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(int(lanes))]
        with ThreadPoolExecutor(len(P)) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
        if module == 'sums': open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
        c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)
    rows = {r[0]: r for r in T}; tree = module if module in rows else tree_of(module, rows)[0]
    if tree not in rows: sys.exit('no module of this folder: ' + module)
    sys.exit(3 if put(out, rows[tree], None if tree == module else module, True) else 0)


main(*sys.argv[1:])
