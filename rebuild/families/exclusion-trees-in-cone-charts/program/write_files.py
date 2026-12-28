"""write_files.py MODULE OUT [LANES]: writes the Lean text of MODULE to OUT/MODULE.lean. MODULE = a series (WCBOw1p00): all its files, certificates WCBOw1p00_0 .. and joins WCBOw1p00Glue_0 .., WCBOw1p00Roots; @FILE: the modules and series named in FILE, one a line; all: every file of this
folder; sums: no texts, only OUT/sums.tsv (module TAB SHA-256). Every text is compared with its sum in data/sums.tsv.xz; the end code is 3 when one differs, and such a text is not written.
data/series.tsv.xz: series; place and bytes in codes.xz; place and bytes in sums.tsv.xz; number of files; number of pieces; pieces a file; number of the form in forms.json; the boxes
with which the series begins (number of the piece : ends of the intervals : mask, separated by ;); place and bytes in plans.xz (0 0: the files 0, 1, .. hold the pieces one after the other, as many in each as said, all in this form).
data/codes.xz: one xz stream a series: the codes of the pieces 0, 1, .., one after the other: byte 128 + digit, 144 x, 145 y, 146 r, 147 end of the piece, 148 s.
data/joins.tsv.xz: series; pieces a certificate file; pieces a joining file; number of its head in joins.json; for each first box: number of the piece : its number in the plan of the charts : number of the wording in joins.json : its boxes
in the neighbouring charts (none, one or two, separated by a comma), separated by ;
data/plans.xz: one xz stream for each other series, one line a file: number of the file, number of its form, its pieces (12-23,30)."""
import hashlib, json, lzma, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H + '/program'); import certificates as C, joins as J
T = [l.split('\t') for l in lzma.open(H + '/data/series.tsv.xz', 'rt').read().split('\n') if l and l[0] != '#']; FORMS = json.load(open(H + '/data/forms.json')); WORDS = json.load(open(H + '/data/joins.json', encoding='utf-8')); ROWS = {l.split('\t')[0]: l.split('\t')[1:] for l in lzma.open(H + '/data/joins.tsv.xz', 'rt').read().split('\n') if l and l[0] != '#'}; LETTER = bytes.maketrans(bytes(range(128, 149)), b'0123456789abcdefxyr\ns')


def part(name, at, size):
    with open(H + '/data/' + name, 'rb') as f: f.seek(int(at)); return f.read(int(size))


class Series:
    def __init__(self, row):
        self.name = row[0]; n, size = int(row[5]), int(row[7]); self.plan = {}; self.first = {}
        for x in row[9].split(';'): k, b, a = x.split(':'); self.first[int(k)] = (tuple([int(y) for y in b.split()]), int(a))
        self.codes = lzma.decompress(part('codes.xz', row[1], row[2])).translate(LETTER).decode().split('\n')[:-1]
        if row[11] == '0':
            for i in range(n): self.plan[i] = (int(row[8]), range(size * i, min(size * (i + 1), len(self.codes))))
        else:
            for l in lzma.decompress(part('plans.xz', row[10], row[11])).decode().splitlines():
                i, f, s = l.split(' '); ids = []
                for x in s.split(','): a, _, b = x.partition('-'); ids += range(int(a), int(b or a) + 1)
                self.plan[int(i)] = (int(f), ids)
        self.sums = dict([l.split('\t') for l in lzma.decompress(part('sums.tsv.xz', row[3], row[4])).decode().split('\n') if l])

    def joins(self):
        """the files that join the certificates"""
        if self.name not in ROWS: return None
        size, many, head, first = ROWS[self.name]; roots = {}; kind = {}
        for x in first.split(';'): k, c, w, o = x.split(':'); roots[int(k)] = [int(c), [tuple([int(z) for z in y.split()]) for y in o.split(',') if y], int(w)]
        F = sorted({f for f, _ in self.plan.values()})
        if len(F) > 1: kind = {k: F.index(f) for f, ids in self.plan.values() for k in ids}
        return J.Joins(self.name, self.first, self.codes, [int(size), int(many), int(head), roots], WORDS, kind)

    def files(self, only=None):
        """certificate files with their number, form, numbers of the pieces, pieces: all of them, or some alone"""
        if only is not None and len(only) < 60:
            for i in only: f, ids = self.plan[i]; yield i, f, ids, C.some_pieces(self.first, self.codes, ids)
            return
        order = sorted(self.plan if only is None else only, key=lambda i: self.plan[i][1][-1]); at, there = 0, {}; want = {k for i in order for k in self.plan[i][1]}
        for k, p in enumerate(C.pieces(self.first, self.codes)):
            if k in want: there[k] = p
            while at < len(order) and self.plan[order[at]][1][-1] <= k: i = order[at]; at += 1; f, ids = self.plan[i]; yield i, f, ids, [there.pop(x) for x in ids]


    def texts(self, only=None):
        """(module, text) for all files of the series, or for those whose names end so"""
        number = None if only is None else [int(f[1:]) for f in only if f[0] == '_']; words = [m[len(self.name):] for m in self.sums if m[len(self.name)] != '_'] if only is None else [f for f in only if f[0] != '_']
        if number is None or number:
            for i, f, ids, group in self.files(number): yield '%s_%d' % (self.name, i), C.file_text(self.name, i, ids, group, FORMS[f])
        if words:
            j = self.joins()
            for f in words: yield self.name + f, j.text(f)


def put(out, row, only, texts):
    t = Series(row); bad = 0; none = [f for f in only or () if t.name + f not in t.sums]
    if none: sys.exit('no module of this folder: ' + t.name + none[0])
    for m, x in t.texts(only):
        b = x.encode(); h = hashlib.sha256(b).hexdigest()
        if h != t.sums[m]: bad += 1; print(m + ': this text differs from the published one', file=sys.stderr); continue
        if texts: q = '%s/%s.lean' % (out, m); r = '%s.part%d' % (q, os.getpid()); open(r, 'wb').write(b); os.replace(r, q)
        else: print(m + '\t' + h)
    return bad


def ask(names):
    """names of modules and of series -> {series: None (all its files) or the ends of their names}"""
    rows = {r[0] for r in T}; want = {}
    for m in names:
        if m in rows: want[m] = None; continue
        q = re.fullmatch(r'(\w+?)(_(?:0|[1-9]\d*)|Glue_(?:0|[1-9]\d*)|Roots)', m)
        if not q or q.group(1) not in rows: sys.exit('no module of this folder: ' + m)
        if want.get(q.group(1), ()) is not None: want.setdefault(q.group(1), []).append(q.group(2))
    return want


def main(module, out, lanes='1', first=None):
    want = {r[0]: None for r in T} if module in ('all', 'sums') else ask([l.strip() for l in open(module[1:]) if l.strip()] if module[0] == '@' else [module]); texts = module != 'sums'
    R = sorted([r for r in T if r[0] in want], key=lambda r: -int(r[6])); n = min(int(lanes), len(R))
    if first is not None or n < 2:
        if module == 'sums' and first is None: sys.stdout = open(out + '/sums.tsv', 'w')
        sys.exit(3 if sum([put(out, r, want[r[0]], texts) for r in (R if first is None else R[int(first)::n])]) else 0)
    P = [subprocess.Popen([sys.executable, '-I', '-B', os.path.abspath(__file__), module, out, lanes, str(k)], stdout=subprocess.PIPE) for k in range(n)]
    with ThreadPoolExecutor(n) as e: S = list(e.map(lambda p: p.communicate()[0].decode(), P))
    if not texts: open(out + '/sums.tsv', 'w').write(''.join(sorted([l for s in S for l in s.splitlines(True)])))
    c = [p.returncode for p in P]; sys.exit('a process ended with a fault' if any([x not in (0, 3) for x in c]) else 3 if any(c) else 0)


main(*sys.argv[1:])
