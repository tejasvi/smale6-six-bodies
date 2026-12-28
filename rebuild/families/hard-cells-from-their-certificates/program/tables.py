"""tables.py: the tables of this folder.  data/index.tsv names the blocks (each an xz stream of its own); a block holds whole packages, one JSON line a group of files"""
import array, json, lzma, os, re

KEY = re.compile(r'([A-Z]+)(\d+)$')


def key(p): m = KEY.match(p); return m[1], len(m[2]), m[2]          # PHEO9 before PHEO10, and PHEO09 apart from PHEO9


class Tables:
    def __init__(s, folder):
        s.d = os.path.join(folder, 'data'); s.I = [l.rstrip('\n').split('\t') for l in open(os.path.join(s.d, 'index.tsv'), encoding='utf-8') if l[0] != '#']; s.F = s.C = None; s.last = (None, None)

    def lines(s, name):
        """a table as one piece of memory, and where its lines begin: processes made by fork share it"""
        with lzma.open(os.path.join(s.d, name), 'rb') as f: b = f.read()
        o = array.array('Q', [0]); i = b.find(b'\n')
        while i >= 0: o.append(i + 1); i = b.find(b'\n', i + 1)
        return b, o

    def load(s):
        """wordings and certificates"""
        if s.F is None: s.F = s.lines('forms.xz')
        if s.C is None: b, o = s.lines('certificates.xz'); s.C = b, o, {b[a + 2:b.index(b'"', a + 2)].decode(): i for i, a in enumerate(o[:-1])}

    def form(s, i):
        if s.F is None: s.F = s.lines('forms.xz')
        b, o = s.F; return json.loads(b[o[i]:o[i + 1]])

    def certificate(s, n):
        """[name, width, degrees, box, root, inverse, differences of the polynomials where the search had a slightly other record] or None"""
        if s.C is None: s.load()
        b, o, w = s.C; return json.loads(b[o[w[n]]:o[w[n] + 1]]) if n in w else None

    def block(s, k):
        """groups of block k: name -> entry"""
        if s.last[0] != k:
            f, o, n = s.I[k][:3]
            with open(os.path.join(s.d, f), 'rb') as g: g.seek(int(o)); b = lzma.decompress(g.read(int(n))).decode()
            s.last = (k, {l[2:l.index('"', 2)]: l for l in b.splitlines()})
        return s.last[1]

    def blocks(s, want=None):
        """numbers of the blocks that hold the package want (all blocks without it)"""
        return [k for k, q in enumerate(s.I) if want is None or key(q[3]) <= key(want) <= key(q[4])]
