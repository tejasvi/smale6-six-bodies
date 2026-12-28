"""lists.py: the lists of key discs in the text of a cell, out of the discs of its leaves and pairs"""
import collections, re
import discs
LIST = re.compile(r'^noncomputable def (ez|hu|ezg|ezq|ezb|ea|hug)_(\w+) : List \(Option DZ\) := (\[.*\]|«k[^»\n]*»)$', re.M)
TILE = re.compile(r'^theorem z(g?)_(\w+) : \S+ \((CellUnion1\.OL\.\S+)\.tl_(\d+) ', re.M); MARKED = re.compile(r'^theorem zx_\w+ : \S+ \S+ (ezg?_\w+) :=\n?[^\n]*? \(rd := (CellUnion1\.OL\.\S+)\.rd_(\d+)\)', re.M)
INTS = lambda s: [int(x) for x in re.findall(r'\((-?\d+) : [ℤℕ]\)', s)]
CS = re.compile(r'^(?:noncomputable )?(?:abbrev|def) CSc : List ℤ := (\[.*\])$', re.M); HS = re.compile(r'^(?:noncomputable )?(?:abbrev|def) HSc : List ℕ := (\[.*\])$', re.M)
TRI = lambda s: [tuple(int(x) for x in y.split(',')) for y in re.findall(r'\(([^()]*)\)', s)]
DS = re.compile(r'^def Ds : List \(Option DN\) := (\[.*\])$', re.M); ROWS = re.compile(r'^def rows : List \(List \(ℕ × \(ℕ × ℕ\)\)\) := (\[.*\])$', re.M); KS = re.compile(r'^noncomputable def Ks : List KeyU := \[(.*)\]$', re.M)
PIECE = re.compile(r'^(?:noncomputable )?def (qx_\w+) : K1R\.PairEnt\.QD := (.*)$', re.M); RD = re.compile(r'⟨\[(\([^\[\]]*?\))\], (\([^()]*\)), (\([^()]*\))⟩'); OWN = re.compile(r'^(?:noncomputable )?def (rd_\w+) : \S+ := (⟨.*⟩)$', re.M); REF = re.compile(r'\brd_\w+')
KEYAB = re.compile(r'^theorem hkey_(\w+) : K1R\.PairEnt\.keyAB (\d+) iv ezq_\w+ ', re.M); QD = re.compile(r'^(?:noncomputable )?def qd_(\w+) : List K1R\.PairEnt\.QD := \[(.*)\]$', re.M)
HQE = re.compile(r'^theorem hqe_(\w+) : qd_\w+ = \[(.*)\] := rfl$', re.M)
HRA = re.compile(r'^theorem hra_(\w+) : S0EN\.rdsB (\d+) iv \((qx_\w+)\)\.q\.m\.rds ab_', re.M)
SN = 1 << 140


def record(r):
    """(function, weight, value text) -> function, tag, discs, roots"""
    f, w, x = r; m = re.match(r'⟨(?:(\d+), )?\[(.*?)\], (.*)⟩$', x); return f, int(m.group(1)) if m.group(1) else int(w or 0), TRI(m.group(2)), TRI(m.group(3))


def show(L):
    L = list(L)
    while L and L[-1] is None: L.pop()
    return '[%s]' % ', '.join('none' if x is None else 'some ⟨%d, %d, %d⟩' % x for x in L)


def okd(D):
    return D is not None and D[0] + SN >= 0 and D[1] + SN >= 0


def wkeys(v, w, d):
    return discs.keys(v, 'kapEncWA2' if w == 2 else 'kapEncWA', w, TRI(d[0]), TRI(d[1] + d[2]))


class Cell:
    """texts: the text of the cell (and of its parts); records: name space -> number -> record"""
    def __init__(self, t, recs):
        self.t = t; self.v = discs.Box(INTS(CS.search(t).group(1)), INTS(HS.search(t).group(1))); self.at = {}; self.exact = {}; self.done = {}; self.names = {}
        for g, x, ns, i in TILE.findall(t): self.at['ez' + g + '_' + x] = recs.get(ns, {}).get(int(i))
        for x, ns, i in MARKED.findall(t): self.at[x] = recs.get(ns, {}).get(int(i))
        for k, x, _ in LIST.findall(t): self.names.setdefault(k, []).append(x)
        for k, x, s in LIST.findall(t):                             # a marked zero: its weight stands in the mark
            if s[0] == '«' and s[2].isdigit(): self.weigh(k + '_' + x, int(s[2]))
        self.w = {x: int(w) for x, w in KEYAB.findall(t)}; self.qd = {x: y.split(', ') for x, y in HQE.findall(t) + QD.findall(t)}; self.hra = {x: (int(w), q) for x, w, q in HRA.findall(t)}; self.qx = None; self.parts = {}
        for k, up in (('ez', 'hu'), ('ezb', 'hug')):
            for x in self.names.get(k, []): self.parts.setdefault(up + '_' + x.rsplit('_', 1)[0], []).append(k + '_' + x)
        for x in self.names.get('ezb', []): self.parts['ezb_' + x] = [k + '_' + y for k in ('ezq', 'ezg') for y in self.names.get(k, []) if y == x or re.fullmatch(re.escape(x) + r'_p?\d+', y)]
        m = KS.search(t); self.ents = [('hug_' + k[3:] if k.startswith('KG_') else 'hu_' + k[2:]) for k in m.group(1).split(', ')] if m else []
        for n in self.ents:                                         # an entry with one box has no list hu of its own
            if n not in self.parts and n.startswith('hu_'): self.parts[n] = ['ez_%s_0' % n[3:]]
        m = ROWS.search(t); self.use = None
        if m and self.ents:
            self.use = collections.defaultdict(set)
            for i, r in enumerate(re.findall(r'\[([^\[\]]*)\]', m.group(1))):
                for j, a, b in re.findall(r'\((\d+), \((\d+), (\d+)\)\)', r): self.use[i] |= {int(a), int(b)}; self.use[int(j)] |= {int(a), int(b)}

    def weigh(self, n, w):
        self.at[n] = ('kapEncWA2' if w == 2 else 'kapEncWA', str(w), self.at[n][2]); self.exact.pop(n, None); [self.done.pop((n, k), None) for k in range(discs.KEYS)]

    def piece(self, q):
        if self.qx is None:
            own = dict(OWN.findall(self.t)); self.qx = {k: RD.findall(re.sub(REF, lambda m: own.get(m.group(0), ''), s)) for k, s in PIECE.findall(self.t)}
        return self.qx[q]

    def full(self, n):
        """the exact key lists that a name covers"""
        if n not in self.exact:
            k, x = n.split('_', 1)
            if k in ('ez', 'ezg'): r = [discs.keys(self.v, *record(self.at[n]))]
            elif k == 'ezq': r = [wkeys(self.v, self.w[x], d) for q in self.qd[x] for d in self.piece(q)]
            else:
                g, i = x.rsplit('_', 1); w, q = self.hra[g]; r = [wkeys(self.v, w, self.piece(q)[int(i)])]
            self.exact[n] = r
        return self.exact[n]

    def disc(self, n, k):
        """component k of the list n"""
        if (n, k) not in self.done:
            p = self.parts.get(n)
            self.done[n, k] = (self.disc(p[0], k) if len(p) == 1 and n[:4] != 'hug_' else discs.hull([self.disc(y, k) for y in p])) if p else discs.cover([E[k] for E in self.full(n)])
        return self.done[n, k]

    def entry(self, n):
        """number of the entry (row) to which a list belongs"""
        k, x = n.split('_', 1)
        if self.use is None: return None
        y = ('hug_' if k in ('hug', 'ezb', 'ezg', 'ezq', 'ea') else 'hu_') + x.split('_')[0]
        return self.ents.index(y) if y in self.ents else None

    def places(self, n):
        i = self.entry(n); return None if i is None else sorted(self.use[i] | ({0} if okd(self.disc(self.ents[i], 0)) else set()))

    def list(self, n, P):
        L = [None] * (max(P) + 1 if P else 0)
        for k in P: L[k] = self.disc(n, k)
        return show(L)

    def first(self):
        return '[%s]' % ', '.join('some ⟨%d, %d, %d⟩' % (x[0] + SN, x[1] + SN, x[2]) if okd(x) else 'none' for x in (self.disc(n, 0) for n in self.ents))


MARK = re.compile(r'^noncomputable def ((?:ez|hu|ezg|ezq|ezb|ea|hug)_\w+) : List \(Option DZ\) := «k\d?( [\d,]*)?»$', re.M)


def fill(t, c):
    """the text t of the cell c with its lists in place of the marks"""
    def put(m):
        n, P = m.groups(); P = c.places(n) if P is None else [int(x) for x in P.split(',') if x.strip()]; s = m.group(0); return s[:s.rindex('«')] + c.list(n, P)
    t = MARK.sub(put, t); return t.replace('def Ds : List (Option DN) := «D»', 'def Ds : List (Option DN) := ' + c.first()) if '«D»' in t else t


SECTION = re.compile(r'^namespace ', re.M); RDN = re.compile(r'^(?:noncomputable )?def rd_(\d+) : \S+ := (⟨.*⟩)$', re.M); EN = re.compile(r'^theorem en_(\d+) .*?:=$', re.M | re.S); FN = re.compile(r'\((?:[\w.]*\.)?(kapEnc\w*)((?: \d+)?) \S+ iv rd_(\d+)\)')


def leaves(t):
    """the records of a leaf file: name space -> number -> (function, weight, discs)"""
    out = {}
    if 'def rd_' in t:
        for s in SECTION.split(t)[1:]:
            v = {int(i): x for i, x in RDN.findall(s)}
            if v:
                e = {}
                for m in EN.finditer(s):
                    g = FN.search(m.group(0))
                    if g: e[int(m.group(1))] = (g.group(1), g.group(2).strip(), int(g.group(3)))
                o = out.setdefault(s.split('\n', 1)[0].strip(), {}); o.update({i: (f, w, v[k]) for i, (f, w, k) in e.items() if k in v}); o.update({i: ('?', '', x) for i, x in v.items() if i not in e})
    return out
