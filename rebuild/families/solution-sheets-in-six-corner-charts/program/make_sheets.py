"""Writes the Lean texts of the family C143CKIT.

make_sheets.py MODULE OUT              one module, to OUT/<its path>.lean
make_sheets.py all OUT [PROCESSES]     all modules of the folder
make_sheets.py @LIST OUT [PROCESSES]   the modules named in the file LIST, one a line
make_sheets.py check [PROCESSES]       makes all texts and compares their SHA-256 with the last column of data/new_sums.tsv.xz; no text is kept

Every text is held against this list: a text with another sum is named on the screen, and the exit code is 3.

THE DATA. data/sheets.json.xz: one record for every sheet (package.sheet)
  chart, real, constant    the equations (charts.py); real solutions?; is the approximate inverse a constant?
  roots, trees             the root boxes (centre and half width of both parameters, whole numbers at 2^-60) and their trees (texts.py)
  starts                   the solution at the centre of every root box, doubles in hexadecimal digits; or, for sheets over a grid of cells:
  cell, cells, seeds       size of a cell, the cells [column, first, last], and the solution at the centre of one cell of every connected part; from there it is followed from neighbour to neighbour
  radii                    place in data/radii.xz of what was added to the radii (unpack below)
  import, opens, check, writer, form    words of the texts
data/other_texts.json.xz: the general theorems and a few small files, as they are.
Needed: Python 3 without further packages."""
import collections, hashlib, json, lzma, multiprocessing, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import charts, engine as E, texts as X
S = E.S; ROOT = 'C143CKIT.'; REC = OTHER = None


def load():
    global REC, OTHER
    if REC is None:
        with lzma.open(os.path.join(DATA, 'sheets.json.xz'), 'rt') as f: REC = json.load(f)
        with lzma.open(os.path.join(DATA, 'other_texts.json.xz'), 'rt', encoding='utf-8') as f: OTHER = json.load(f)


def number(h): return complex(float.fromhex(h[0]), float.fromhex(h[1]))


def unpack(place, leaves):
    """{leaf: six numbers to be added to the radii of the rule}, out of an xz stream with three lines of hexadecimal digits: two for every leaf (which of the six are changed), two for every change (its number
    of binary digits), and all changes one behind the other, each without its leading 1"""
    with open(os.path.join(DATA, 'radii.xz'), 'rb') as f: f.seek(place[0]); a, b, c = lzma.decompress(f.read(place[1])).decode().split()[:3]
    m, size, bits = bytes.fromhex(a), bytes.fromhex(b.strip('.')), bin(int('1' + c.strip('.'), 16))[3:]; at = i = 0; out = {}
    for p, x in zip(leaves, m):
        if x:
            r = [0] * 6
            for j in range(6):
                if x >> j & 1: w = size[i] - 1; i += 1; r[j] = int('1' + bits[at:at + w], 2); at += w
            out[p] = r
    return out


class Sheet:
    def __init__(s, name):
        r = s.rec = REC[name]; s.name = name; s.chart = charts.Chart(r['chart'], r['exact_sums']); s.trees = [(b, X.Tree(b, r['roots'][b], t)) for b, t in r['trees'].items()]; s.tree = dict(s.trees); s.state = {}; s.cells = {}; s.parent = None
        order = [p for _, t in s.trees for p in t.kind if t.kind[p] in 'vl']; s.vac = {p: k for k, p in enumerate([q for q in order if s.kind(q) == 'v'])}
        s.more = unpack(r['radii'], [p for p in order if s.kind(p) == 'l']); s.words = dict(module=ROOT + name, number=int(name.split('.S')[1]), lc=r['check'], opens=r['opens'], writer=r['writer'])
        s.words['import'] = r['import']; s.starts = {b: [number(h) for h in y] for b, y in r.get('starts', {}).items()}
    def root(s, p): return p[:p.index('_r') + 2]
    def kind(s, p): return s.tree[s.root(p)].kind[p]
    def box(s, p): return s.tree[s.root(p)].box[p]
    def ways(s):
        """from which neighbour every cell of the grid is reached (breadth first from the seeds)"""
        r = s.rec; K = {(i, j) for i, a, b in r['cells'] for j in range(a, b + 1)}; s.parent = {}
        for i, j, y in r['seeds']:
            if (i, j) in s.parent: continue
            s.parent[i, j] = None; s.cells[i, j] = [number(h) for h in y]; Q = collections.deque([(i, j)])
            while Q:
                c = Q.popleft()
                for n in ((c[0] + 1, c[1]), (c[0] - 1, c[1]), (c[0], c[1] + 1), (c[0], c[1] - 1)):
                    if n in K and n not in s.parent: s.parent[n] = c; Q.append(n)
    def middle(s, c): return (c[0] + 0.5) * s.rec['cell'][0] / S, (c[1] + 0.5) * s.rec['cell'][1] / S
    def cell(s, c):
        """the solution at the centre of a cell"""
        if s.parent is None: s.ways()
        w = []
        while c not in s.cells: w.append(c); c = s.parent[c]
        for n in reversed(w): s.cells[n] = E.track(s.chart, *s.middle(s.parent[n]), s.cells[s.parent[n]], *s.middle(n))
        return s.cells[w[0]] if w else s.cells[c]
    def start(s, p):
        """the solution at the centre of the box p, on the way on which it was found first"""
        if p in s.state: return s.state[p]
        r = s.root(p); u, _, t, _ = s.box(p); up = p[:-1]
        if p == r and s.starts: y = s.starts[r]
        elif not s.starts and not any(s.kind(p[:i]) == 'm' for i in range(len(r), len(p))): c = (u // s.rec['cell'][0], t // s.rec['cell'][1]); y = E.track(s.chart, *s.middle(c), s.cell(c), u / S, t / S)
        else:
            y = s.start(up); b = s.box(up)
            if s.kind(up) == 'm': y = E.newton(s.chart, b[0] / S, b[2] / S, E.middle(E.centre(s.chart, b, y, s.rec['real'])[0]))[0]
            y = E.track(s.chart, b[0] / S, b[2] / S, y, u / S, t / S)
        s.state[p] = y; return y
    def leaf(s, p):
        if s.kind(p) == 'v': return X.vac_text(s.vac[p])
        o = sheet(s.rec['copies'][p]) if p in s.rec.get('copies', ()) else s                # a few boxes were taken over from another sheet
        C, P, r = E.numbers(o.chart, s.box(p), o.start(p), s.rec['real'], s.rec['constant']); b = s.box(p); m = s.more.get(p); cap = s.rec.get('cap')
        if cap and b[2] - b[3] == cap[0]: r = [min(v, cap[1]) for v in r]                    # boxes at the lower end of t: smaller radii were asked for there
        return X.leaf_text(int(s.rec['real']), C, [a + b for a, b in zip(r, m)] if m else r, P)
    def text(s, part):
        """the file of a part, or the file on top"""
        if s.rec['form'] == 'one file': return X.whole_text(s.words, s.trees, s.leaf)
        return X.part_text(s.words, s.tree[s.root(part)], part, s.leaf) if part else X.top_text(s.words, s.trees)


SHEET = {}
def sheet(name):
    if name not in SHEET: SHEET[name] = Sheet(name)
    return SHEET[name]


def text(name):
    load()
    if name in OTHER: return OTHER[name]
    a, _, part = name[len(ROOT):].partition('_'); s = sheet(a); t = s.text(part); s.state.clear(); return t


def work(a):
    name, out = a; t = text(name).encode(); h = hashlib.sha256(t).hexdigest()
    if out is None: return name, h
    p = os.path.join(out, *name.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    with open('%s.%d' % (p, os.getpid()), 'wb') as f: f.write(t)
    os.replace(f.name, p); return name, h                                    # finished files appear in one step


def walk(a):
    """the solutions at all cells of one sheet"""
    s = SHEET[a]; s.ways()
    for c in s.parent: s.cell(c)
    return a, s.cells


def main(a):
    if len(a) < 1 or a[0] in ('-h', '--help') or (a[0] != 'check' and len(a) < 2): print(__doc__); return 2
    with lzma.open(os.path.join(DATA, 'new_sums.tsv.xz'), 'rt') as f: W = {l.split('\t')[0]: l.split()[-1] for l in f}
    check = a[0] == 'check'; k = 1 if check else 2; names = list(W) if a[0] in ('all', 'check') else open(a[0][1:]).read().split() if a[0][0] == '@' else [a[0]]; lanes = int(a[k]) if len(a) > k else min(len(names), os.cpu_count())
    lost = [n for n in names if n not in W]
    if lost: print('not in this folder: %d, first %s' % (len(lost), lost[0])); return 1
    load(); t0 = time.time(); n = bad = 0; J = [(m, None if check else a[1]) for m in names]; ctx = multiprocessing.get_context('fork')
    if lanes > 1:
        use = collections.Counter(m[len(ROOT):].partition('_')[0] for m in names if m not in OTHER)
        far = [s for s in use if use[s] > 20 and 'cells' in sheet(s).rec]            # these are followed once, before the files are written side by side
        if far:
            with ctx.Pool(min(lanes, len(far))) as P:
                for s, c in P.imap_unordered(walk, sorted(far, key=lambda s: -len(SHEET[s].rec['trees']['b00_r']))): SHEET[s].cells.update(c)
            print('solutions followed over %d grids, %.0f seconds' % (len(far), time.time() - t0), flush=True)
    P = ctx.Pool(lanes) if lanes > 1 else None
    for m, h in (P.imap_unordered(work, J, 1) if P else map(work, J)):
        n += 1
        if W[m] != h: bad += 1; print('OTHER SUM (this text differs from the published one)', m, flush=True)
        if len(J) > 1 and n % 500 == 0: print('%d of %d texts, %.0f seconds' % (n, len(J), time.time() - t0), flush=True)
    if check: print('texts %d, with the sum of the list %d, with another %d' % (n, n - bad, bad))
    return 1 if n != len(names) else 3 if bad else 0


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
