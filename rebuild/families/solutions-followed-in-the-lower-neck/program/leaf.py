"""leaf.py ROWS DATA OUT LEFT: writes the leaves of ROWS (lines of data/leaves.tsv) and their Facts files below OUT, in the arithmetic that the environment sets.
A leaf holds certificates for several solutions over one box: the box is the part of a cell that its letters name, the solutions are followed from the centre of the cell to the centre of the part by Newton steps.
The number of steps on the way decides the last digits of the start value; the ways that the table leaves open are tried one after the other until the text has the sum of the table. Rows without the right sum go to LEFT."""
import contextlib, hashlib, io, itertools, json, os, subprocess, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); rows, data, OUT, LEFT = sys.argv[1:5]; os.environ['NECK_DATA'] = data; ANY = os.environ.get('SAME_BYTES', '1') == '0'
import nt_lib_v10 as L
import charts_we_v1 as WE
WH = WE.WH
import leaf_gen_v4 as LG
CW = WH.CW; C = CW.C; STS = [(6, 3, 8, 6), (8, 5, 10, 6)]; CH = {}; WALKED = {}; FOUND = {}; WAY = {}
AXIS = {'m': (0, 0), 'n': (0, 1), 'l': (1, 0), 'h': (1, 1), 'u': (2, 0), 'w': (2, 1)}          # one halving: which parameter (e, s, v), lower or upper half
KIND = {'a': 0, 'b': 1, 'c': 2, 'd': 'H'}          # chart of a record: weight 0, 1, 2, or weight 0 with the other form of the exclusion; capital letter = finer degrees
HEAD = {'1': 't0Big1: lower neck, second pass, cell {c} (e {b[0]}..{b[1]} v {b[2]}..{b[3]} q {b[4]}..{b[5]}, / 1024), part {p}, zeros {z}', '2': 'neckTop1: lower neck, cell e {b[0]}..{b[1]} v {b[2]}..{b[3]} slab {s} (/ 1024), whole cell, zeros {z}',
        '3': 't0Big1: strip of the lower neck, block {c} (e {b[0]}..{b[1]} v {b[2]}..{b[3]} q {b[4]}..{b[5]}, / 1024), part {p}, exclusion K_FW0H (routes S, D), zeros {z}'}


def ch(w, st):
    if (w, st) not in CH:
        if w == 'H': c = WH.chart(st, both=False); c.exs[0]['kinds'] = 'T0BW.KindsW0HU'
        else: c = CW.chart(w, st)
        CH[w, st] = c.kernels()
    return CH[w, st]


def newton(k, p, x):
    try: return k.KJ.zero(p, x)
    except np.linalg.LinAlgError: return x, np.inf


def step(k, p, q, x, n=8):
    """the solution x at p, followed along the straight line to q in n steps"""
    for j in range(1, n + 1):
        y, r = k.KJ.zero(p + (q - p) * j / n, x)
        if r < 1e-9: x = y
    y, r = k.KJ.zero(q, x)
    return y if r < 1e-9 else None


def weight(x, p, w, v):
    """unknowns of weight w at the point p -> weight v"""
    k = {0: p[0] * p[1], 1: 1., 2: p[0] * x[0]}; f = k[w] / k[v]; y = x.copy(); y[2], y[3], y[6] = x[2] * f, x[3] * f, x[6] / f; return y


def halve(at, how, c, k):
    """one halving further from the place at = (centre, half widths, solution): in 8 steps, or in 3 (24 when the solution is lost)"""
    if at is None: return None
    p, h, x = at; q, f = C.child(p, h, *AXIS[c]); y = step(k, p, q, x, how)
    if y is None and how == 3: y = step(k, p, q, x, 24)
    return None if y is None else (q, f, y)


def walk(k, p0, H0, x0, path, g, key):
    """down the halvings of path: the first g in 8 steps each (in another order of the axes when the solution is lost), the later ones in 3 (24 when it is lost).
    WALKED keeps every place that was reached in this cell (key names the start): leaves with a common beginning of their paths share it"""
    def go(od, given, tail):
        a = key + (od, given, tail)
        if a not in WALKED:
            i = given + len(tail); WALKED[a] = (p0.copy(), H0.copy(), x0) if i == 0 else halve(go(od, given, tail[:-1]), 8 if i <= 2 else 3, tail[-1], k) if tail else halve(go(od[:-1], given - 1, ''), 8, od[-1], k)
        return WALKED[a]
    got = None
    for od in [path[:g]] + [''.join(sorted(path[:g], key=lambda c: q.index(AXIS[c][0]))) for q in ((2, 0, 1), (0, 2, 1), (1, 2, 0))]:
        if go(od, g, '') is not None: got = od; break
    return None if got is None else go(got, g, path[g:])


def start(way, z, kd, cell, V, p0, H0, whole, path):
    """start value of solution z in the chart kd: way = number of halvings in 8 steps, or T, S: from data/starts (S: followed in weight 0)"""
    to = 0 if kd == 'H' else kd
    if way in ('T', 'S'):
        w, x = STARTS[cell, z]; x = x.copy(); g = len(path)
        if way == 'S':
            if w: f = x[0] / p0[1] if w == 2 else 1 / (p0[0] * p0[1]); x[2], x[3], x[6] = x[2] * f, x[3] * f, x[6] / f
            w, k = 0, ch('H', STS[0])
        else: k = ch(w, STS[0])
        x, e = k.KJ.zero(p0, np.concatenate([x, [1 / 3.0]]))
    else:
        P = V[z]
        if whole: return p0, H0, L.to_ck(CW.WT[kd], P, tuple(p0))
        a = np.sqrt(abs(P[2] / P[0]) * abs(P[3] / P[1])); size = {0: p0[0] * p0[1], 1: 1., 2: abs(P[0])}; w = min((0, 1, 2), key=lambda u: abs(np.log(a / size[u]))); k = ch(w, STS[0]); x, e = newton(k, p0, L.to_ck(CW.WT[w], P, tuple(p0))); g = way
    if not e < 1e-9: return None
    r = walk(k, p0, H0, x, path, g, (cell, z, way in ('T', 'S') and way, w)); return None if r is None else (r[0].copy(), r[1].copy(), weight(r[2], r[0], w, to))


def write(mod, doc, recs, whole):
    kd0, st0 = recs[0][1], recs[0][3]; Q = [dict(res=dict(r, U=recs[0][2]['U']), J=CW.packs(0 if w == 'H' else w, st)[1], V='VH' if w == 'H' else 'V4', label=z, ch=ch(w, st), ex=ch(w, st).exs[0], mF=5) for z, w, r, st in recs]
    f = [OUT + '/' + m.replace('.', '/') + '.lean' for m in (mod, mod + 'Facts')]
    for x in f:
        if os.path.exists(x): os.remove(x)
    with contextlib.redirect_stdout(io.StringIO()): LG.leaf(OUT, mod, ch(0, st0) if whole else Q[0]['ch'], Q, 'T0BW.KindsW0HU' if kd0 == 'H' else CW.KIN, CW.packs(0, st0)[0], doc)
    return hashlib.sha256(open(f[0], 'rb').read()).hexdigest()[:16]


def box(q):
    lo, hi = np.array([q[0] / 1024, (q[4] / 1024) ** 4, q[2] / 1024]), np.array([q[1] / 1024, (q[5] / 1024) ** 4, q[3] / 1024]); return (lo + hi) / 2, (hi - lo) / 2


def name(row):
    pk, cell, part, tail, form = row[:5]; return 'NT%s.%s%s%s' % (pk, cell, '' if form == '2' else 'P' + ('' if part in ('-', 'whole') else part), tail)


def leaf(row, V):
    pk, cell, part, tail, form, recs, arith, way, sm = row; b = CELLS[cell]; whole = form == '2'; q = [float(x) for x in b]; path = '' if part in ('-', 'whole') else part; mod = name(row)
    p0, H0 = box(q)
    R = [(r[:-1], KIND[r[-1].lower()], STS[r[-1].isupper()]) for r in recs.split(' ')]; doc = HEAD['1' if form == '4' else form].format(c=cell[1:] if form == '4' else cell, b=b, p=path or 'whole', s=int((q[4] + 1) / 32), z=' '.join(r[0] for r in R)); n = len(path)
    ways = [0] if whole else [way] if way in ('T', 'S') else [int(way)] if way.isdigit() else [0, n] + list(range(n - 1, 2, -1)); var = [[] for _ in R]; tried = set()
    if len(ways) > 1: ways.sort(key=lambda g: -FOUND.get((pk, cell, path[:g] if g < n else 'n'), 0))          # first the places that were right for other leaves of this cell
    if ',' in way: ways = [tuple(int(g) for g in way.split(','))]          # a place of its own for each solution
    def test(ix):
        if ix in tried: return False
        tried.add(ix); s = write(mod, doc, [(R[i][0], R[i][1], var[i][j][1], R[i][2]) for i, j in enumerate(ix)], whole); return ANY or s == sm
    def found(wy):
        WAY[mod] = wy if not isinstance(wy, tuple) else ','.join(str(g) for g in wy)
        for g in () if wy in ('T', 'S') else set(wy) if isinstance(wy, tuple) else (wy,): a = pk, cell, path[:g] if g < n else 'n'; FOUND[a] = FOUND.get(a, 0) + 1
    for wy in ways:
        ix = []
        for i, (z, kd, st) in enumerate(R):
            s = start(wy[i] if isinstance(wy, tuple) else wy, z, kd, cell, V, p0, H0, whole, path)
            if s is None: break
            sig = np.asarray(s[2], complex).tobytes(); j = next((j for j, v in enumerate(var[i]) if v[0] == sig), None)
            if j is None:
                r, t, _ = C.solve(ch(kd, st), s[0], s[1], s[2], np.concatenate([s[2][:2], [1 / 3.0]]))
                if r is None: break
                var[i].append((sig, r, wy)); j = len(var[i]) - 1
            ix.append(j)
        if len(ix) == len(R) and test(tuple(ix)): found(wy); return mod, True
    if all(var) and len(R) > 1:
        for ix in itertools.islice(sorted(itertools.product(*[range(len(v)) for v in var]), key=sum), 200):
            if test(tuple(ix)): found(tuple(var[i][j][2] for i, j in enumerate(ix))); return mod, True
    return mod, False


table = lambda f: (l.rstrip('\n').split('\t') for l in subprocess.run(['zstd', '-dcq', data + '/' + f], stdout=subprocess.PIPE, text=True, check=True).stdout.splitlines()[1:])
J = [l.rstrip('\n').split('\t') for l in open(rows)]; need = {r[1] for r in J}; CELLS = {a[0]: a[1:7] for a in table('cells.tsv.zst') if a[0] in need}; STARTS = {}
if any(r[7] in ('T', 'S') for r in J): STARTS = {(a[0], a[1]): (int(a[2]), np.array([complex(float(a[3 + 2 * i]), float(a[4 + 2 * i])) for i in range(7)])) for a in table('starts.tsv.zst') if a[0] in need}
if any(r[7] not in ('T', 'S') for r in J): L.setup()
last = V = None; bad = 0
with open(LEFT, 'w') as lf:
    for r in sorted(J, key=lambda r: r[1]):
        if last != r[1]:
            WALKED.clear(); last = r[1]; V = None
        if r[7] not in ('T', 'S') and V is None: V = L.common(tuple(box([float(x) for x in CELLS[r[1]]])[0]))
        try: m, ok = leaf(r, V)
        except Exception as e: m, ok = r[1] + ' ' + repr(e)[:120], False
        if not ok:          # no text stays that has not the sum of the table
            bad += 1; lf.write('\t'.join(r) + '\n')
            for x in (name(r), name(r) + 'Facts'):
                p = OUT + '/' + x.replace('.', '/') + '.lean'
                if os.path.exists(p): os.remove(p)
        print(m, 'right sum' if ok and not ANY else 'written' if ok else 'not yet')
