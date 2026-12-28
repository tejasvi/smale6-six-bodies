#!/usr/bin/env python3
"""write_tube.py MODULE OUT        writes the Lean text of one module of an escape tube to OUT/MODULE.lean, byte for byte: WUD_<tube>, WXD_<tube> (its tiles), WUC_<tube>_<number>, WXC_<tube>_<number> (the tests of its tiles, 60 a file),
                                WNP_<row>, WXP_<row>, WXK_<row>, H2EKT_<row> (the four tubes of a row together, write_rows.py)
write_tube.py ALL OUT [LANES]   writes all of them (some seven processor hours), several side by side
write_tube.py TESTS OUT [LANES] writes the files of tests and of rows alone (some minutes)

A tube is a list of tiles.  A tile covers a box: an interval of the parameter x2, a rectangle of the complex parameter h, and seven
complex boxes W[0..6] for the seven unknowns.  All numbers are integers in units of 2^-36.  There are two kinds: tiles T of the tube
and tiles F on a face between two of them or on its edge.  The tables keep the boxes x2, h, W of the tiles T, and for a tile F only
x2, h and the numbers of the one or two tiles T beside it.  Everything else in the text follows, by whole-number interval arithmetic
and one inverse of a 7 x 7 matrix a tile:
  centre     the midpoints of the boxes, rounded down;
  R          the inverse of the matrix of midpoints of the slope intervals SA over the box, rounded to whole units;
  image      the box that the interval Newton step of the tile gives over a part of x2 and h;
  Z          of a tile T: its image over its own box, with a margin of one percent and 64 units; of a tile F: W itself;
  W          of a tile F: the image of the tile T beside it over the face (or the hull of the two images), with 5 percent and 256 units;
  the packed value of a tile: 105 intervals (7 values F, 7 + 42 coefficients AX and CN, 49 slopes SA), 420 numbers of 64 bits.
The tests of a tile follow from the places of the tiles and faces (function links) and a small table, rows.tsv.xz.
Only the standard library of Python is used.  The inverse is computed in plain double arithmetic in a fixed order, so every machine
gives the same digits."""
import sys, os, json, lzma, bisect
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); SC = 1 << 36
sys.path[:0] = [HERE]

def build(steps):
    """the four evaluation programs of a system of equations (steps.json: WUD, WUC; steps_x.json: WXD, WXC, where x2 and x3 change places) as one Python function each (every step works on a box: re low, re high, im low, im high)"""
    G = json.load(open(os.path.join(HERE, steps))); out = {}
    for g, (steps, res) in G.items():
        c = ['def f(e):']; b = lambda i: ('a%d' % i, 'b%d' % i, 'c%d' % i, 'd%d' % i)
        for i, s in enumerate(steps):
            t = ','.join(b(i))
            if s[0] == 'v': c.append(' %s=e[%d]' % (t, s[1]))
            elif s[0] == 'z': c.append(' %s=%d,%d,0,0' % (t, s[1] * SC, s[1] * SC))
            elif s[0] == 'i': c.append(' %s=0,0,%d,%d' % (t, SC, SC))
            elif s[0] == 'half': x = b(s[1]); c.append(' %s=%s>>1,(%s+1)>>1,%s>>1,(%s+1)>>1' % ((t,) + x))
            elif s[0] == 'add': x, y = b(s[1]), b(s[2]); c.append(' %s=%s' % (t, ','.join('%s+%s' % p for p in zip(x, y))))
            elif s[0] == 'mul':
                x, y = b(s[1]), b(s[2]); M = SC - 1
                for n, (p, q, r, u) in (('p', (x[0], x[1], y[0], y[1])), ('q', (x[2], x[3], y[2], y[3])), ('r', (x[0], x[1], y[2], y[3])), ('s', (x[2], x[3], y[0], y[1]))):
                    c.append(' g=%s*%s;h=%s*%s;j=%s*%s;k=%s*%s;%sl=min(g,h,j,k)>>36;%sh=(max(g,h,j,k)+%d)>>36' % (p, r, p, u, q, r, q, u, n, n, M))
                c.append(' %s=pl-qh,ph-ql,rl+sl,rh+sh' % t)
            else: raise ValueError(s)
        c.append(' return [%s]' % ','.join('(%s)' % ','.join(b(i)) for i in res)); d = {}; exec('\n'.join(c), d); out[g] = d['f']
    return out
EV, SYSTEMS = None, {}
def use(frame):
    """the system of equations of the tubes with this frame"""
    global EV; f = 'steps_x.json' if frame == '4' else 'steps.json'
    if f not in SYSTEMS: SYSTEMS[f] = build(f)
    EV = SYSTEMS[f]

def mul(x, y):
    def lo_hi(a, b, c, d):
        g, h, j, k = a * c, a * d, b * c, b * d
        return min(g, h, j, k) >> 36, (max(g, h, j, k) + SC - 1) >> 36
    p, q, r, s = lo_hi(x[0], x[1], y[0], y[1]), lo_hi(x[2], x[3], y[2], y[3]), lo_hi(x[0], x[1], y[2], y[3]), lo_hi(x[2], x[3], y[0], y[1])
    return p[0] - q[1], p[1] - q[0], r[0] + s[0], r[1] + s[1]
add = lambda x, y: (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])
sub = lambda x, y: (x[0] - y[1], x[1] - y[0], x[2] - y[3], x[3] - y[2])
point = lambda p: (p[0], p[0], p[1], p[1])
def total(v):
    a = v[0]
    for x in v[1:]: a = add(a, x)
    return a
def wider(c, f, e):
    wr = (c[1] - c[0]) * f + e; wi = (c[3] - c[2]) * f + e
    return int(c[0] - wr), int(c[1] + wr), int(c[2] - wi), int(c[3] + wi)

def inverse(A):
    """inverse of a complex 7 x 7 matrix (real and imaginary parts as doubles): elimination with the largest pivot of the column"""
    n = 7; M = [[A[i][k] for k in range(n)] + [(1.0, 0.0) if i == k else (0.0, 0.0) for k in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: (abs(M[r][c][0]) + abs(M[r][c][1]), -r)); M[c], M[p] = M[p], M[c]; a, b = M[c][c]
        for r in range(c + 1, n):
            x, y = M[r][c]
            if x == 0.0 and y == 0.0: continue
            d = a * a + b * b; u = (x * a + y * b) / d; v = (y * a - x * b) / d; Mr, Mc = M[r], M[c]
            for k in range(c + 1, 2 * n):
                g, h = Mc[k]; s, t = Mr[k]; Mr[k] = (s - (u * g - v * h), t - (u * h + v * g))
    for k in range(n, 2 * n):
        for r in range(n - 1, -1, -1):
            s, t = M[r][k]
            for j in range(r + 1, n): u, v = M[r][j]; g, h = M[j][k]; s, t = s - (u * g - v * h), t - (u * h + v * g)
            a, b = M[r][r]; d = a * a + b * b; M[r][k] = ((s * a + t * b) / d, (t * a - s * b) / d)
    return [row[n:] for row in M]

class Tile:
    """a tile with its boxes and what follows from them"""
    def __init__(self, x2, h, W, own, fix=()):
        self.x2, self.h, self.W = x2, h, W; self.px = (x2[0] + x2[1]) // 2; self.ph = ((h[0] + h[1]) // 2, (h[2] + h[3]) // 2); self.z = [((w[0] + w[1]) // 2, (w[2] + w[3]) // 2) for w in W]
        P, H, z = (self.px, self.px, 0, 0), point(self.ph), [point(p) for p in self.z]; self.zc = z
        SA = EV['SA']([x2, W[0], h] + W[1:] + z[1:] + [z[0], x2, h])
        self.R = [[(round(v[0] * SC), round(v[1] * SC)) for v in row] for row in inverse([[((s[0] + s[1]) / 2 / SC, (s[2] + s[3]) / 2 / SC) for s in SA[7 * m:7 * m + 7]] for m in range(7)])]
        for i, d in fix: r = self.R[i // 14]; v = list(r[i // 2 % 7]); v[i % 2] += d; r[i // 2 % 7] = tuple(v)
        rest = z[1:] + z[1:] + [z[0], P, H]; self.V = EV['F']([P, z[0], H] + rest) + EV['AX']([x2, z[0], H] + rest) + EV['CN']([x2, z[0], H] + rest) + SA; self.M = None
        self.Z = [wider(b, .01, 64) for b in self.image(x2, h)] if own else W
    def image(self, x2, h):
        """the image over the part x2, h of the tile: z - R F - (R AX dx + sum of R C_n dh^n) + (1 - R SA)(W - z)"""
        z, V = self.zc, self.V
        if self.M is None:      # what does not depend on the part
            self.M = []
            for i in range(7):
                r = [point(p) for p in self.R[i]]; dot = lambda c: total([mul(r[k], V[c + k]) for k in range(7)])
                self.M.append((sub(z[i], dot(0)), dot(7), [dot(14 + 7 * n) for n in range(6)],
                    total([mul(sub((SC, SC, 0, 0) if i == k else (0, 0, 0, 0), total([mul(r[m], V[56 + 7 * m + k]) for m in range(7)])), sub(self.W[k], z[k])) for k in range(7)])))
        dx, dh = sub(x2, (self.px, self.px, 0, 0)), sub(h, point(self.ph)); pw = [dh]
        for _ in range(5): pw.append(mul(pw[-1], dh))
        return [add(sub(a, add(mul(b, dx), total([mul(c[n], pw[n]) for n in range(6)]))), e) for a, b, c, e in self.M]

def face(x2, h, sides, fix=()):
    """the tile F on the face x2, h beside the tiles in sides"""
    I = sides[0].image(x2, h)
    if len(sides) == 2: I = [(min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])) for a, b in zip(I, sides[1].image(x2, h))]
    return Tile(x2, h, [wider(b, .05, 256) for b in I], False, fix)

box = lambda v: 'CBall.mk (%d) (%d) (%d) (%d)' % tuple(v)
pair = lambda v: '((%d), (%d))' % tuple(v)
def lines(name, t):
    n = 0; v = 'V' + (name[1:] if name[0] == 'T' else name)
    for k, x in enumerate(x for b in t.V for x in b): n |= (x + (1 << 63)) << (64 * k)
    return ['noncomputable def %s : TTile := ⟨%s, %s, (%d), %s, [%s], [%s], [%s], [%s]⟩' % (name, box(t.x2), box(t.h), t.px, pair(t.ph), ', '.join(map(pair, t.z)), ', '.join('[%s]' % ', '.join(map(pair, r)) for r in t.R), ', '.join(map(box, t.W)), ', '.join(map(box, t.Z))),
            'noncomputable def P%s : Nat := 0x%x' % (v, n), 'noncomputable def %s : TVals := decValsOnly P%s' % (v, v)]

def text(line):
    """the whole text from one line of a table: name, number of the frame, table, ends of x2, tiles, corrections.  A tile T: 'T' (next step) or 't' (same step, next part), x2 (2 numbers), h (4), and for the seven boxes W low end and width of
    the real and of the imaginary part, 28 numbers, each given as the difference to the tile T before it.  A tile F: 'F', x2 (2), h (4), one or two numbers of tiles T.
    Corrections: tile:number:difference, where a number of R was rounded to the other side when the text was made"""
    name, frame, table, a, b, body, more = line.rstrip('\n').split('\t'); fix = {}; n = 0; use(frame)
    for c in more.split(',') if more else (): i, q, d = map(int, c.split(':')); fix.setdefault(i, []).append((q, d))
    arm = {'rp': 're+', 'rm': 're-', 'ip': 'im+', 'im': 'im-'}[name[-2:]]; T = []; out = []; k, j, f, last = -1, 0, 0, [0] * 28
    for s in body.split(';'):
        c, *v = s.split(' '); v = [int(x) for x in v]; x2, h = (v[0], v[1], 0, 0), tuple(v[2:6])
        if c == 'F': out += lines('F%d' % f, face(x2, h, [T[i] for i in v[6:]], fix.get(n, ()))); f += 1; n += 1; continue
        last = [p + q for p, q in zip(last, v[6:])]; T.append(Tile(x2, h, [(last[i], last[i] + last[i + 1], last[i + 2], last[i + 2] + last[i + 3]) for i in range(0, 28, 4)], True, fix.get(n, ()))); n += 1
        k, j = (k + 1, 0) if c == 'T' else (k, j + 1); out += lines('T%d_%d' % (k, j), T[-1])
    return open(os.path.join(HERE, 'frame%s.txt' % frame), encoding='utf-8').read().replace('%NAME%', name).replace('%TABLE%', table).replace('%ROW%', str(int(name.split('_')[-2]))).replace('%FROM%', a).replace('%TO%', b).replace('%ARM%', arm).replace('%TILES%', '\n'.join(out))

def links(arm, T, F, by_part):
    """What is tested at the tiles, in the order of the text: a list for every tile T and one for every tile F, of entries [kind, x2, h, target].  T: (step, part, x2, h), F: (x2, h).
    In: on the face x2, h the image of the tile lies in the box W of the target.  Im: there the imaginary part of x3 is not zero.  Re: there the real part of x3 lies outside the two numbers of the row.
    The arm is gone through step by step: the two sides of the step along the arm; what of its near end the step before does not cover, and what of that step's far end this one does not cover; at the last step
    its far end (Re); then the common faces with the parts of the step before.  Afterwards the faces between the parts of one step.  A face is tested on the tile itself, or it is cut into 1, 2, 4 or 8 pieces with
    a tile F of its own each (between two tiles: one F for both, or one for each side of every piece).  Which of these it was is seen from the table: the next tile F that was not used yet lies on the face or not."""
    al, ac = (0, 2) if arm[0] == 'r' else (2, 0); LT, LF, steps = [[] for _ in T], [], []; x2 = lambda q: T[q][2]; low, high = (lambda q: T[q][3][ac]), (lambda q: T[q][3][ac + 1])
    for q, t in enumerate(T): steps.append([q]) if t[1] == 0 else steps[-1].append(q)
    def across(place, lo, hi): f = [0] * 4; f[al] = f[al + 1] = place; f[ac:ac + 2] = lo, hi; return f
    def side(q, top): f = list(T[q][3]); f[ac] = f[ac + 1] = f[ac + top]; return f
    def pieces(x, f, times):
        i = 0 if f[0] < f[1] else 2; w = f[i + 1] - f[i]; new = F[len(LF):]
        for n in (1, 2, 4, 8):
            P = [f[:i] + [f[i] + w * s // n, f[i] + w * (s + 1) // n] + f[i + 2:] for s in range(n) for _ in range(times)]
            if new[:len(P)] == [(x, g) for g in P]: return P
        return []
    def edge(q, f, kind):
        P = pieces(x2(q), f, 1)
        for g in P: LT[q].append(['In', x2(q), g, 'F%d' % len(LF)]); LF.append([[kind, x2(q), g, '']])
        if not P: LT[q].append([kind, x2(q), f, ''])
    def between(a, b, x, f):
        P = pieces(x, f, 2)
        for g, (p, q) in zip(P, [(a, b), (b, a)] * len(P)): LT[p].append(['In', x, g, 'F%d' % len(LF)]); LF.append([['In', x, g, name(q)]])
        if P: return
        if F[len(LF):len(LF) + 1] == [(x, f)]:
            LT[a].append(['In', x, f, 'F%d' % len(LF)]); LT[b].append(['In', x, f, 'F%d' % len(LF)]); LF.append([['In', x, f, name(a)], ['In', x, f, name(b)]])
        else: LT[a].append(['In', x, f, name(b)]); LT[b].append(['In', x, f, name(a)])
    name = lambda q: 'T%d_%d' % T[q][:2]; columns = [len({x2(q) for q in s}) for s in steps]            # a step has so many intervals of x2, and beside each other across the arm len(s) // columns parts of each
    old, before = [], None
    for k, s in enumerate(steps):
        n = columns[k]; parts = [s[m * n + j] for j in range(n) for m in range(len(s) // n)]; now = (min(map(low, s)), max(map(high, s))); h = T[s[0]][3]; near, far = (h[al], h[al + 1]) if arm[1] == 'p' else (h[al + 1], h[al])
        free = lambda q, u, i: (low(q), min(high(q), u[0])) if i == 0 else (max(low(q), u[1]), high(q))    # what of the end of part q lies below (0) or above (1) the interval u
        for q in parts:
            if low(q) == now[0]: edge(q, side(q, 0), 'Im')
            if high(q) == now[1]: edge(q, side(q, 1), 'Im')
            for lo, hi in [free(q, before, i) for i in (0, 1)] if old else []:
                if lo < hi: edge(q, across(near, lo, hi), 'Im')
        for q, i in [(q, i) for q in old for i in (0, 1)] if by_part else [(q, i) for i in (0, 1) for q in old]:
            lo, hi = free(q, now, i)
            if lo < hi: edge(q, across(near, lo, hi), 'Im')
        for q in parts if k == len(steps) - 1 else []: edge(q, across(far, low(q), high(q)), 'Re')
        for a in old:
            for b in parts:
                x, lo, hi = (max(x2(a)[0], x2(b)[0]), min(x2(a)[1], x2(b)[1])), max(low(a), low(b)), min(high(a), high(b))
                if x[0] < x[1] and lo < hi: between(a, b, x, across(near, lo, hi))
        old, before = parts, now
    for s, n in zip(steps, columns):
        for q, r in zip(s, s[n:]): between(q, r, x2(q), side(q, 1))
        for i, (q, r) in enumerate(zip(s, s[1:])):
            if (i + 1) % n: between(q, r, (x2(q)[1], x2(q)[1]), list(T[q][3]))
    return LT, LF

def entries(line, row):
    """a tube with its tests: name, frame, table, tiles T and faces F as in links, the lists of links for both, and the interval of the row.  row: its line in rows.tsv.xz: name, low number, width, for some arms the places in the
    list of all tests Im and Re of the tube (first those of the tiles T, then those of the tiles F) at which the real part was taken, though it is no end of the arm; two fields more for write_rows.py"""
    tube, frame, table, _, _, body, _ = line.rstrip('\n').split('\t'); arm = tube[-2:]; T, F = [], []; k, j = -1, 0
    for s in body.split(';'):
        c, *v = s.split(' '); v = [int(x) for x in v[:6]]
        if c == 'F': F.append((tuple(v[:2]), v[2:])); continue
        k, j = (k + 1, 0) if c == 'T' else (k, j + 1); T.append((k, j, tuple(v[:2]), v[2:]))
    lo, width, real = row.split('\t')[1:4]; real = {int(x) for p in real.split(' ') if p[:3] == arm + ':' for x in p[3:].split(',')}; LT, LF = links(arm, T, F, frame == '3')
    if len(LF) != len(F): sys.exit('the table of the tube does not fit: ' + tube)
    for i, e in enumerate([e for L in LT + LF for e in L if e[0] != 'In']):
        if i in real: e[0] = 'Re'
    return tube, frame, table, T, F, LT, LF, int(lo), int(lo) + int(width)

def tests(line, row):
    """the texts of the files WUC_<tube>_00, _01, .. (or WXC_..) from the line of the tube and the line of its row"""
    tube, frame, table, T, F, LT, LF, lo, hi = entries(line, row); out = []
    for n, L in [('T%d_%d' % t[:2], L) for t, L in zip(T, LT)] + [('F%d' % m, L) for m, L in enumerate(LF)]:
        own = ' %s V%s' % (n, n.lstrip('T')); s = ['chkVals TE1' + 'X' * (frame == '4') + own] + ['chkInZ' + own] * (n[0] == 'T')
        s += ['chkFace%s%s (%s) (%s)' % (kind, own, box(x + (0, 0)), box(h)) + {'In': ' ' + to, 'Im': '', 'Re': ' (%d) (%d)' % (lo, hi)}[kind] for kind, x, h, to in L]
        out.append('theorem %s_all : (%s) = true := by decide +kernel' % (n, ' && '.join(s)))
    head = open(os.path.join(HERE, 'tests%s.txt' % frame), encoding='utf-8').read().replace('%TUBE%', tube[4:]).replace('%TABLE%', table).replace('%ROW%', str(int(tube.split('_')[-2]))).replace('%ARM%', {'rp': 're+', 'rm': 're-', 'ip': 'im+', 'im': 'im-'}[tube[-2:]])
    return {'%sC_%s_%02d' % (tube[:2], tube[4:], n // 60): head.replace('%NUMBER%', '%02d' % (n // 60)).replace('%TESTS%', '\n'.join(out[n:n + 60])) for n in range(0, len(out), 60)}

ROWS = {}
def row(name):
    """the line of a row in rows.tsv.xz"""
    if not ROWS:
        with lzma.open(os.path.join(DATA, 'rows.tsv.xz'), 'rt', encoding='utf-8') as f: ROWS.update((l.split('\t', 1)[0], l) for l in f)
    return ROWS.get(name) or sys.exit('no such row in the tables: ' + name)

def find(name, n=1):
    """the line of a tube in the tables, or n lines from it on (the four tubes of a row stand together: im, ip, rm, rp)"""
    first = [l.rstrip('\n') for l in open(os.path.join(DATA, 'first_names.txt'))]; i = bisect.bisect_right(first, name) - 1
    if i >= 0:
        with lzma.open(os.path.join(DATA, 'tubes_%03d.tsv.xz' % i), 'rt', encoding='utf-8') as f:
            for l in f:
                if l.startswith(name + '\t'): return l if n == 1 else [l] + [next(f) for _ in range(n - 1)]
    sys.exit('no such module in the tables: ' + name)

def write(name, s, out):
    with open(os.path.join(out, name + '.lean'), 'w', encoding='utf-8', newline='\n') as f: f.write(s)
UNUSED = os.path.join(DATA, 'unused.txt')        # files of tests that would come out too, but that the proof does not use
def shard(a):
    """all texts of one part of a table: every row (four lines) whose number leaves the rest i when divided by k"""
    import write_rows
    table, out, what, i, k = a; n = 0; no = set(open(UNUSED).read().split())
    with lzma.open(table, 'rt', encoding='utf-8') as f: L = list(f)
    for q in range(4 * i, len(L), 4 * k):
        R = L[q:q + 4]; r = row(R[0].split('\t', 1)[0][4:-3])
        for m, s in ([(l.split('\t', 1)[0], text(l)) for l in R] if what == 'ALL' else []) + [x for l in R for x in tests(l, r).items() if x[0] not in no] + list(write_rows.texts(R, r).items()): write(m, s, out); n += 1
    return n

def one(m):
    """the text of one module"""
    if m[:4] in ('WUD_', 'WXD_'): return text(find(m))
    if m[:4] in ('WUC_', 'WXC_'): t = m[4:].rpartition('_')[0]; return tests(find(m[:2] + 'D_' + t), row(t[:-3])).get(m)
    import write_rows
    r = row(m.partition('_')[2]); return write_rows.texts(find(('WXD_' if r.split('\t')[4][0] == '3' else 'WUD_') + m.partition('_')[2] + '_im', 4), r).get(m)

if __name__ == '__main__':
    if len(sys.argv) not in (3, 4): sys.exit(__doc__)
    m, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
    if m not in ('ALL', 'TESTS'):
        s = one(m)
        if s is None: sys.exit('no such file: ' + m)
        write(m, s, out); sys.exit()
    import glob, multiprocessing
    parts = lambda f: 1 + os.path.getsize(f) // 400000
    work = [(f, out, m, i, parts(f)) for f in sorted(glob.glob(os.path.join(DATA, 'tubes_*.tsv.xz'))) for i in range(parts(f))]
    with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) == 4 else None) as P: print(sum(P.imap_unordered(shard, work)), 'texts written')
