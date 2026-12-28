"""From trees of blocks to the Lean files of the packages DG16 .. DG31. HEAD: the names of the programs that wrote the files first; they stand in the heads."""
import math
import sys
from array import array
sys.set_int_max_str_digits(0)
O = 1 << 64
NB = [4294967296, 6074001000, 8589934592, 12148002000, 17179869184, 24296004000, 34359738368, 48592008000, 68719476736, 97184015999,
      137438953472, 194368031998, 274877906944, 388736063997, 549755813888, 777472127994, 1099511627776]
WALK = {  # light import, function, import of the end files, lemma
    '6': ('ScWalk.LeafV6', 'ScWalk.V2.walk6', 'ScWalk.SndV7', 'ScWalk.V2.KBS2.of_walk6'),
    'G4': ('Kap8L1.DNWalkG4', 'Kap8L1.DNG.walkG4', 'Kap8L1.DNSndG5', 'Kap8L1.DNG.KBS2_of_walkG4'),
    'N': ('PairForm1.DirN.WalkV1', 'PairForm1.DirN.walkN', 'PairForm1.DirN.SndV7', 'PairForm1.DirN.KBS2_of_walkN')}
WHO = '2026-12-23'
HEAD = {'G4': 'gen_h_v7.py (linear, pieces by price, modules per root tree; walk Kap8L1.DNG.walkG4; half open tiles, tile2)',
        'N': 'gen_h_v12.py (pieces by price, modules per root tree, octree pieces, leaf N, external corner pieces; walk PairForm1.DirN.walkN; half open tiles, tile2)',
        'light6': 'gen_h_v3.py (linear; P pieces ScWalk.V2.walk6, M pieces later; half open tiles, tile2)',
        'H6': 'gen_h_v5.py (linear, split end modules; walk ScWalk.V2.walk6; half open tiles, tile2)'}
LMAX, PMOD, WMAX, WMOD, CHUNK = 1000, 5000, 2000, 20000, 1200     # leaves a piece, leaves a file, price of a piece, price of a file, pieces of an end file
PRICE = {25: 1, 26: 10, 27: 10, 28: 70, 29: 10, 30: 5, 31: 5, 24: 250}
HDR = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
OPN = ['', 'open ScWalk.V2 Kap8L1.DN ZetaCL1 ZetaCL1.Leaf GBC127A1.TH3', '']


def ends_of(x):
    """'a:b' = [2^a, 2^b] in units of 2^-64, rounded outwards (a < -60: from 0); also the token of the name"""
    tok = lambda e: ('%g' % abs(e)).replace('.', 'p')
    a, b = (float(y) for y in x.split(':'))
    lo = 0 if a < -60 else math.floor(2.0 ** (a + 64)); hi = math.ceil(2.0 ** (b + 64))
    return lo, hi, ('z%s' % tok(b)) if a < -60 else ('e%s_%s' % (tok(a), tok(b)))


def tile_of(prefix, specs):
    E, t = [], []
    for x in specs:
        lo, hi, k = ends_of(x); E += [lo, hi]; t.append(k)
    return E, prefix + '_'.join(t)


def rootblk(E, t):
    a = 2 * O if t & 1 else O
    return list(E) + [a, a + O, 2 * O, 3 * O, O, 3 * O, O, 3 * O]


def half(B, v, up):
    B = list(B); i = 2 * (v - 1); m = (B[i] + B[i + 1]) // 2; B[i if up else i + 1] = m; return B


num = lambda B: ' '.join(map(str, B))


def pieces_of(N, nl, E, t, wmax, price=PRICE, few=None):
    """tree (integer N, lowest bit first, nl leaves) -> (top, P); P = [(block, code, leaves, price)], top = nested [cut, lower, upper] / number of the piece;
    few: a piece with an end block of number 24 or 26 has at most so many end blocks"""
    s = bin(N)[2:][::-1]; n = len(s) - 1
    bits = lambda a, k: int(s[a:a + k][::-1], 2)

    def leaf(pos):          # pos = first bit after the three zero bits; -> (length, price)
        k, p = bits(pos, 3), bits(pos + 3, 5)
        if p < 24: return (56 if k == 0 else 8), 1
        if p == 25: return (157, 2) if k == 4 else (8, 1)
        if p == 26: return (12 if k == 0 else 8), price[26]
        if p in (27, 28): return 24 + bits(pos + 8, 16), price[p]
        if p == 31: return 15, price[31]
        return 13, price[p]
    nc = nl - 1; END = array('q', bytes(8 * max(nc, 1))); CNT = array('q', bytes(8 * max(nc, 1))); WG = array('q', bytes(8 * max(nc, 1))); SP = bytearray(max(nc, 1)); sp = lambda pos: few is not None and bits(pos + 3, 5) in (24, 26)
    st = []; pos = 0; k = 0
    while True:
        v = bits(pos, 3)
        if v:
            st.append([k, 0, 0, 0, 0]); k += 1; pos += 3; continue      # number of the cut, children done, leaves, price, special
        L, wl = leaf(pos + 3); f = sp(pos + 3); pos += 3 + L; c, w = 1, wl
        while st:
            fr = st[-1]; fr[1] += 1; fr[2] += c; fr[3] += w; fr[4] |= f
            if fr[1] < 2: break
            st.pop(); END[fr[0]] = pos; CNT[fr[0]] = fr[2]; WG[fr[0]] = fr[3]; SP[fr[0]] = fr[4]; c, w, f = fr[2], fr[3], fr[4]
        if not st: break
    assert pos == n and k == nc, ('tree', pos, n, k, nc)

    def info(p, kk):
        if bits(p, 3) == 0:
            L, wl = leaf(p + 3); return p + 3 + L, 1, wl
        return END[kk], CNT[kk], WG[kk]
    P = []; stack = [(0, 0 if bits(0, 3) else -1, rootblk(E, t), None)]; res = []
    while stack:
        p, kk, B, tag = stack.pop()
        if tag is not None:
            hi = res.pop(); lo = res.pop(); res.append([tag, lo, hi]); continue
        e, c, w = info(p, kk)
        if c == 1 or (c <= LMAX and w <= wmax and (few is None or c <= few or not SP[kk])):
            P.append((B, int((s[p:e] + '1')[::-1], 2), c, w)); res.append(len(P) - 1); continue
        v = bits(p, 3); lp = p + 3; lk = kk + 1 if bits(lp, 3) else -1
        le, lc, _ = info(lp, lk); up = le; uk = kk + lc if bits(up, 3) else -1
        stack += [(None, None, None, v), (up, uk, half(B, v, 1), None), (lp, lk, half(B, v, 0), None)]
    assert len(res) == 1 and sum(x[2] for x in P) == nl
    return res[0], P


def shift(x, off):
    return x + off if isinstance(x, int) else [x[0], shift(x[1], off), shift(x[2], off)]


def octree(parts, E, t, wmax):
    """a root tree given in eighths of eighths: parts = {path: (N, leaves)}, path = tuple of 0 .. 7 (bit i = upper half of mass i)"""
    P = []

    def node(path, Eb):
        if path in parts:
            N, nl = parts[path]; tk, Pk = pieces_of(N, nl, Eb, t, wmax); off = len(P); P.extend(Pk); return shift(tk, off)
        c = []
        for k8 in range(8):
            Ek = list(Eb)
            for i in range(3):
                m = (Eb[2 * i] + Eb[2 * i + 1]) // 2; Ek[2 * i if k8 >> i & 1 else 2 * i + 1] = m
            c.append(node(path + (k8,), Ek))
        return [1, [2, [3, c[0], c[4]], [3, c[2], c[6]]], [2, [3, c[1], c[5]], [3, c[3], c[7]]]]
    top = node((), list(E)); return top, P


def end_files(cl, name, E, t, tag, top, P, where, W, gen):
    """the end files of one root tree: theorem root, for more than CHUNK pieces from parts C0, C1, .. with theorem c"""
    PK = 'DG%d' % cl; ch = t // 2; B0 = rootblk(E, t); npc = {}

    def count(x):
        if isinstance(x, int): return 1
        k = id(x)
        if k not in npc: npc[k] = count(x[1]) + count(x[2])
        return npc[k]

    def body(x, B, s, nj):
        if isinstance(x, tuple): return '%s.c' % x[1]
        if isinstance(x, int):
            assert P[x][0] == B, ('piece', x)
            s.append('theorem q%d : KBS2 %d %d %s := %s %s.p%d (by norm_num) (by norm_num)' % (x, cl, ch, num(B), W[3], where[x], x)); return 'q%d' % x
        a = body(x[1], half(B, x[0], 0), s, nj); b = body(x[2], half(B, x[0], 1), s, nj); nj[0] += 1; i = 2 * (x[0] - 1)
        s.append('theorem j%d : KBS2 %d %d %s := KBS2.cut%d %d %s %s' % (nj[0], cl, ch, num(B), x[0], (B[i] + B[i + 1]) // 2, a, b)); return 'j%d' % nj[0]

    def lights(x, acc):
        if isinstance(x, int): acc.add(where[x])
        elif isinstance(x, list): lights(x[1], acc); lights(x[2], acc)
        return acc
    tm = '%s.E.%s.%s' % (PK, name, tag); chunks = []

    def part(x, B):
        if isinstance(x, int) or count(x) <= CHUNK:
            cm = '%sC%d' % (tm, len(chunks)); chunks.append((cm, x, B)); return ('C', cm)
        return [x[0], part(x[1], half(B, x[0], 0)), part(x[2], half(B, x[0], 1))]

    def one(m, imps, what, x, B, thm):
        s = ['import %s' % i for i in [W[2]] + imps] + HDR + ['/-! # %s (%s; generated by %s): %s. -/' % (m, WHO, gen, what), '', 'namespace %s' % m] + OPN
        r = body(x, B, s, [0]); s += ['theorem %s : KBS2 %d %d %s := %s' % (thm, cl, ch, num(B), r), '', 'end %s' % m, '']; return m, '\n'.join(s)
    if count(top) <= CHUNK:
        yield one(tm, sorted(lights(top, set())), 'tree %d of the tile C%d.%s (%d pieces)' % (t, cl, name, count(top)), top, B0, 'root'); return
    up = part(top, B0)
    for cm, x, B in chunks:
        yield one(cm, sorted(lights(x, set())), 'part of tree %d of the tile C%d.%s (%d pieces)' % (t, cl, name, count(x)), x, B, 'c')
    yield one(tm, [cm for cm, _, _ in chunks], 'tree %d of the tile C%d.%s from %d parts' % (t, cl, name, len(chunks)), up, B0, 'root')


def light_file(cl, m, W, gen, what, rows):
    s = ['import %s' % W[0], '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', '/-! # %s (%s; generated by %s): light module of %s. -/' % (m, WHO, gen, what), '', 'namespace %s' % m, '']
    s += ['theorem p%d : %s true %d %d 400 %s %d = 1 := by decide +kernel' % (i, W[1], cl, ch, num(B), N) for i, ch, B, N in rows]
    return m, '\n'.join(s + ['', 'end %s' % m, ''])


def statement(cl, name, E, em, r):
    """the theorem of a box from its six root theorems r"""
    return ['theorem hroots : ∀ ch, ch < 3 → KBS2 %d ch %s ∧ KBS2 %d ch %s := by' % (cl, num(rootblk(E, 0)), cl, num(rootblk(E, 1))),
            '  intro ch h', '  interval_cases ch'] + ['  · exact ⟨%s, %s⟩' % (r[2 * k], r[2 * k + 1]) for k in range(3)] + ['',
            '/-- **Tile C%d.%s**: no rank-2 core of class %d with sorted masses in the half open box (unit `2^-64`). -/' % (cl, name, cl),
            'theorem direct : ∀ d : NkData, NkCore d → Monotone d.m4 → Tile %s (muOf d.m4) →' % num(E),
            '    ∀ (c a b : ℂ) (σ : Fin 4 → Fin 4 → ℂ) (ζ : Fin 4 → ℂ), Rank2Chart2 d.m4 d.Z d.W d.P c a b σ ζ → SigOK %d σ → False :=' % cl,
            '  tile2 hroots', '', 'end %s' % em, '', '#print axioms %s.direct' % em, '']


def box_file(cl, name, E, tags, leaves, npieces, W, gen):
    """the statement about one box of masses, from its six root trees"""
    em = 'DG%d.E.%s' % (cl, name); ends = num(E); T = ['%s.%s' % (em, x) for x in tags]
    s = ['import %s' % m for m in [W[2]] + T] + HDR + [
        '/-! # %s (%s; generated by %s): TILE C%d.%s = the half open mass box l_j < 2^64 mu_j <= u_j, ends %s' % (em, WHO, gen, cl, name, ends),
        '(unit 2^-64); six root trees (%d leaves, %d pieces) in the modules %s.T0 .. T5; `direct` by ScWalk.V2.tile2. -/' % (leaves, npieces, em), '', 'namespace %s' % em] + OPN
    return em, '\n'.join(s + statement(cl, name, E, em, ['%s.root' % x for x in T]))


def by_tree(cl, specs, t, suffix, walk, parts):
    """hard classes: all files of ONE root tree; parts = {(): (N, leaves)} or eighths; yields (module, text), last ('', (leaves, pieces))"""
    E, name = tile_of('H', specs); W, gen, tag = WALK[walk], HEAD[walk], 'T%d%s' % (t, suffix)
    top, P = pieces_of(*parts[()], E, t, WMAX) if () in parts else octree(parts, E, t, WMAX)
    groups, cur, c, w = [], [], 0, 0
    for i, p in enumerate(P):
        if cur and (c + p[2] > PMOD or w + p[3] > WMOD): groups.append(cur); cur, c, w = [], 0, 0
        cur.append(i); c += p[2]; w += p[3]
    groups.append(cur); where = {}
    for g, G in enumerate(groups):
        m = 'DG%d.L.%s.%sP%d' % (cl, name, tag, g)
        for i in G: where[i] = m
        yield light_file(cl, m, W, gen, 'tree %d of the tile C%d.%s (%d pieces, %d leaves, weight %d)' % (t, cl, name, len(G), sum(P[i][2] for i in G), sum(P[i][3] for i in G)), [(i, t // 2, P[i][0], P[i][1]) for i in G])
    yield from end_files(cl, name, E, t, tag, top, P, where, W, gen)
    yield '', (sum(p[2] for p in P), len(P))


def by_tile(cl, specs, kind, trees):
    """easy classes (kind H6) and the box beside them (kind M6): the light files run through the six root trees of a box; trees = [(N, leaves)] * 6"""
    E, name = tile_of(kind[0], specs); W = WALK['6']; P, tops, chart = [], [], []
    for t, (N, nl) in enumerate(trees):
        tp, Pt = pieces_of(N, nl, E, t, float('inf')); tops.append(shift(tp, len(P))); P += Pt; chart += [t // 2] * len(Pt)
    groups, cur, c = [], [], 0
    for i, p in enumerate(P):
        if cur and c + p[2] > PMOD: groups.append(cur); cur, c = [], 0
        cur.append(i); c += p[2]
    groups.append(cur); where = {}
    for g, G in enumerate(groups):
        m = 'DG%d.L.%s.P%d' % (cl, name, g)
        for i in G: where[i] = m
        yield light_file(cl, m, W, HEAD['light6'], 'the tile C%d.%s (%d pieces, %d leaves, no number 24 / 26)' % (cl, name, len(G), sum(P[i][2] for i in G)), [(i, chart[i], P[i][0], P[i][1]) for i in G])
    leaves = sum(x[1] for x in trees)
    if kind == 'H6':
        for t in range(6): yield from end_files(cl, name, E, t, 'T%d' % t, tops[t], P, where, W, HEAD[kind])
        yield box_file(cl, name, E, ['T%d' % t for t in range(6)], leaves, len(P), W, HEAD[kind]); return
    em = 'DG%d.E.%s' % (cl, name); nj = [0]          # kind M6: one end file for the whole box
    s = ['import %s' % m for m in [W[2]] + ['DG%d.L.%s.P%d' % (cl, name, g) for g in range(len(groups))]] + HDR + [
        '/-! # %s (%s; generated by %s): TILE C%d.%s = the half open mass box l_j < 2^64 mu_j <= u_j, ends %s' % (em, WHO, HEAD['light6'], cl, name, num(E)),
        '(unit 2^-64); six root trees (%d leaves) in %d pieces (0 with number 24 / 26); `direct` by ScWalk.V2.tile2. -/' % (leaves, len(P)), '', 'namespace %s' % em] + OPN
    s += ['theorem q%d : KBS2 %d %d %s := %s %s.p%d (by norm_num) (by norm_num)' % (i, cl, chart[i], num(p[0]), W[3], where[i], i) for i, p in enumerate(P)]

    def join(x, B, ch):
        if isinstance(x, int): assert P[x][0] == B, ('piece', x); return 'q%d' % x
        a = join(x[1], half(B, x[0], 0), ch); b = join(x[2], half(B, x[0], 1), ch); nj[0] += 1; i = 2 * (x[0] - 1)
        s.append('theorem j%d : KBS2 %d %d %s := KBS2.cut%d %d %s %s' % (nj[0], cl, ch, num(B), x[0], (B[i] + B[i + 1]) // 2, a, b)); return 'j%d' % nj[0]
    for t in range(6):
        r = join(tops[t], rootblk(E, t), t // 2); s.append('theorem t%d : KBS2 %d %d %s := %s' % (t, cl, t // 2, num(rootblk(E, t)), r))
    yield em, '\n'.join(s + [''] + statement(cl, name, E, em, ['t%d' % t for t in range(6)]))
