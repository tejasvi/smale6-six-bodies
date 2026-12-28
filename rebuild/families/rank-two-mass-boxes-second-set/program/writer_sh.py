"""From trees of blocks to the Lean files of the packages SH00 .. SH31 (names, theorem texts and heads byte for byte)."""
import re
import sys
from array import array
from writer import O, half, num, rootblk
sys.set_int_max_str_digits(0)
WALK = {  # light import, function, import of the end files, lemma
    '5': ('ScWalk.LeafV5', 'ScWalk.V2.walk5', 'ScWalk.SndV6', 'KBS2.of_walk5'), '6': ('ScWalk.LeafV6', 'ScWalk.V2.walk6', 'ScWalk.SndV7', 'KBS2.of_walk6'),
    'G2': ('Kap8L1.DNWalkG2', 'Kap8L1.DNG.walkG2', 'Kap8L1.DNSndG3', 'Kap8L1.DNG.KBS2_of_walkG2'), 'G3': ('Kap8L1.DNWalkG3', 'Kap8L1.DNG.walkG3', 'Kap8L1.DNSndG4', 'Kap8L1.DNG.KBS2_of_walkG3'),
    'G4': ('Kap8L1.DNWalkG4', 'Kap8L1.DNG.walkG4', 'Kap8L1.DNSndG5', 'Kap8L1.DNG.KBS2_of_walkG4'), 'N': ('PairForm1.DirN.WalkV1', 'PairForm1.DirN.walkN', 'PairForm1.DirN.SndV7', 'PairForm1.DirN.KBS2_of_walkN')}
masses = lambda s: [y for x in s for y in (lambda a, b: (0 if a <= -64 else 1 << 64 + a, 1 << 64 + b))(*map(int, x.split(':')))]
box_name = lambda s: '_'.join(x.replace(':', 'x').replace('-', 'm') for x in s)
bits_of = lambda v, k: format(v, '0%db' % k)[::-1]


def leaf_at(s, p):
    """leaf at position p of the bits (behind its three zero bits): (length, number, kind)"""
    k, q = int(s[p:p + 3][::-1], 2), int(s[p + 3:p + 8][::-1], 2)
    if q < 24: return (56 if k == 0 else 8), q, k
    if q == 25: return (157 if k == 4 else 8), q, k
    if q == 26: return (12 if k == 0 else 8), q, k
    if q in (24, 29, 30): return 13, q, k
    if q == 31: return 15, q, k
    return 24 + int(s[p + 8:p + 24][::-1], 2), q, k


def rewrite(N, nl, B0, cl, ch):
    """easy classes: leaves of number 24 / kind 3 become leaves of number 26 where the exact test passes on the block, or on parts of it"""
    import pairtest as G
    s = bin(N)[2:][::-1]; n = len(s) - 1; pos = 0; path = []; out = []; last = 0; new = nl

    def halves(B, dep):
        v, z = G.bestP(cl, ch, B)
        if v < 1: return bits_of(0, 3) + bits_of(208 | z << 8, 12), 1
        if not dep: return None
        for i in sorted(range(1, 8), key=lambda i: -(B[2 * i - 1] - B[2 * i - 2]) / (1 if i > 3 else max(1, B[2 * i - 1] + B[2 * i - 2]) / O)):
            a = halves(half(B, i, 0), dep - 1)
            if a is None: continue
            b = halves(half(B, i, 1), dep - 1)
            if b is not None: return bits_of(i, 3) + a[0] + b[0], a[1] + b[1]
        return None
    while True:
        v = int(s[pos:pos + 3][::-1], 2)
        if v: path.append([v, 0]); pos += 3; continue
        L, q, k = leaf_at(s, pos + 3)
        if q == 24 and k == 3:
            z = int(s[pos + 11:pos + 16][::-1], 2); B = B0
            for v, up in path: B = half(B, v, up)
            if G.bestP(cl, ch, B, (z,))[0] < 1: r = bits_of(0, 3) + bits_of(208 | z << 8, 12), 1
            else: r = halves(B, 0) or halves(B, 1) or halves(B, 2)
            if r: out += [s[last:pos], r[0]]; last = pos + 3 + L; new += r[1] - 1
        pos += 3 + L
        while path and path[-1][1]: path.pop()
        if not path: break
        path[-1][1] = 1
    assert pos == n
    return int((''.join(out + [s[last:n]]) + '1')[::-1], 2), new


def scan(N, nl, price):
    """arrays over the nodes in pre-order: position, size of the subtree, leaves, price, leaves of number 28, whether a leaf of number 24 or 26 stands below"""
    s = bin(N)[2:][::-1]; n = len(s) - 1; nn = 2 * nl - 1; Z = lambda t: array(t, bytes(array(t).itemsize * nn))
    ST, SZ, LV, WT, R8, MK = Z('q'), Z('i'), Z('i'), Z('q'), Z('i'), bytearray(nn); st = []; pos = 0; i = 0
    while True:
        ST[i] = pos; v = int(s[pos:pos + 3][::-1], 2); pos += 3
        if v: st.append([i, 0]); i += 1; continue
        L, q, k = leaf_at(s, pos); pos += L; SZ[i] = LV[i] = 1; WT[i] = price(q, k); R8[i] = q == 28; MK[i] = q in (24, 26); i += 1
        while st and st[-1][1]:
            a = st.pop()[0]; b = a + 1; c = b + SZ[b]; SZ[a] = 1 + SZ[b] + SZ[c]; LV[a] = LV[b] + LV[c]; WT[a] = WT[b] + WT[c]; R8[a] = R8[b] + R8[c]; MK[a] = MK[b] | MK[c]
        if not st: break
        st[-1][1] = 1
    assert pos == n and i == nn, ('tree', pos, n, i, nn)
    return s, n, ST, SZ, LV, WT, R8, MK


def cut(T, B0, stop):
    """pieces and the joins above them: P = [(block, node)], top = nested [cut, lower, upper] / number of the piece"""
    s, n, ST, SZ, LV, WT, R8, MK = T; P = []; stack = [(0, B0, None)]; res = []
    while stack:
        x, B, tag = stack.pop()
        if tag is not None: hi = res.pop(); lo = res.pop(); res.append([tag, lo, hi]); continue
        if SZ[x] == 1 or stop(x): P.append((B, x)); res.append(len(P) - 1); continue
        v = int(s[ST[x]:ST[x] + 3][::-1], 2); b = x + 1; stack += [(None, None, v), (b + SZ[b], half(B, v, 1), None), (b, half(B, v, 0), None)]
    return res[0], P


def code(T, x):
    s, n, ST, SZ = T[:4]; e = ST[x + SZ[x]] if x + SZ[x] < SZ[0] else n; return int((s[ST[x]:e] + '1')[::-1], 2)


def easy(cl, specs, t, N, nl, style, refused=()):
    """easy classes and the hard ones of the second maker. style: 'walk5' (classes 5 10 17 21 25 26; the files in `refused` are written with walk6 in the package SH<cc>R), 'G2', 'G4', 'N'
    (own files M for the pieces with a leaf of number 24 or 26). N, nl = the tree as it was found"""
    PK = 'SH%02d' % cl; name = '%s.%s.T%d' % (PK, box_name(specs), t); ch = t // 2; R = rootblk(masses(specs), t); found = nl
    N, nl = rewrite(N, nl, R, cl, ch); W = WALK['5' if style == 'walk5' else style]; by_price = style in ('G4', 'N')
    T = scan(N, nl, lambda q, k: 70 if q == 28 else 10 if q == 26 else 250 if q == 24 and k == 3 else 2 if q == 25 and k == 4 else 1); LV, WT, MK = T[4], T[5], T[7]
    if by_price: top, P = cut(T, R, lambda x: WT[x] <= 2000 and not (MK[x] and LV[x] > 1000)); size, limit = WT, 20000
    else: top, P = cut(T, R, lambda x: LV[x] <= 1000); size, limit = LV, 5000
    G = {'P': [[]], 'M': [[]]}; tot = {'P': 0, 'M': 0}; where = {}
    for i, (B, x) in enumerate(P):
        k = 'M' if style != 'walk5' and MK[x] else 'P'
        if G[k][-1] and tot[k] + size[x] > limit: G[k].append([]); tot[k] = 0
        G[k][-1].append(i); tot[k] += size[x]; where[i] = (k, len(G[k]) - 1)
    mods = []; bad = set()
    for k in 'PM':
        for g, L in enumerate(G[k]):
            if not L: continue
            m, w = '%s.%s%d' % (name, k, g), W
            if m in refused: bad.add((k, g)); m = '%sR%s' % (PK, m[len(PK):]); w = WALK['6']
            mods.append(m); yield m, 'import %s\n\nset_option autoImplicit false\n\nnamespace %s\n\n' % (w[0], m) + ''.join('theorem p%d : %s true %d %d 400 %s %d = 1 := by decide +kernel\n' % (i, w[1], cl, ch, num(P[i][0]), code(T, P[i][1])) for i in L) + '\nend %s\n' % m
    mod = {i: ('%sR%s' % (PK, name[len(PK):]) if where[i] in bad else name) + '.%s%d' % where[i] for i in where}; j = [0]
    o = ['import %s\n' % W[2]] + (['import %s\n' % WALK['6'][2]] if bad else []) + ['import %s\n' % m for m in mods] + ['\nset_option autoImplicit false\n\nnamespace %s.End\n\nopen ScWalk.V2\n\n' % name]
    o += ['theorem q%d : KBS2 %d %d %s := %s %s.p%d (by norm_num) (by norm_num)\n' % (i, cl, ch, num(B), WALK['6'][3] if where[i] in bad else W[3], mod[i], i) for i, (B, x) in enumerate(P)]

    def join(x, B):
        if isinstance(x, int): return 'q%d' % x
        a = join(x[1], half(B, x[0], 0)); b = join(x[2], half(B, x[0], 1)); j[0] += 1; i = 2 * (x[0] - 1)
        o.append('theorem j%d : KBS2 %d %d %s := KBS2.cut%d %d %s %s\n' % (j[0], cl, ch, num(B), x[0], (B[i] + B[i + 1]) // 2, a, b)); return 'j%d' % j[0]
    r = join(top, R); o.append('\n/-- class %d, box %s, root tree %d (chart %d, Re w in [%s]): %d leaves -/\ntheorem root : KBS2 %d %d %s := %s\n\nend %s.End\n\n#print axioms %s.End.root\n' % (cl, ' '.join(specs), t, ch, '0, 1' if t & 1 else '-1, 0', found, cl, ch, num(R), r, name, name))
    yield name + '.End', ''.join(o)


def hard(cl, specs, t, tag, N, nl, walk, block=None):
    """hard classes: one searched tree (a root tree or one of its tiles, then with its own block of masses); tag = T<t> and what follows"""
    PK = 'SH%02d' % cl; name = '%s.%s.%s' % (PK, box_name(specs), tag); ch = t // 2; W = WALK[walk]; B0 = rootblk(block or masses(specs), t)
    T = scan(N, nl, lambda q, k: 1 if q < 24 or q in (29, 30) else (2 if k == 4 else 1) if q == 25 else 10 if q == 26 else (250 if k == 3 else 2) if q == 24 else 2 if q == 31 else 70 if q == 28 else 60); WT, R8 = T[5], T[6]
    top, P = cut(T, B0, lambda x: WT[x] <= 2000); PM, cur, w, r = [], [], 0, 0; G = []
    for i, (B, x) in enumerate(P):
        if cur and (w + WT[x] > 20000 or r + R8[x] > 285): G.append(cur); cur, w, r = [], 0, 0
        cur.append(i); w += WT[x]; r += R8[x]; PM.append(len(G))
    G.append(cur)
    for g, L in enumerate(G):
        m = '%s.P%d' % (name, g)
        yield m, 'import %s\n\nset_option autoImplicit false\n\nnamespace %s\n\n' % (W[0], m) + ''.join('theorem p%d : %s true %d %d 400 %s 0x%x = 1 := by decide +kernel\n' % (i, W[1], cl, ch, num(P[i][0]), code(T, P[i][1])) for i in L) + '\nend %s\n' % m
    npc = {}; key = lambda x: ('piece', x) if isinstance(x, int) else id(x)

    def count(x):
        if isinstance(x, int): return 1
        if id(x) not in npc: npc[id(x)] = count(x[1]) + count(x[2])
        return npc[id(x)]

    def emit(x, B, suffix, doc, parts):
        """one end file; parts = {key of a node: number of the part that proves it}"""
        nm = '%s.%s' % (name, suffix); lights = set(); o = []; j = [0]

        def mark(y):
            if key(y) in parts: return
            if isinstance(y, int): lights.add(PM[y])
            else: mark(y[1]); mark(y[2])

        def join(y, C):
            if key(y) in parts: return '%s.C%d.root' % (name, parts[key(y)])
            if isinstance(y, int): o.append('theorem q%d : KBS2 %d %d %s := %s %s.P%d.p%d hc h3\n' % (y, cl, ch, num(C), W[3], name, PM[y], y)); return 'q%d' % y
            a = join(y[1], half(C, y[0], 0)); b = join(y[2], half(C, y[0], 1)); j[0] += 1; i = 2 * (y[0] - 1)
            o.append('theorem j%d : KBS2 %d %d %s := KBS2.cut%d %d %s %s\n' % (j[0], cl, ch, num(C), y[0], (C[i] + C[i + 1]) // 2, a, b)); return 'j%d' % j[0]
        mark(x); ref = join(x, B)
        return nm, 'import %s\n' % W[2] + ''.join('import %s.C%d\n' % (name, i) for i in range(len(parts))) + ''.join('import %s.P%d\n' % (name, i) for i in sorted(lights)) + \
            '\nset_option autoImplicit false\n\nnamespace %s\n\nopen ScWalk.V2\n\ntheorem hc : %d < 32 := by norm_num\ntheorem h3 : %d < 3 := by norm_num\n\n' % (nm, cl, ch) + ''.join(o) + \
            '\n/-- %s -/\ntheorem root : KBS2 %d %d %s := %s\n\nend %s\n\n#print axioms %s.root\n' % (doc, cl, ch, num(B), ref, nm, nm)
    parts = {}
    if count(top) > 1500:
        st = [(top, B0)]
        while st:
            x, B = st.pop()
            if count(x) <= 1500: yield emit(x, B, 'C%d' % len(parts), 'part %d of the tree %s' % (len(parts), name), {}); parts[key(x)] = len(parts); continue
            st += [(x[2], half(B, x[0], 1)), (x[1], half(B, x[0], 0))]
    yield emit(top, B0, 'End', 'class %d, box %s, root tree %d (chart %d, Re w in [%s]): %d leaves' % (cl, box_name(specs), t, ch, '0, 1' if t & 1 else '-1, 0', nl), parts)


def joined(cl, specs, t, tag, tiles, walk, other=None):
    """root trees in eighths, eighths of eighths ..: the files that join them. tiles = set of paths (tuples of 0 .. 7) that have an End file; other = {path: (module, theorem)} for tiles proved elsewhere"""
    PK = 'SH%02d' % cl; base = '%s.%s.%s' % (PK, box_name(specs), tag); R = rootblk(masses(specs), t); ch = t // 2; other = other or {}; out = []; nm = lambda p: base + ''.join('e%d' % k for k in p)

    def block(p):
        r = list(R)
        for k in p:
            for i in range(3): m = (r[2 * i] + r[2 * i + 1]) // 2; r[2 * i if k >> i & 1 else 2 * i + 1] = m
        return r

    def node(p):
        if p in other or p in tiles: return
        for k in range(8): node(p + (k,))
        n = nm(p); B = [block(p + (k,)) for k in range(8)]; o = []; hull = lambda ks: [f(B[k][i] for k in ks) for i in range(14) for f in ((min,) if i % 2 == 0 else (max,))]

        def cutj(a, v, lo, hi, x, y): o.append('theorem %s : KBS2 %d %d %s := KBS2.cut%d %d %s %s\n' % (a, cl, ch, num(hull(lo + hi)), v, hull(lo)[2 * v - 1], x, y)); return a
        rr = lambda k: '.'.join(other[p + (k,)]) if p + (k,) in other else '%se%d.End.root' % (n, k)
        a = [cutj('a%d' % i, 1, [2 * i], [2 * i + 1], rr(2 * i), rr(2 * i + 1)) for i in range(4)]; c = [cutj('b%d' % i, 2, [4 * i, 4 * i + 1], [4 * i + 2, 4 * i + 3], a[2 * i], a[2 * i + 1]) for i in range(2)]
        cutj('root', 3, [0, 1, 2, 3], [4, 5, 6, 7], c[0], c[1])
        out.append((n + '.End', 'import %s\n' % WALK[walk][2] + ''.join('import %s\n' % (other[p + (k,)][0] if p + (k,) in other else '%se%d.End' % (n, k)) for k in range(8)) + '\nset_option autoImplicit false\n\nnamespace %s.End\n\nopen ScWalk.V2\n\n/- class %d, box %s, root tree %d%s from its eight mass boxes -/\n' % (n, cl, box_name(specs), t, ' tile ' + ' '.join('e%d' % k for k in p) if p else '') + ''.join(o) + '\nend %s.End\n\n#print axioms %s.End.root\n' % (n, n)))
    node(()); return out


def version(cl, specs, t, letter, walk):
    """T<t>.End by the version T<t><letter> of the same tree"""
    b = box_name(specs); m = 'SH%02d.%s.T%d.End' % (cl, b, t); x = 'SH%02d.%s.T%d%s.End' % (cl, b, t, letter)
    return m, 'import %s\nimport %s\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen ScWalk.V2\n\n/-- the root tree T%d of the box %s, class %02d, by its version T%d%s -/\ntheorem root : KBS2 %d %d %s := %s.root\n\nend %s\n\n#print axioms %s.root\n' % (WALK[walk][2], x, m, t, b, cl, t, letter, cl, t // 2, num(rootblk(masses(specs), t)), x, m, m)


def box(cl, specs):
    n = 'SH%02d.%s' % (cl, box_name(specs))
    return n + '.Box', ''.join('import %s.T%d.End\n' % (n, t) for t in range(6)) + '\nset_option autoImplicit false\n\nnamespace %s.Box\n\nopen ScWalk.V2 ZetaCL1 ZetaCL1.Leaf GBC127A1.TH3\n\n/-- **no rank-2 core of class %d with sorted masses in the box %s** (half open, unit 2^-64) = the body of `DirectMass %d (Tile ..)` -/\ntheorem direct : ∀ d : NkData, NkCore d → Monotone d.m4 → Tile %s (muOf d.m4) → ∀ (c a b : ℂ) (σ : Fin 4 → Fin 4 → ℂ) (ζ : Fin 4 → ℂ), Rank2Chart2 d.m4 d.Z d.W d.P c a b σ ζ → SigOK %d σ → False :=\n  tile2 (fun ch h => by\n    interval_cases ch\n    · exact ⟨T0.End.root, T1.End.root⟩\n    · exact ⟨T2.End.root, T3.End.root⟩\n    · exact ⟨T4.End.root, T5.End.root⟩)\n\nend %s.Box\n\n#print axioms %s.Box.direct\n' % (n, cl, ' '.join(specs), cl, num(masses(specs)), cl, n, n)
