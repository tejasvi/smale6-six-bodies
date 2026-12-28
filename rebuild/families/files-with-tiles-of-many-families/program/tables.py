"""tables.py: blocks of Lean texts with tile certificates as small tables. pack(..) makes a block and reads it back, texts(..) gives the texts of a block.
A text is kept as its skeleton (certificates and the name of its folder replaced by one byte each); of a certificate are kept: the box, the root, the two radii, the scales as differences to the size of the
root, and the differences of all other numbers to those that tile_numbers computes again. A table of whole numbers is kept by columns: n >= 0 as 2 n, n < 0 as -2 n - 1, in base 128, one plane for each digit,
every byte 128 + digit; a column of zeros has no plane."""
import json, lzma, re, struct, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import tiles as T
from math import isqrt
M = len(T.REST); SC = M - 8; TEST = re.compile(r'checkTile\w* (\w+) t\d+'); SAME = {'R3S': 'R3', 'R3K': 'R3'}; PAIR = ((2, 3), (4, 5)); ZERO = -(1 << 63)
F = [None, [{'id': lzma.FILTER_LZMA2, 'preset': 9 | lzma.PRESET_EXTREME, 'lc': 0, 'lp': 0, 'pb': 0}]]
def small(b): return min((lzma.compress(b, preset=9 | lzma.PRESET_EXTREME) if f is None else lzma.compress(b, filters=f) for f in F), key=len)
def size(re_, im):                                   # |root| as a double (nearest), in the unit 2^-80
    s = re_ * re_ + im * im; r = isqrt(s); k = r.bit_length() - 53
    if k <= 0: return r
    q = 1 << k; a = (r + q // 2) // q * q; return a
def base(root, i): return max(1, max(size(root[2 * i], root[2 * i + 1]), 1208925819614629))       # not below 1e-3
def put(columns):
    """columns of whole numbers -> [the number of digits of every column, plane of the lowest digits, next plane, ..]"""
    Z = [[v << 1 if v >= 0 else (-v << 1) - 1 for v in c] for c in columns]; W = [(max(z).bit_length() + 6) // 7 for z in Z]
    return [bytes(128 + w for w in W)] + [b''.join(bytes([128 | (v >> 7 * k) & 127 for v in z]) for z, w in zip(Z, W) if w > k) for k in range(max(W))]
def get(parts, n, a, b):
    """the rows a .. b - 1 of such a table with n rows"""
    W = [w - 128 for w in parts[0]]; C = [[0] * (b - a) for _ in W]
    for k, p in enumerate(parts[1:]):
        at = a
        for c, w in zip(C, W):
            if w > k: c[:] = [v | (d & 127) << 7 * k for v, d in zip(c, p[at:at + b - a])]; at += n
    return list(zip(*[[-(z + 1 >> 1) if z & 1 else z >> 1 for z in c] for c in C]))
def folder(name): return name.rsplit('.', 1)[0]
def charts(s, names):
    """the chart of every certificate of a text: the name in its test, else the first name of a chart that stands behind it"""
    g = TEST.findall(s); n = s.count('\x01'); word = re.compile(r'\b(%s)\b' % '|'.join(sorted([*names, *SAME], key=len, reverse=True)))
    if len(g) != n or not all(SAME.get(x, x) in names for x in g): g = [m.group(1) if m else names[0] for m in map(word.search, s.split('\x01')[1:])]
    return g
def pack(exe, programs, items, plain=()):
    """items = [(module, text)] -> bytes of the block; the modules of plain keep their certificates as text"""
    NM = T.names(programs); S, C, G, N = [], [], [], []
    for m, t in items:
        assert not set(t) & set('\x00\x01\x02\x03'), m; s, c = (t, []) if m in plain else T.read(t); g = charts(s, NM) if c else []
        if not c and m not in plain: s, c = T.read_rows(t); g = ['F7'] * len(c)
        S.append(s.replace(folder(m), '\x02')); C += c; G += [NM.index(SAME.get(x, x)) for x in g]; N.append(len(c))
    n = len(C); G = [g | 128 if T.mirrored(v) else g for g, v in zip(G, C)]; A, R, P, tab = [], [], T.P, [[], [], [], []]
    if n:                                                  # which kind of processor made a tile: the one with the smaller differences
        X = [T.differences(exe, programs, [g | w << 4 for g in G], C) for w in (1, 2)]; cost = lambda r, i: sum(min(abs(q), 1 << 62).bit_length() for q in r[0][i * P:(i + 1) * P]); W = [1 if cost(X[0], i) <= cost(X[1], i) else 2 for i in range(n)]
        G = [g | w << 4 for g, w in zip(G, W)]; D = [X[w - 1][0][i * P:(i + 1) * P] for i, w in enumerate(W)]; E = sorted((j, e) for k in (0, 1) for j, e in X[k][1] if W[j // P] == k + 1)
        for v, g in zip(C, G):
            r = [v[k] for k in T.ROOT]; a = [v[k] for k in T.REST]
            for i in range(7): a[SC + i] -= base(r, i)
            if g & 128:
                for p, q in PAIR: r[2 * q] -= r[2 * p]; r[2 * q + 1] += r[2 * p + 1]
            A.append(a); R.append(r)
        tab = [put(list(zip(*x))) if x else [] for x in (A, R, D, E)]
    sec = [json.dumps(dict(modules=[m for m, _ in items], tiles=N, parts=[len(x) for x in tab], more=len(E) if n else 0), separators=(',', ':')).encode(), '\x00'.join(S).encode(), bytes(G)] + [p for x in tab for p in x]
    c = [small(x) for x in sec]; b = struct.pack('<%dI' % (len(c) + 1), len(c), *map(len, c)) + b''.join(c)
    bad = [m for (m, t), (_, u) in zip(items, texts(exe, programs, b)) if t != u]
    if bad and not plain: return pack(exe, programs, items, set(bad))
    assert not bad, 'the block does not come back'; return b
def parts(b):
    k, = struct.unpack_from('<I', b); o = 4 + 4 * k; r = []
    for x in struct.unpack_from('<%dI' % k, b, 4): r.append(b[o:o + x]); o += x
    return r
def texts(exe, programs, b, want=None):
    """the texts of a block, all or one: [(module, text)]"""
    sec = parts(b); h = json.loads(lzma.decompress(sec[0])); N = h['tiles']; n = sum(N); out = []; at = 0
    if want is not None and want not in h['modules']: return []
    sec = [lzma.decompress(x) for x in sec[1:]]; S = sec[0].decode().split('\x00'); G = sec[1]; o = 2; tab = []; P = T.P
    for k in h['parts']: tab.append(sec[o:o + k]); o += k
    lo, hi = (0, n) if want is None else (sum(N[:h['modules'].index(want)]), sum(N[:h['modules'].index(want) + 1]))
    if hi > lo: A, R, D = [get(x, n, lo, hi) for x in tab[:3]]; E = {j: e for j, e in get(tab[3], h['more'], 0, h['more'])} if h['more'] else {}
    for m, s, c in zip(h['modules'], S, N):
        if want in (None, m):
            if c:
                a, d, e = [], [], []
                for i in range(at, at + c):
                    r = list(R[i - lo]); q = list(A[i - lo]); v = D[i - lo]
                    if G[i] & 128:
                        for x, y in PAIR: r[2 * y] += r[2 * x]; r[2 * y + 1] -= r[2 * x + 1]
                    for j in range(7): q[SC + j] += base(r, j)
                    a.append(q + r); d += v
                    if ZERO in v: e += [((i - at) * P + j, E[i * P + j]) for j in range(P) if v[j] == ZERO]
                C = T.numbers(exe, programs, G[at:at + c], a, d, e); s = T.write(s, C) if '\x01' in s else T.write_rows(s, C)
            out.append((m, s.replace('\x02', folder(m))))
        at += c
    return out
