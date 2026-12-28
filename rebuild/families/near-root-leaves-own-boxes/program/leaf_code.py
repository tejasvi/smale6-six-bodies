"""leaf_code.py: all texts of one leaf <-> one block of bytes. A tube is kept as its box, its zero at the centre (24 bits a number), its radii and the small corrections to the polynomials that tube_numbers.c finds; its keys follow by whole-number arithmetic. Every other line stays as it is."""
import ctypes, json, lzma, os, re, struct, sys
import numpy as np
import tube_core as T
import read_tubes as P
B, RB, RB2 = T.B, T.RB, T.RB2
SN = ctypes.CDLL(os.environ.get('SMALL_NUMBERS', os.path.join(T.HERE, 'small_numbers.so'))); SN.encode_numbers.restype = SN.decode_numbers.restype = ctypes.c_long
FAMS = ['L', 'X', 'B', 'W', 'U', 'VL', 'VB']; TABLES = {'VL': ['VL'], 'VB': ['VB'], 'L': ['L_nkr', 'L_nk', 'L_klow', 'L_ke', 'L_kh', 'L_ks'], 'X': ['X'], 'B': ['B_nkr', 'B_nk', 'B_klow'], 'W': ['W'], 'U': ['U']}
NC = 160 * 9 * 5; NR = 5 * 3 * 9 * 2; NV = 270 * 9   # contexts: corrections of the fitted polynomials; corrections after the step to a part of the box
hx = lambda n: '(nathex%% "%x")' % n
pair = lambda p: '(%s, %s)' % (hx(p[0]), hx(p[1]))
def line_of(t):
    """the line of a tube, as the writer prints it"""
    return '%s%d, [%s], [%s], [%s], [%s], [%s], [%s]⟩' % (t['head'], t['kind'], ', '.join(map(pair, t['cen'])), ', '.join(map(str, t['rad'])), ', '.join('[' + ', '.join(map(pair, r)) + ']' for r in t['Y']), ', '.join(map(pair, t['seed'])), t['atoms'], ', '.join('(%s, %s, (nat_lit %d), (nat_lit %d))' % (hx(k[0]), hx(k[1]), k[2], k[3]) for k in t['keys']))
def start_box(leaf):
    q = [x.split('o') for x in re.match(r'\w\wm[rf]B(.*)r\d+$', leaf).group(1).split('x')]; q = [(int(x[0]) << 60) // int(x[1]) if len(x) == 2 else int(x[0]) << 60 for x in q]; return q[:3], q[3:]
def pins_of(ly, box):
    cs, hs, fr = box; pn = RB.pins(ly, cs, hs)
    if fr is None: return pn
    e = B.sub(pn[0], B.cst(fr[0], 0)); s1, f1 = B.mul(ly, B.cst(fr[1], 0), e); s2, f2 = B.mul(ly, B.cst(fr[2], 0), e); return [pn[0], B.add(pn[1], s1), B.add(pn[2], s2)]
def where(L, i, first):
    """box of the tube in line i, and the degree of its layout: from the theorem behind it"""
    for x in L[i + 1:i + 5]:
        m = re.search(r'LAY_n3d(\d+)s(\d+)', x)
        if m and 'pins' in x:
            b = P.pins(x)
            if b and len(b[0]) == 3 and len(b[1]) == 3 and (b[2] is None or len(b[2]) == 3): return b, int(m.group(1)), int(m.group(2))
            if re.search(r'\(pins \S+ CS HS\)', x): return (first[0], first[1], None), int(m.group(1)), int(m.group(2))
            return None
    return None
def z24(v):
    """a number of the 60-bit scale with 24 leading bits"""
    v = int(v); s = max(0, abs(v).bit_length() - 24); return (v >> s, s)
def value(q): return (q[0] << q[1]) / T.ONE
def comps(kd, d, dY):
    """for every coefficient of a tube its component and degree, in the order in which they are kept"""
    m, ns = kd['m'], kd['ns']; a = np.array([sum(x) for x in T.layout(d)[2]]); b = np.array([sum(x) for x in T.layout(dY)[2]]); n1 = 2 * m + 2 * ns
    return np.concatenate([np.concatenate([i * 9 + np.minimum(a, 8) for i in range(n1)]), np.concatenate([(n1 + i) * 9 + np.minimum(b, 8) for i in range(2 * m * m)])]).astype(np.int32)
def second_contexts(kd, d, dY):
    m, ns = kd['m'], kd['ns']; a = np.minimum([sum(x) for x in T.layout(d)[2]], 8); b = np.minimum([sum(x) for x in T.layout(dY)[2]], 8)
    return np.concatenate([(0 if i < 2 * m else 1) * 9 + a for i in range(2 * m + 2 * ns)] + [18 + b for i in range(2 * m * m)]).astype(np.int32)
def ancestor(box, ks):
    """the box that gives this one after ks[i] halvings of side i; None when a side does not stand on the halving grid"""
    c, h = [], []
    for x, y, k in zip(box[0], box[1], ks):
        if k:
            if y & (y - 1) or (x - y) % (2 * y): return None
            j = (x - y) // (2 * y) >> k; y <<= k; x = 2 * y * j + y
        c.append(x); h.append(y)
    return c, h, box[2]
_A = {}
def step(A, box, ks, d):
    """whole-number weights of the exact step from polynomials over A to polynomials over the part `box`, one matrix a side; the result is divided by 2 ** (d * sum(ks))"""
    k = (tuple(A[0]), tuple(A[1]), tuple(box[0]), tuple(box[1]), d)
    if k not in _A:
        import math
        o = []
        for i in range(3): u = ((box[0][i] - A[0][i]) << ks[i]) // A[1][i]; assert u * A[1][i] == (box[0][i] - A[0][i]) << ks[i]; o.append(np.array([[math.comb(q, p) * u ** (q - p) << (ks[i] * (d - q)) if p <= q else 0 for p in range(d + 1)] for q in range(d + 1)], object))
        if len(_A) > 400: _A.clear()
        _A[k] = o
    return _A[k]
def expand(P, A, box, ks, d):
    """a list of polynomials (degree d, over A) over the part `box`, each coefficient rounded to the nearest whole number, halves to even"""
    W = step(A, box, ks, d); p = T.PL(d); C = np.zeros((len(P), d + 1, d + 1, d + 1), object); C[:, p[0], p[1], p[2]] = np.array(P, object)
    C = np.tensordot(C, W[0], ([1], [0])); C = np.tensordot(C, W[1], ([1], [0])); C = np.tensordot(C, W[2], ([1], [0])); v = C[:, p[0], p[1], p[2]]; S = d * sum(ks); h = 1 << S >> 1; o = []
    for r in v:
        w = []
        for x in r: y = x + h; q = y >> S; w.append(q - 1 if (y & ((1 << S) - 1)) == 0 and q & 1 and S else q)
        o.append(w)
    return o
def settle(E, A, box, ks, d, U):
    """corrections of the polynomials over A (in units U[i]) that explain the differences E after the step: from the highest degree down, as long as one unit is still seen"""
    W = [w.astype(float) for w in step(A, box, ks, d)]; p = T.PL(d); n = len(p[0]); order = sorted(range(n), key=lambda j: -(p[0][j] + p[1][j] + p[2][j])); S = 2.0 ** -(d * sum(ks)); E = np.array(E, float); X = np.zeros(E.shape, np.int64); U = np.array(U, float)
    for j in order:
        a = (p[0][j], p[1][j], p[2][j]); w = (W[0][a[0], p[0]] * W[1][a[1], p[1]] * W[2][a[2], p[2]]) * S; g = w[j] * U; x = np.where(g >= 1.6, np.rint(E[:, j] / np.where(g > 0, g, 1)), 0.0); X[:, j] = x; E -= (x * U)[:, None] * w[None, :]
    return X
def guess(fam, lab, d, s, dY, N, st, box, z):
    """the predicted polynomials: a list of components (whole numbers before any low bit is cleared) and the low bits of each pair; None when the steps did not close in"""
    kd = T.kind(lab + '_' + TABLES[fam][0]); g = lambda q: q / T.ONE; fr = box[2] or [0, 0, 0]
    c, y, sd, e = T.numbers(kd, d, dY, N, st, np.array([g(x) for x in list(box[0]) + list(box[1]) + list(fr)]), np.array([value(q) for q in z]))
    if not e < 1e-6 * max([1.0] + [abs(value(q)) for q in z]): return None
    o, dr = [], []
    for k, arr in ((52, c), (52, sd), (32, y)):
        for x in arr:
            r = T.rounded(x, k)
            if r is None: return None
            o += [r[0], r[1]]; dr.append(r[2])
    return kd, o, dr
def ctz(v):
    r = 0
    for x in v: r |= int(x)
    return (r & -r).bit_length() - 1 if r else 99
def read_numbers(t, d, s):
    """all components of a tube of a text as lists of coefficients, and the degree of its matrix; None when a number does not have the usual form"""
    pl = T.layout(d, s)[2]; n = len(pl); C, Y, top = [], [], 0
    for p in t['cen'] + t['seed']:
        for x in p:
            v = T.unpack(x)
            if len(v) > n or T.pack(v) != x: return None
            C.append(v + [0] * (n - len(v)))
    for r in t['Y']:
        for p in r:
            for x in p:
                v = T.unpack(x)
                if len(v) > n or T.pack(v) != x: return None
                Y.append(v + [0] * (n - len(v)))
    for v in Y:
        for q in range(n - 1, -1, -1):
            if v[q] and sum(pl[q]) > top: top = sum(pl[q])
    return C, Y, top
def actual(N, d, s, dY):
    """the components in the order of guess(), the matrix only at the places of degree dY"""
    pl, ky = T.layout(d, s)[2], T.layout(dY, s)[2]; at = {q: j for j, q in enumerate(pl)}; idx = [at[q] for q in ky]; return N[0] + [[v[j] for j in idx] for v in N[1]]
def keys_of(name, ly, ps, cen, rad, seed):
    """the key polynomials of a tube, whole-number arithmetic"""
    if name.endswith('_U'): YP, YO = [('fv', 0)], [0]
    else: K = T.kind(name)['K']; YP, YO = K['YP'], K['YO']
    r, g = RB.tubeOuts(ly, YP, YO, cen, rad, ps, seed); return r if g else None
_B = {}
def base(kept, s):
    """places in bytes of the digits of a packed polynomial, and the sum of half a digit at every kept place and at every place"""
    k = (kept[-1], len(kept), s)
    if k not in _B: assert s % 8 == 0; h = 1 << (s - 1); n = max(kept) + 1; _B[k] = ([j * s // 8 for j in kept], h, sum(h << (s * j) for j in kept), sum(h << (s * j) for j in range(n)), n * s // 8)
    return _B[k]
def poly_int(v, kept, s):
    """coefficients at the kept places -> one packed whole number"""
    at, h, hk, _, n = base(kept, s); w = s // 8; b = bytearray(n)
    for x, j in zip(v, at): b[j:j + w] = (int(x) + h).to_bytes(w, 'little')
    if len(v) < len(at): hk = sum(h << (8 * j) for j in at[:len(v)])
    return int.from_bytes(b, 'little') - hk
def digits(x, d, s):
    """coefficients at the kept places of a packed polynomial (balanced digits of s bits)"""
    kept = T.layout(d, s)[1]; at, h, _, ha, n = base(kept, s); w = s // 8; b = (int(x) + ha).to_bytes(n + 1, 'little'); o = [int.from_bytes(b[j:j + w], 'little') - h for j in at]
    assert poly_int(o, kept, s) == x, 'a digit outside the kept places'; return o
def key_numbers(ly, d, s, k): return [T.pack(digits(k[0], d, s)), T.pack(digits(k[1], d, s)), int(k[2]), int(k[3])]


class Leaf:
    """what both directions share: models, boxes, the order of the numbers"""
    def __init__(self, leaf): self.leaf, self.lab, self.first = leaf, leaf[:2], start_box(leaf); self.models, self.seen, self.ctx, self.anc, self.big = [], {}, {}, {(0, 0, 0): 0}, []
    def contexts(self, fam, kd, d, dY, same):
        k = (fam, d, dY, same)
        if k not in self.ctx: c = comps(kd, d, dY); n = len(T.layout(d)[1]); i = FAMS.index(fam); self.ctx[k] = (c[2 * n:] if same else c) + (NC // 5 * i if i < 5 else NC + 200 + NR + NV * (i - 5))
        return self.ctx[k]

    def seconds(self, fam, kd, d, dY, same):
        k = (fam, d, dY, same, 2)
        if k not in self.ctx: c = second_contexts(kd, d, dY); n = len(T.layout(d)[1]); self.ctx[k] = (c[2 * n:] if same else c) + NC + 200 + 27 * FAMS.index(fam)
        return self.ctx[k]
def take(NN, d, s, df, dY):
    """the numbers of a text at the places of the fit: degree df for centre and reciprocal, dY for the matrix; None when something stands elsewhere"""
    pl = T.layout(d, s)[2]; at = {q: j for j, q in enumerate(pl)}; o = []
    for L, e in ((NN[0], df), (NN[1], dY)):
        i = [at[q] for q in T.layout(e, s)[2]]; i_ = set(i)
        for v in L:
            if any(x for j, x in enumerate(v) if x and j not in i_): return None
            o.append([v[j] for j in i])
    return o
def attempt(NN, f, lab, d, s, df, dY, N, st, A, box, ks, z, same):
    """cost in bits (roughly) and corrections of one model"""
    g = guess(f, lab, df, s, dY, N, st, A, z); act = take(NN, d, s, df, dY)
    if g is None or act is None: return None
    n1 = 2 * (g[0]['m'] + g[0]['ns']); out, two, ex = [], [], []
    if not any(ks):
        for q in range(0, len(act), 2):
            x, y = act[q], act[q + 1]; p = g[2][q // 2]; k = min(ctz(x), ctz(y))
            if k < p: ex.append((q // 2, k)); p = k
            for u, h in ((x, g[1][q]), (y, g[1][q + 1])):
                if max(map(abs, u)) >> p >= 1 << 60 or float(np.max(np.abs(h))) >= 2.0 ** (p + 60): return None
                out.append(np.array([w_ >> p for w_ in u], np.int64) - T.cut(h, p))
    else:
        for a, b, e in ((0, n1, df), (n1, len(act), dY)):
            U = [1 << g[2][q // 2] for q in range(a, b)]; C = [T.cut(g[1][q], g[2][q // 2]) for q in range(a, b)]; P = [[int(x) * u for x in c] for c, u in zip(C, U)]; R = expand(P, A, box, ks, e); D = [[x - y for x, y in zip(v, w)] for v, w in zip(act[a:b], R)]
            if max(abs(x) for r in D for x in r) >= 1 << 60: return None
            X = settle(D, A, box, ks, e, U)
            if np.abs(X).max() >= 1 << 50: return None
            R = expand([[p_ + int(x) * u for p_, x in zip(r, x_)] for r, x_, u in zip(P, X, U)], A, box, ks, e); out += [x for x in X]; two += [np.array([x - y for x, y in zip(v, w)], np.int64) for v, w in zip(act[a:b], R)]
    c = bad = 0
    for o in out[2 if same else 0:] + two[2 if same else 0:]: b = np.abs(o[o != 0]); bad += len(b); c += len(b) * 6 + 2 * float(np.log2(b.astype(float)).sum()) if len(b) else 0
    return c, f, dY, N, st, df, ks, z, out, two, ex, bad
KS_ALL = sorted(((a, b, c) for a in range(6) for b in range(6) for c in range(6) if 0 < a + b + c < 9), key=lambda k: (sum(k), max(k)))


KINDFAM = {0: 'L', 1: 'X', 2: 'B', 4: 'W', 10: 'U'}
def encode(leaf, files, note=None):
    """files: name -> text. One block of bytes."""
    E = Leaf(leaf); body, tubes, nums, ctxs, exc, tabs = [], [], [], [], [], {}; stat = dict(tubes=0, plain=0, other=0)
    for name in sorted(files):
        L = files[name].split('\n'); out = []
        for i, l in enumerate(L):
            r = E_tube(E, L, i, l, nums, ctxs, exc, tubes, tabs, stat) if ': TubeC := \u27e8' in l or 'TubeC := ' in l else None
            out.append(l if r is None else r)
        body.append(name + '\x01' + '\n'.join(out))
    v = np.concatenate(nums) if nums else np.zeros(0, np.int64); c = np.concatenate(ctxs).astype(np.int32) if ctxs else np.zeros(0, np.int32); buf = np.zeros(len(v) * 9 + 64, np.uint8)
    n = SN.encode_numbers(T.pt(v), T.pt(c), ctypes.c_long(len(v)), NC + 200 + NR + 2 * NV, T.pt(buf), ctypes.c_long(len(buf))); assert n <= len(buf)
    meta = json.dumps(dict(models=E.models, tubes=tubes, low=exc, **(dict(big=E.big) if E.big else {})), separators=(',', ':')); text = lzma.compress((meta + '\x00' + '\x00'.join(body)).encode(), preset=6, format=lzma.FORMAT_XZ, check=lzma.CHECK_NONE)
    if note is not None: note.update(stat, text=len(text), numbers=n)
    return struct.pack('<II', len(text), n) + text + bytes(buf[:n])
def no(stat, why, l): stat['plain'] += 1; stat.setdefault('why', []).append((why, l.split(' :')[0][-14:])); return None
def E_tube(E, L, i, l, nums, ctxs, exc, tubes, tabs, stat):
    t = P.tube(l); stat['tubes'] += 1
    if t is None or line_of(t) != l: return no(stat, 'form', l)
    w = where(L, i, E.first)
    if w is None: m = re.search(r'LAY_n3d(\d+)s(\d+)', '\n'.join(L)); w = ((E.first[0], E.first[1], None), int(m.group(1)), int(m.group(2))) if m else None
    if w is None: return no(stat, 'box', l)
    box, d, s = w; NN = read_numbers(t, d, s)
    if NN is None: return no(stat, 'numbers', l)
    dY = NN[2]; act = actual(NN, d, s, dY)
    m, ns = len(t['cen']), len(t['seed']); bk = (tuple(box[0]), tuple(box[1]), tuple(box[2] or ()), d, s); same = int(E.seen.get(bk) == t['cen'][0]); best = None
    pl = T.layout(d, s)[2]; top = max(sum(pl[j]) for v in NN[0] for j, x in enumerate(v) if x); dfs = [6, d] if d == 8 and top <= 6 else [d]; low0 = min(min(ctz(NN[0][2 * k]), ctz(NN[0][2 * k + 1])) for k in range(1, m)) if m > 1 else 9
    fams = [KINDFAM[t['kind']]] if t['kind'] in KINDFAM and T.kind(E.lab + '_' + TABLES[KINDFAM[t['kind']]][0])['m'] == m else [f for f in FAMS if os.path.exists(os.path.join(T.HERE, 'kinds', E.lab + '_' + TABLES[f][0] + '.json'))]; g_ = lambda q: q / T.ONE; z0 = [v[0] / T.ONE for v in NN[0][:2 * m]]
    ord_ = [(16, 4), (12, 4), (16, 12), (12, 12)] if box[2] else [(12, 4), (16, 4), (12, 12), (16, 12)]
    for f in fams:
        kd = T.kind(E.lab + '_' + TABLES[f][0])
        if kd['m'] != m or kd['ns'] != ns: continue
        known = [k for _, k in sorted((-v, k) for k, v in E.anc.items())]
        none = (0, 0, 0); known = [k for k in known if k != none]; order = [none] if box[2] else ([none] + known if low0 > 7 else known + [none]) + [k for k in KS_ALL if k not in E.anc]
        for ks in order:
            A = ancestor(box, ks)
            if A is None: continue
            za, e = T.follow(kd, [g_(x) for x in box[0]], [g_(x) for x in A[0]], z0) if any(ks) else (z0, 0)
            if not e < 1e-9 * max([1.0] + [abs(x) for x in z0]): continue
            z = [z24(round(x * T.ONE)) for x in za]
            for df in dfs:
                for N, st in ord_ if not any(ks) else ord_[:1]:
                    r = attempt(NN, f, E.lab, d, s, df, max(dY, 3), N, st, A, box, ks, z, same)
                    if r is None: continue
                    if best is None or r[0] < best[0]: best = r
                    if best[0] < 9000: break
                if best and best[0] < 9000: break
            if best and best[0] < 40000: break
        if best and best[0] < 60000: break
    if best is None or best[0] > 150000: return no(stat, 'far %s kind %d low %d top %d' % (best and int(best[0]), t['kind'], low0, top), l)
    cost, f, dYm, N, st, df, ks, z, out, two, ex, bad = best; E.anc[ks] = E.anc.get(ks, 0) + (1 if any(ks) else 0); ly, kept = T.layout(d, s)[:2]; act = NN[0]; cen = [(poly_int(act[2 * k], kept, s), poly_int(act[2 * k + 1], kept, s)) for k in range(m)]; seed = [(poly_int(act[2 * (m + k)], kept, s), poly_int(act[2 * (m + k) + 1], kept, s)) for k in range(ns)]
    ps = pins_of(ly, box); tk = tabs.get((t['kind'], len(t['keys']))); found = None
    for name in ([tk] if tk else []) + [E.lab + '_' + x for x in TABLES[f] if E.lab + '_' + x != tk]:
        K = keys_of(name, ly, ps, cen, t['rad'], seed)
        if K is not None and len(K) == len(t['keys']) and [key_numbers(ly, d, s, k) for k in K] == t['keys']: found = name; break
    if not found: return no(stat, 'keys %d' % len(t['keys']), l)
    tabs[t['kind'], len(t['keys'])] = found; mod = [f, found, d, s, dYm, N, st, df, list(ks)]
    if mod not in E.models: E.models.append(mod)
    if ex: exc.append([len(tubes), [list(x) for x in ex]])
    E.big += [[len(tubes), j, r] for j, r in enumerate(t['rad']) if r >= 1 << 62]
    tubes.append(2 * E.models.index(mod) + same); E.seen[bk] = t['cen'][0]; kd = T.kind(E.lab + '_' + TABLES[f][0])
    zz = z; nums.append(np.array([x for q in zz for x in q] + [r if r < 1 << 62 else 0 for r in t['rad']], np.int64)); ctxs.append(np.array([NC + 2 * j + h for j in range(len(zz)) for h in (0, 1)] + [NC + 60 + j for j in range(m)], np.int32))
    nums.append(np.concatenate(out[2 if same else 0:])); ctxs.append(E.contexts(f, kd, df, dYm, same)); stat['bad'] = stat.get('bad', 0) + bad; stat['parts'] = stat.get('parts', 0) + any(ks)
    if any(ks): nums.append(np.concatenate(two[2 if same else 0:])); ctxs.append(E.seconds(f, kd, df, dYm, same))
    return '%s%d\x02%s' % (t['head'], t['kind'], t['atoms'])


def decode(leaf, block):
    """one block as encode() gives it -> name -> text"""
    a, b = struct.unpack('<II', block[:8]); return read_leaf(leaf, lzma.decompress(block[8:8 + a]), block[8 + a:8 + a + b])
def read_leaf(leaf, stored, numbers):
    """the stored lines and the packed numbers of one block -> name -> text"""
    parts = stored.decode().split('\x00'); b = len(numbers); M = json.loads(parts[0]); E = Leaf(leaf); low = {k: dict(map(tuple, v)) for k, v in M['low']}; big = {(k, j): r for k, j, r in M.get('big', [])}; plan, ctxs, files = [], [], []
    for f in parts[1:]:
        name, text = f.split('\x01', 1); L = text.split('\n'); files.append((name, L))
        for i, l in enumerate(L):
            if '\x02' in l:
                c = M['tubes'][len(plan)]; mod = M['models'][c >> 1]; fam, tab, d, s, dY, N, st, df, ks = mod; same = c & 1; kd = T.kind(E.lab + '_' + TABLES[fam][0]); m = kd['m']; nz = 2 * m
                ctxs.append(np.array([NC + 2 * j + h for j in range(nz) for h in (0, 1)] + [NC + 60 + j for j in range(m)], np.int32)); ctxs.append(E.contexts(fam, kd, df, dY, same)); plan.append((L, i, mod, same, kd, nz))
                if any(ks): ctxs.append(E.seconds(fam, kd, df, dY, same))
    c = np.concatenate(ctxs).astype(np.int32) if ctxs else np.zeros(0, np.int32); v = np.zeros(len(c), np.int64); buf = np.frombuffer(numbers, np.uint8).copy() if b else np.zeros(1, np.uint8); SN.decode_numbers(T.pt(buf), ctypes.c_long(b), T.pt(c), ctypes.c_long(len(c)), NC + 200 + NR + 2 * NV, T.pt(v)); at = 0
    for k, (L, i, mod, same, kd, nz) in enumerate(plan):
        fam, tab, d, s, dY, N, st, df, ks = mod; m = kd['m']; w = where(L, i, E.first); box = w[0] if w else (E.first[0], E.first[1], None); q = [int(x) for x in v[at:at + 2 * nz + m]]; at += 2 * nz + m; z = [(q[2 * j], q[2 * j + 1]) for j in range(nz)]; rad = [big.get((k, j), x) for j, x in enumerate(q[2 * nz:])]; bk = (tuple(box[0]), tuple(box[1]), tuple(box[2] or ()), d, s); cen0 = E.seen.get(bk)
        A = ancestor(box, ks); g = guess(fam, E.lab, df, s, dY, N, st, A, z); assert g is not None, 'steps did not close in'; ly, kept, pl = T.layout(d, s); at_ = {q: j for j, q in enumerate(pl)}; full = []; sk = 2 * same
        for j in range(sk, len(g[1])):
            n = len(g[1][j]); p = low.get(k, {}).get(j // 2, g[2][j // 2]); full.append([int(x) << p for x in T.cut(g[1][j], p) + v[at:at + n]]); at += n
        n1 = 2 * (m + kd['ns']) - sk
        if any(ks):
            full = expand(full[:n1], A, box, ks, df) + expand(full[n1:], A, box, ks, dY)
            for j, f_ in enumerate(full): n = len(f_); full[j] = [x + int(y) for x, y in zip(f_, v[at:at + n])]; at += n
        wide = []
        for j, f_ in enumerate(full):
            w_ = [0] * len(pl)
            for x, y in zip(f_, T.layout(df if j < n1 else dY, s)[2]): w_[at_[y]] = x
            wide.append(w_)
        full = wide
        if same: u = [T.unpack(x) for x in cen0]; full = [u[0] + [0] * (len(pl) - len(u[0])), u[1] + [0] * (len(pl) - len(u[1]))] + full
        ns = kd['ns']; ints = [poly_int(full[j], kept, s) for j in range(2 * (m + ns))]; enc = [T.pack(full[j]) for j in range(2 * (m + ns))]; Y = [T.pack(full[j]) for j in range(2 * (m + ns), len(full))]
        cen = [enc[2 * j:2 * j + 2] for j in range(m)]; seed = [enc[2 * (m + j):2 * (m + j) + 2] for j in range(ns)]; K = keys_of(tab, ly, pins_of(ly, box), [tuple(ints[2 * j:2 * j + 2]) for j in range(m)], rad, [tuple(ints[2 * (m + j):2 * (m + j) + 2]) for j in range(ns)]); E.seen[bk] = cen[0]
        head, atoms = L[i].split('\x02', 1); h = re.match(r'(.*\u27e8)(\d+)$', head)
        L[i] = line_of(dict(head=h.group(1), kind=int(h.group(2)), cen=cen, rad=rad, Y=[[Y[2 * (m * x + y):2 * (m * x + y) + 2] for y in range(m)] for x in range(m)], seed=seed, atoms=atoms, keys=[key_numbers(ly, d, s, x) for x in K]))
    return {n: '\n'.join(L) for n, L in files}
