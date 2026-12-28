"""boxes.py: one entry of the tables (a box with all its tubes), read, and the full records made again from it.
An entry is eight streams in the format of xz, one behind the other (a whole table is a file that xz can open): a JSON head and the parts R (rough roots, 32-bit floats), r (radii), a (numbers of the atoms),
c (corrections of the centres), y and e (corrections of the inverses: one byte each, the large ones apart), p (pair rules)."""
import array, json, lzma, os

import tubes as T

PARTS = 'jRracyep'


def unpack(b):
    out = {}
    for k in PARTS: d = lzma.LZMADecompressor(lzma.FORMAT_XZ); out[k] = d.decompress(b); b = d.unused_data
    return json.loads(out['j']), out


class Numbers:
    """whole numbers >= 0 in groups of 7 bits"""
    def __init__(s, b): s.b, s.p = b, 0
    def get(s):
        x = k = 0
        while True:
            c = s.b[s.p]; s.p += 1; x |= (c & 127) << k; k += 7
            if c < 128: return x
    def signed(s): x = s.get(); return -(x >> 1) - 1 if x & 1 else x >> 1


def charts(folder):
    J = json.load(open(os.path.join(folder, 'data', 'charts.json'))); return {c: {v['kind_index']: T.Kind(v) for v in q.values()} for c, q in J.items()}


def grow(t, lo, hi, out):
    """tree of a cover from its short form; out: dict tube number -> box (centre, half width). Short form: a word of the letters 0 1 2 (cut this direction in the middle, first the lower half)
    and . (a tube); or, when a cut is not in the middle, nested lists [direction, place, lower, upper] with tube numbers at the ends"""
    def go(t, lo, hi):
        if word: c = next(word); cut = None if c == '.' else (int(c), (lo[int(c)] + hi[int(c)]) // 2, None, None); n = len(out)
        else: cut, n = (None, t) if isinstance(t, int) else (t, None)
        if cut is None: out[n] = box(lo, hi); return ('L', n)
        a, m, x, y = cut; h, l = list(hi), list(lo); h[a] = m; l[a] = m; x = go(x, lo, h); return ('N', a, m, x, go(y, l, hi))
    word = iter(t) if isinstance(t, str) else None; return go(t, lo, hi)


def box(lo, hi): return [(a + b) // 2 for a, b in zip(lo, hi)], [(b - a) // 2 for a, b in zip(lo, hi)]


def model(raw, G, hs, fix, e=None):
    """cubic model of the common unknown: sums and products in the order of the Lean term; fix: corrections of its coefficients"""
    e = e or [60 - (h - 1).bit_length() for h in hs]; s = [1.0 / (h / T.ONE * 2.0 ** k) for h, k in zip(hs, e)]; fix = iter(fix)

    def go(v, k):
        if v == 3: f = s[0] ** k[0] * s[1] ** k[1] * s[2] ** k[2]; o = 2 * ((k[0] * G + k[1]) * G + k[2]); a, b = (int(round(raw[o + i] * f * T.ONE)) + next(fix) for i in (0, 1)); return ('c', a, b)
        n = 3 - sum(k); parts = [go(v + 1, k + (p,)) for p in range(n + 1)]; q = parts[n]
        for p in range(n - 1, -1, -1): q = ('a', parts[p], ('m', v, q))
        return q
    return e, go(0, ())


def predict(kind, form, cs, hs, z0):
    """units and dropped bits of centres and inverse as tubes.c finds them; an entry of the inverse that is nothing but rounding noise counts as 0"""
    z, cu, cd, yu, yd, raw = T.fit(kind, form, cs, hs, z0); m2 = len(yd); w = len(yu) // m2
    for i in range(m2):
        if yd[i] == 0:
            q = yu[w * i:w * i + w]
            if max(q) < 4096 and min(q) > -4096: yu[w * i:w * i + w] = array.array('q', bytes(8 * w))
    return cu, cd, yu, yd, raw


def restore(kinds, head, st):
    """the box for texts.py: all records with centres, inverses and keys"""
    H = head; d, dy, N, steps = form = tuple(H['form']); lay = T.layout(d); nk = lay.nk; low = lay.low(dy); ny = len(low); cs, hs = H['cs'], H['hs']; lo, hi = [c - h for c, h in zip(cs, hs)], [c + h for c, h in zip(cs, hs)]
    B = dict(H); jobs = [(H.get('ukind', 7), cs, hs)]; B['trees'] = []; cls = [int(c) for c in H['kinds']]
    for k, t in zip(cls, H['trees'] if H['family'] == 'M' else ['.'] * len(cls)): o = {}; B['trees'].append(grow(t, lo, hi, o)); jobs += [(k,) + tuple(o[i]) for i in range(len(o))]
    R = array.array('f'); R.frombytes(st['R']); rad, at, cn, es = (Numbers(st[k]) for k in 'race'); p, recs, group, exc = 0, [], {}, {tuple(q[:3]): q[3] for q in H['drops']}
    for t, (k, c, h) in enumerate(jobs):
        kd = kinds[k]; m = kd.m; cu, cd, yu, yd, raw = predict(kd, form, c, h, [complex(R[p + 2 * i], R[p + 2 * i + 1]) for i in range(m)]); p += 2 * m; own = cn.get()
        if t == 0: uraw = raw
        cen = [cu[nk * i:nk * i + nk] for i in range(2 * m)]
        if own: cen[0], cen[1] = array.array('q', ucen[0]), array.array('q', ucen[1]); cd[0] = ud
        for i in range(m):
            if (t, 0, i) in exc: f = cd[i] - exc[(t, 0, i)]; cd[i] -= f; cen[2 * i], cen[2 * i + 1] = [x << f for x in cen[2 * i]], [x << f for x in cen[2 * i + 1]]
        q = -1
        for _ in range(cn.get()): q += 1 + cn.get(); cen[q // nk][q % nk] += cn.signed()
        if t == 0: ucen, ud = [array.array('q', cen[0]), array.array('q', cen[1])], cd[0]
        n = at.get(); a = H['atoms'][n]; parts = a.split('#'); a = parts[0] + ''.join(str(at.get()) + x for x in parts[1:])
        recs.append(dict(kind=k, cs=c, hs=h, cen=[([x << cd[i] for x in cen[2 * i]], [x << cd[i] for x in cen[2 * i + 1]]) for i in range(m)], rad=[rad.get() for _ in range(m)], atoms=a, y=(yu, yd))); group.setdefault(k, []).append(t)
    fix = array.array('b'); fix.frombytes(st['y']); p = 0
    for k in sorted(group):
        m = kinds[k].m; Y = {t: [] for t in group[k]}
        for i in range(m * m):
            for t in group[k]:
                yu, yd = recs[t]['y']; f = yd[i]; v = yu[2 * ny * i:2 * ny * i + 2 * ny]
                if (t, 1, i) in exc: g = f - exc[(t, 1, i)]; f -= g; v = [x << g for x in v]
                c = fix[p:p + 2 * ny]; p += 2 * ny; v = [x + (y if y != -128 else es.signed()) << f for x, y in zip(v, c)]; e = [[0] * nk, [0] * nk]
                for j, q in enumerate(low): e[0][q] = v[j]; e[1][q] = v[ny + j]
                Y[t].append(e)
        for t in group[k]: recs[t]['Y'] = Y[t]; del recs[t]['y']
    for r in recs: r['keys'] = T.key_polys(kinds[r['kind']], lay, r['cs'], r['hs'], r['cen'], r['rad']); r['ks'] = [T.key_range(q) for q in r['keys']]
    B['u'] = recs[0]; n = len(cls); pr = st['p']; ij = [(i, j) for i in range(n) for j in range(i + 1, n)]; z = len(ij); B['kinds'] = cls
    if H['family'] == 'M':
        e, q = model(uraw, d + 1, hs, H['uq'], H.get('ue')); B['uq'] = dict(e=e, g=cs, q=q, d=H['ud']); B['leaves'], t = [], 1
        for tr in B['trees']: k = size(tr); B['leaves'].append(recs[t:t + k]); t += k
        B['rules'] = {q: (pr[i], pr[z + i], bool(pr[2 * z + i])) for i, q in enumerate(ij)}; B['hull'] = [hull(l) for l in B['leaves']]
    else:
        B['recs'] = recs[1:]; B['ksm'], B['knm'], B['sgm'] = ([[0] * n for _ in range(n)] for _ in range(3))
        for i, (a, b) in enumerate(ij): B['ksm'][a][b], B['knm'][a][b], B['sgm'][a][b] = pr[i], pr[z + i], bool(pr[2 * z + i])
    return B


def size(t): return 1 if t[0] == 'L' else size(t[3]) + size(t[4])


def hull(l):
    """one centre and one range for every key over all tubes of a class"""
    H = []
    for k in range(min(len(r['ks']) for r in l)):
        q = [r['ks'][k] for r in l]; a = (max(x[0] + x[2] for x in q) + min(x[0] - x[2] for x in q)) // 2; b = (max(x[1] + x[2] for x in q) + min(x[1] - x[2] for x in q)) // 2
        H.append((a, b, max(abs(x[0] - a) + abs(x[1] - b) + x[2] for x in q)))
    return H
