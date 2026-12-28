"""tiles.py: the files S<k> of a cell. Such a file holds a list D of whole numbers. Each of them packs the 455 whole numbers of one tile, scale 2^80:
   centre and half widths of a small box in two parameters (4); a cubic polynomial model of one solution of the seven equations over it (7 x 20, and 7 radii that are 0);
   an approximate inverse of the matrix of derivatives, its entries linear polynomials (294); the radii of the tube (9); the kind of the test (1).
The solution at the centre and the box determine all but the radii: the rest was computed in double arithmetic and is computed here again, digit for digit (tile_numbers.py).
A line of the table keeps, tile by tile: the box; the solution at the centre, as a small difference to what some Newton steps find from the cubic model of a neighbouring tile (or from a
start value with a few digits); the few numbers that differ in the last place because the start value has more digits than the file; the radii.
decode(line, sky) -> text; sky = True for the lines S, False for the lines H."""
import math, struct
import tile_numbers as E
SC = 1 << 80; HEAD = 'import HpG354L.PackV3\n\nset_option Elab.async false\n\nnamespace %s\nopen HpG354L.PackV1 HpG354L.PackV3\n\nnoncomputable def D : List Nat := [%s]\n\n'
bits = lambda x: struct.unpack('<q', struct.pack('<d', x))[0]
unbits = lambda b: struct.unpack('<d', struct.pack('<q', b))[0]
def f80(x):
    """x 2^80, rounded to a whole number"""
    if x == 0.0: return 0
    m, e = math.frexp(x); m = int(m * 9007199254740992.0); s = e + 27
    return m << s if s >= 0 else (m + (1 << (-s - 1))) >> -s
back = lambda n: n / SC
def pack(v):
    z = [2 * n if n >= 0 else -2 * n - 1 for n in v]; w = k = max(1, max(x.bit_length() for x in z))
    while len(z) > 1:                       # neighbours put together, again and again: the same as the sum of z[i] 2^(w i)
        if len(z) & 1: z.append(0)
        z = [x | y << k for x, y in zip(z[::2], z[1::2])]; k *= 2
    return w | z[0] << 8
def frame(mod, flag, ns):
    n = len(ns); f = 'true' if flag else 'false'; ch = ['  ']; ch += ['all_stepK (D := D) (k := %d) c%d (' % (k, k) for k in range(n)]
    return HEAD % (mod, ',\n  '.join('0x%x' % N for N in ns)) + ''.join('theorem c%d : tileOkK %s (nthD D %d) = true := by decide +kernel\n' % (k, f, k) for k in range(n)) + \
        'theorem e : (D.drop %d).all (tileOk %s) = true := by decide +kernel\nset_option maxRecDepth 100000 in\ntheorem ok : D.all (tileOk %s) = true :=\n' % (n, f, f) + ''.join(ch) + 'e' + ')' * n + '\n\nend %s\n' % mod
def at(z, u, v):
    """the cubic model at another point"""
    m = (1.0, u, v, u * u, u * v, v * v, u * u * u, u * u * v, u * v * v, v * v * v); r = []
    for t in z:
        p, q = t[0]
        for k in range(1, 10): p += m[k] * t[k][0]; q += m[k] * t[k][1]
        r.append((p, q))
    return r
def size(p):
    """|p| for a complex number, correctly rounded"""
    a, b = p[0].as_integer_ratio(), p[1].as_integer_ratio(); d = max(a[1], b[1]); n = (a[0] * (d // a[1])) ** 2 + (b[0] * (d // b[1])) ** 2
    if n == 0: return 0.0
    k = max(0, 60 - n.bit_length() // 2); r = math.isqrt(n << 2 * k); r = 2 * r + (r * r != n << 2 * k)
    return r / (d << (k + 1))
def radii0(zm): return [max(1, f80(max(size(p), 0.1))) for p in zm]
def middle(q): return [(back(q[2 * i]), back(q[2 * i + 1])) for i in range(7)]
def apply1(x, k):
    P = f80(x); return P + k if abs(P) < 1 << 53 else f80(unbits(bits(x) + k))
BACK = 8
def guess(old, b, sky):
    z, o = old; return E.polish(at(z, (b[0] - o[0]) / o[1], (b[2] - o[2]) / o[3]), b[0], b[2], sky)
def rough(q, e): return middle([x << (80 - e) for x in q])
def numbers(M):
    z, Y0, Y1, Y2 = M; h = [f80(c) for r in z for p in r for c in p]
    for a, b, c in zip(Y0, Y1, Y2):
        for p in zip(a, b, c): h += [f80(p[0][0]), f80(p[0][1]), f80(p[1][0]), f80(p[1][1]), f80(p[2][0]), f80(p[2][1])]
    return h
def boxes(t):
    box = []
    for c in range(4):
        w = [int(x) for x in t[c].split(' ')]; s, col = w[0], w[1:]
        if c in (0, 2):
            for i in range(1, len(col)): col[i] += col[i - 1]
        box.append([x << s for x in col])
    return box
def decode(line, sky):
    t = line.rstrip('\n').split('\t'); mod, flag = t[0], t[1] == '1'; box = boxes(t[2:6]); Z, X, rc, rt, S, kk = t[6].split(','), t[7].split(','), t[8].split(' '), t[9].split(' '), t[10].split(','), t[11].split(' '); ns = []; past = []
    for n in range(len(kk)):
        bi = [box[c][n] for c in range(4)]; b = [back(q) for q in bi]; w = Z[n].split(' ')
        if w[0] == '!': zi = [int(x) for x in w[1:]]
        else:
            if w[0][0] == '~': e = int(w[0][1:]); p = E.polish(rough([int(x) for x in w[1:15]], e), b[0], b[2], sky); w = w[15:]
            elif w[0][0] == '@': p = guess(past[-int(w[0][1:])], b, sky); w = w[1:]
            else: p = guess(past[-1], b, sky)
            zi = [apply1(p[i][s], int(w[2 * i + s])) for i in range(7) for s in (0, 1)]
        zm = middle(zi); M = E.series(zm, *b, sky); h = numbers(M) + [0] * 7
        for q in X[n].split(' ') if X[n] else []: i, d = q.split(':'); h[int(i)] += int(d)
        s = radii0(zm)
        if S[n].startswith('='): s = [apply1(back(x), int(k)) for x, k in zip(s, S[n][1:].split(' '))]
        elif S[n]: s = [int(x) for x in S[n].split(' ')]
        v = bi + [q for i in range(7) for q in h[20 * i:20 * i + 20] + [h[434 + i]]] + h[140:434] + [int(rc[n]), int(rt[n])] + s + [int(kk[n])]
        ns.append(pack(v)); past.append((M[0], b)); past = past[-BACK:]
    return frame(mod, flag, ns)
