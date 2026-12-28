"""tiles.py: the files AL2FK_<wall>_<number>. Such a file holds up to 768 tiles; each is one whole number that packs the 455 whole numbers of a tile, scale 2^80, in fields of 104 binary digits, each moved up by 2^103:
   centre and half widths of a small box in two parameters (4); a cubic polynomial model of one solution of the seven equations over it (7 x 20, and 7 radii that are 0);
   an approximate inverse of the matrix of derivatives, its entries linear polynomials (294); the radii of the tube (9); the kind of the test (1).
The solution at the centre and the box determine all but the radii. They were computed in one of two ways, and are computed here again, digit for digit, on every machine:
   FIRST KIND, double arithmetic with the last digits of a numerical library (tile_numbers.py); SECOND KIND, where Newton's method in double arithmetic did not settle: 60 decimal digits (exact.py).
One line of the table is one file, its parts are separated by TAB:
   name of the file | groups of tiles: name, number of tiles, S or H (the two forms of the last digits), marks (0, 1, or one digit a tile: 1 = the tile has a second theorem) |
   the box, four columns (a shift, then the numbers; centres as differences to the tile before) | the solution at the centre of each tile, as 14 small differences to what some Newton steps find
   from the cubic model of the tile before (@j: of the tile j places before; ~e: from a start value with e binary digits that stands there; !: the 14 numbers themselves);  =j , =~e: second kind, found from such a start, without differences |
   the few numbers that differ in the last place, place:difference (second kind: in units of 2^-80) | two radii, two columns | the seven other radii, where they differ from the rule | the kind of the test
decode(line) -> text;  encode(name, text) -> line"""
import math, re, struct
import exact as X
import tile_numbers as E
SC = 1 << 80; OFF = 1 << 103; BACK = 8
HEAD = 'import HpureTM5R3_v2\nimport AL2FTileCodecV1\n\nset_option Elab.async false\nset_option autoImplicit false\n'
GROUP = 'namespace AL2F_%s\nopen HpureTM3ProtoV3 HpureTM5ResV2 HpureTM5R3V2\n\n'
TILE = 'noncomputable def t%d : TileCert := AL2FTileCodecV1.tileOf 0x%s\ntheorem t%d_ok : checkTileHybR3 t%d = true := by decide +kernel\n'
SECOND = 'theorem t%d_nz : checkD0D1Nz t%d = true := by decide +kernel\n'
bits = lambda x: struct.unpack('<q', struct.pack('<d', x))[0]
unbits = lambda b: struct.unpack('<d', struct.pack('<q', b))[0]
back = lambda n: n / SC
def f80(x):
    """x 2^80, rounded to a whole number"""
    if x == 0.0: return 0
    m, e = math.frexp(x); m = int(m * 9007199254740992.0); s = e + 27
    return m << s if s >= 0 else (m + (1 << (-s - 1))) >> -s
def step(x, k):
    """k steps away from the double x: in units of 2^-80 where x is small, else in units of its last place"""
    P = f80(x); return P + k if abs(P) < 1 << 53 else f80(unbits(bits(x) + k))
def steps(x, n):
    """the k with step(x, k) = n, or None"""
    P = f80(x); k = n - P if abs(P) < 1 << 53 else bits(back(n)) - bits(x)
    return k if abs(k) < 1 << 62 and step(x, k) == n else None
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
def rule(zm): return [max(1, f80(max(size(p), 0.1))) for p in zm]
def middle(q): return [(back(q[2 * i]), back(q[2 * i + 1])) for i in range(7)]
def guess(old, b, sky): z, o = old; return E.polish(at(z, (b[0] - o[0]) / o[1], (b[2] - o[2]) / o[3]), b[0], b[2], sky)
def rough(q, e): return middle([x << (80 - e) for x in q])
def at_start(old, b): z, o = old; return at(z, (b[0] - o[0]) / o[1], (b[2] - o[2]) / o[3])
def true_root(s, bi):
    """the solution next to s with 240 binary places, or None"""
    if not all(abs(t) < 1e9 for p in s for t in p): return None
    return X.newton(X.fixed([t for p in s for t in p]), bi[0] << (X.P - 80), bi[2] << (X.P - 80))
def second(root, bi):
    M = X.series(root, *[t << (X.P - 80) for t in bi]); return X.numbers(M) if M else None
def cubic(h): return [[(back(h[20 * i + 2 * k]), back(h[20 * i + 2 * k + 1])) for k in range(10)] for i in range(7)]
def numbers(M):
    z, Y0, Y1, Y2 = M; h = [f80(c) for r in z for p in r for c in p]
    for a, b, c in zip(Y0, Y1, Y2):
        for p in zip(a, b, c): h += [f80(p[0][0]), f80(p[0][1]), f80(p[1][0]), f80(p[1][1]), f80(p[2][0]), f80(p[2][1])]
    return h
def tag(kk, v): s = ''.join(['%026x' % (x + OFF) for x in reversed(v)]); return '%x' % kk + s if kk else s.lstrip('0')
def boxes(t):
    box = []
    for c in range(4):
        w = [int(x) for x in t[c].split(' ')]; s, col = w[0], w[1:]
        if c in (0, 2):
            for i in range(1, len(col)): col[i] += col[i - 1]
        box.append([x << s for x in col])
    return box
def groups(s):
    for g in s.split(' '): n, k, f, m = g.split(':'); k = int(k); yield n, k, f == 'S', [x == '1' for x in (m * k if len(m) == 1 else m)]
def decode(line):
    t = line.rstrip('\n').split('\t'); box = boxes(t[2:6]); Z, D, rc, rt, S, kk = t[6].split(','), t[7].split(','), t[8].split(' '), t[9].split(' '), t[10].split(','), t[11].split(' '); past = []; n = 0; out = [HEAD]
    for name, count, sky, mark in groups(t[1]):
        out.append(GROUP % name if len(out) == 1 else '\n' + GROUP % name)
        for k in range(count):
            bi = [box[c][n] for c in range(4)]; b = [back(q) for q in bi]; w = Z[n].split(' ')
            two = w[0][0] == '='
            if two: s = rough([int(x) for x in w[1:15]], int(w[0][2:])) if w[0][1] == '~' else at_start(past[-int(w[0][1:])], b); h = second(true_root(s, bi), bi); zi = [h[20 * i + s] for i in range(7) for s in (0, 1)]
            elif w[0] == '!': zi = [int(x) for x in w[1:]]
            else:
                if w[0][0] == '~': e = int(w[0][1:]); p = E.polish(rough([int(x) for x in w[1:15]], e), b[0], b[2], sky); w = w[15:]
                elif w[0][0] == '@': p = guess(past[-int(w[0][1:])], b, sky); w = w[1:]
                else: p = guess(past[-1], b, sky)
                zi = [step(p[i][s], int(w[2 * i + s])) for i in range(7) for s in (0, 1)]
            zm = middle(zi)
            if two: old = cubic(h)
            else: M = E.series(zm, *b, sky); h = numbers(M); old = M[0]
            for q in D[n].split(' ') if D[n] else []: i, d = q.split(':'); i = int(i); h[i] = h[i] + int(d) if two else step(back(h[i]), int(d))
            s = rule(zm)
            if S[n].startswith('='): s = [step(back(x), int(d)) for x, d in zip(s, S[n][1:].split(' '))]
            elif S[n]: s = [int(x) for x in S[n].split(' ')]
            v = bi + [q for i in range(7) for q in h[20 * i:20 * i + 20] + [0]] + h[140:434] + [int(rc[n]), int(rt[n])] + s
            out.append(TILE % (k, tag(int(kk[n]), v), k, k) + (SECOND % (k, k) if mark[k] else '') + '\n'); past.append((old, b)); past = past[-BACK:]; n += 1
        out.append('end AL2F_%s\n' % name)
    return ''.join(out) + '\n'
J = lambda c: ' '.join('%d' % x for x in c)
def near(p, zi):
    r = [steps(p[i][s], zi[2 * i + s]) for i in range(7) for s in (0, 1)]
    return None if None in r or sum(abs(k).bit_length() for k in r) >= 0.6 * sum(abs(n).bit_length() for n in zi) - 40 else r
def fields(h):
    h = h.rjust(26 * 454 + 1, '0'); m = len(h); return [int(h[m - 26 * (k + 1):m - 26 * k], 16) - OFF for k in range(454)], int(h[:m - 26 * 454], 16)
def digits(n): return abs(n).bit_length() - ((n & -n).bit_length() - 1) if n else 0
def radii(v, zm, RC, RT, S, KK, kk):
    RC.append(v[445]); RT.append(v[446]); KK.append(kk); s0 = rule(zm); s = v[447:454]
    if s == s0: S.append('')
    else: k = [steps(back(c), a) for a, c in zip(s, s0)]; S.append('=' + J(k) if None not in k and all(abs(q) < 9 for q in k) else J(s))
def encode(name, text):
    G = []
    for g in re.finditer(r'namespace AL2F_(\S+)\n(.*?)end AL2F_\1\n', text, re.S):
        T = re.findall(r'noncomputable def t(\d+) : TileCert := AL2FTileCodecV1\.tileOf 0x([0-9a-f]+)\ntheorem t\1_ok [^\n]*\n(theorem t\1_nz [^\n]*\n)?', g[2]); assert [int(a) for a, _, _ in T] == list(range(len(T))) and T; G.append((g[1], [fields(h) for _, h, _ in T], [bool(z) for _, _, z in T]))
    head = []; col = [[], [], [], []]; Z, XX, RC, RT, S, KK = [], [], [], [], [], []; past = []
    for gname, V, mark in G:
        def have(v): return [x for i in range(7) for x in v[4 + 21 * i:24 + 21 * i]] + v[151:445]
        def one(v, sky): b = [back(x) for x in v[:4]]; zi = [v[4 + 21 * i + s] for i in range(7) for s in (0, 1)]; M = E.series(middle(zi), *b, sky); h = numbers(M); H = have(v); return M, b, zi, [(i, x, y) for i, (x, y) in enumerate(zip(h, H)) if x != y]
        score = [0, 0]; first = {}; two = [any(digits(x) > 53 for x in have(v)) for v, _ in V]
        for n, (v, kk) in enumerate(V):
            if two[n]: continue
            for sky in (0, 1): first[n, sky] = one(v, bool(sky)); score[sky] += len(first[n, sky][3])
            if len(first) >= 4 and score[0] != score[1]: break
        sky = score[1] <= score[0]; m = ''.join('1' if x else '0' for x in mark); head.append('%s:%d:%s:%s' % (gname, len(V), 'S' if sky else 'H', m[0] if len(set(m)) == 1 else m))
        for n, (v, kk) in enumerate(V):
            assert all(v[24 + 21 * i] == 0 for i in range(7)); code = None
            if two[n]:
                b = [back(x) for x in v[:4]]; zi = [v[4 + 21 * i + s] for i in range(7) for s in (0, 1)]; H = have(v); best = None
                for kind, start in [('=%d' % j, at_start(past[-j], b)) for j in range(1, len(past) + 1)] + [('=~%d %s' % (e, J(q)), rough(q, e)) for e in (14, 20, 26, 32, 44) for q in [[(x + (1 << (79 - e))) >> (80 - e) for x in zi]]]:
                    r = true_root(start, v[:4]); h = second(r, v[:4]) if r and max(abs(X.r80(t) - y) for t, y in zip([t for p in r for t in p], zi)) < 1 << 40 else None
                    if h: best = (kind, h); break
                assert best, 'no root next to the numbers'
                code, h = best; D = [(i, x, y) for i, (x, y) in enumerate(zip(h, H)) if x != y]; assert len(D) <= 440 // 4, 'second kind, but %d other numbers' % len(D)
                Z.append(code); past.append((cubic(h), b)); past = past[-BACK:]; zm = middle(zi); x = ['%d:%d' % (i, y - a) for i, a, y in D]
                XX.append(' '.join(x)); radii(v, zm, RC, RT, S, KK, kk); [col[c].append(v[c]) for c in range(4)]; continue
            M, b, zi, D = first.get((n, int(sky))) or one(v, sky); zm = middle(zi)
            for j in range(1, len(past) + 1):
                p = guess(past[-j], b, sky); c = near(p, zi) if p is not None else None
                if c is not None: code = ('' if j == 1 else '@%d ' % j) + J(c); break
            if code is None:
                for e in (20, 32, 44):
                    q = [(x + (1 << (79 - e))) >> (80 - e) for x in zi]; p = E.polish(rough(q, e), b[0], b[2], sky); c = near(p, zi) if p is not None else None
                    if c is not None: code = '~%d %s %s' % (e, J(q), J(c)); break
            Z.append(code or '! ' + J(zi)); past.append((M[0], b)); past = past[-BACK:]
            x = []
            for i, a, y in D: k = steps(back(a), y); assert k is not None, 'a number that is no double'; x.append('%d:%d' % (i, k))
            XX.append(' '.join(x)); radii(v, zm, RC, RT, S, KK, kk); [col[c].append(v[c]) for c in range(4)]
    B = []
    for c in range(4):
        w = col[c]; s = 0
        while all(not (x >> s) & 1 for x in w) and s < 80: s += 1
        w = [x >> s for x in w]; B.append('%d ' % s + J([w[0]] + [y - x for x, y in zip(w, w[1:])] if c in (0, 2) else w))
    return '\t'.join([name, ' '.join(head)] + B + [','.join(Z), ','.join(XX), J(RC), J(RT), ','.join(S), J(KK)])
