"""write_tube.py DATA OUT [-j N] NAME [NAME ..] | @LIST: writes the Lean files ZF9.<tube>.* of tubes with three near zeros below OUT.  NAME is a tube (k05) or one file (ZF9.k05.V4.C112_3); @LIST: a
file with one name a line.  -j N: N processes side by side.

What the files prove.  A tube is a set of masses (three variables t0, t1, t2, scaled to -1 .. 1) together with a disc for one complex unknown xi; inside, one equation R(t, xi) = 0 (the free row) is
left, and it has at most three zeros in the disc.  The theorem `kill` says: every zero of the tube has the property `ZF9.MixZ.QZ` (a first relation between four numbers fails for all signs, or the
linearized equations of the four bodies have no solution), for all masses of the tube or for those in the strips that are needed.  The box of the masses is cut into 4 x 4 x 4 start boxes and these into smaller boxes.  Over one box the zeros are held in a few small cells of the disc
(or the whole disc is cut into rectangles), 33 expressions are written there as linear forms with an error, and every cell passes one of two tests (.t1: the first relation fails for all signs; .mz: the same, and for the signs where it may hold a matrix shows that the linear system has no solution).

What is found and what is computed.  A search in floating point found the boxes, the places of the zeros and the numbers of the tests; they stand in DATA/<tube>/<start box>.txt.xz as they stand in
Lean ( | = end of a line).  This program computes everything else in exact whole numbers: the coefficients of all expressions over a box, their values on a cell, the joins, the walls, the strips.
All lengths are whole numbers in units of 2^-40.  Lean checks every theorem anew, by `decide +kernel`; a wrong number would only make it refuse."""
import sys, os, re, json, lzma, glob, multiprocessing
from fractions import Fraction as Q
F40 = 1 << 40; Z = (0, 0)

# ---- linear forms (c, l0, .., l4, r): c + sum l_i e_i +- r over |e_i| <= 1; pairs = complex numbers
def size(z): a, b = abs(z[0]), abs(z[1]); return max(a, b) + (min(a, b) + 1) // 2
def add(f, g): return tuple((a[0] + b[0], a[1] + b[1]) for a, b in zip(f[:-1], g[:-1])) + (f[-1] + g[-1],)
def mul(f, g):
    (a, b), (c, d) = f[0], g[0]; o = [((a * c - b * d) >> 40, (a * d + b * c) >> 40)]; F = G = 0
    for (p, q), (u, v) in zip(f[1:6], g[1:6]): o.append(((a * u - b * v + c * p - d * q) >> 40, (a * v + b * u + c * q + d * p) >> 40)); F += size((p, q)); G += size((u, v))
    r, s = f[6], g[6]; return tuple(o) + ((F * G + ((size(f[0]) + F) * s + (size(g[0]) + G + s) * r)) // F40 + 13,)
def power(f, n, mul, one):
    r = one
    for _ in range(n): r = mul(r, f)
    return r
def value(x, L):
    """a polynomial with the coefficients L (forms) at the form x"""
    (a, b), X, xr = x[0], x[1:6], x[6]; sx = sum(map(size, X)); mx = size(x[0]) + sx; c = d = 0; R = [Z] * 5; r = 0
    for f in reversed(L):
        s = 0; O = []
        for (p, q), (u, v), (k, l) in zip(X, R, f[1:6]): s += size((u, v)); O.append(((((a * u - b * v + c * p - d * q) >> 40) + k), ((a * v + b * u + c * q + d * p) >> 40) + l))
        r = f[6] + (sx * s + (mx * r + (size((c, d)) + s + r) * xr)) // F40 + 13; c, d = ((a * c - b * d) >> 40) + f[0][0], ((a * d + b * c) >> 40) + f[0][1]; R = O
    return ((c, d),) + tuple(R) + (r,)
def polys(P, T, mul, one, low):
    """coefficients of a polynomial in xi over the box T of the masses: each is (real part, imaginary part), lists of [[i, j, k], v] = v t0^i t1^j t2^k"""
    memo = {}; n = len(one) - 1
    def mono(k):
        k = tuple(k)
        if k not in memo: memo[k] = mul(mul(power(T[0], k[0], mul, one), power(T[1], k[1], mul, one)), power(T[2], k[2], mul, one))
        return memo[k]
    o = []
    for re_, im in P:
        s = [0] * (2 * n); r = 0
        for k, v in re_:
            m = mono(k); r += abs(v) * m[-1]
            for i in range(n): s[2 * i] += v * m[i][0]; s[2 * i + 1] += v * m[i][1]
        for k, v in im:
            m = mono(k); r += abs(v) * m[-1]
            for i in range(n): s[2 * i] -= v * m[i][1]; s[2 * i + 1] += v * m[i][0]
        o.append(tuple((s[2 * i] >> 40, s[2 * i + 1] >> 40) for i in range(n)) + (r // F40 + low,))
    return o
def forms(P, E, A, h):
    """coefficients as linear forms in the masses; E = error of the whole polynomial"""
    T = [((A[j], 0),) + tuple((h[j], 0) if i == j else Z for i in range(5)) + (0,) for j in range(3)]; one = ((F40, 0),) + (Z,) * 5 + (0,); o = polys(P, T, mul, one, 13); o[0] = o[0][:6] + (o[0][6] + E // (1 << 24) + 1,); return o

# ---- forms of second order in the masses: (c, l0, l1, l2, q00, q01, q02, q11, q12, q22, r)
PAIRS = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
def cross(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def qmul(f, g):
    o = []; two = lambda *z: o.append((sum(x[0] for x in z) >> 40, sum(x[1] for x in z) >> 40)); two(cross(f[0], g[0]))
    for i in (1, 2, 3): two(cross(f[0], g[i]), cross(g[0], f[i]))
    for n, (i, j) in enumerate(PAIRS): two(cross(f[0], g[4 + n]), cross(g[0], f[4 + n]), cross(f[1 + i], g[1 + j]), *([] if i == j else [cross(f[1 + j], g[1 + i])]))
    lf, lg, sf, sg = sum(map(size, f[1:4])), sum(map(size, g[1:4])), sum(map(size, f[4:10])), sum(map(size, g[4:10])); return tuple(o) + ((lf * sg + sf * lg + sf * sg + ((size(f[0]) + lf + sf) * g[10] + (size(g[0]) + lg + sg + g[10]) * f[10])) // F40 + 21,)
def qforms(P, E, A, h):
    T = [((A[j], 0),) + tuple((h[j], 0) if i == j else Z for i in range(3)) + (Z,) * 6 + (0,) for j in range(3)]; o = polys(P, T, qmul, ((F40, 0),) + (Z,) * 9 + (0,), 21); o[0] = o[0][:10] + (o[0][10] + E // (1 << 24) + 1,); return o
def linear(f): return tuple(map(tuple, f[:4])) + (Z, Z, f[10] + sum(map(size, f[4:10])))

# ---- the text of a file
NUM = str.maketrans('⟨⟩()', '[][]'); lit = lambda t: json.loads(t.translate(NUM).replace('true', '1').replace('false', '0'))
af = lambda f: '⟨%s,%d⟩' % (','.join('(%d,%d)' % z for z in f[:-1]), f[-1]); afs = lambda F: '[%s]' % ',\n '.join(map(af, F)); bx = lambda A, h: '⟨%d,%d,%d,%d,%d,%d⟩' % (A[0], h[0], A[1], h[1], A[2], h[2])
HD = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
OP = 'open LBHK.Aff5 LBHK.Ang LBHK.AngT T1CCA.MixE ZF9.Pin ZF9.Cell ZF9.Tree\n'
OPT = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2 PK2.RG LBHK.ChartP LBHK.AngT ZF9.Red ZF9.Cell ZF9.Tree\n'
BY = 'generated by write_tube.py'
def start(b): return [((2 * int(i) - 3) * F40) // 4 for i in b], [F40 // 4] * 3
def halves(t, q): x, y, a, b = q; return ((x - a // 2, y, a // 2, b), (x + a // 2, y, a // 2, b)) if t == 'x' else ((x, y - b // 2, a, b // 2), (x, y + b // 2, a, b // 2))
def cut(ax, A, h): g = list(h); g[ax] = h[ax] // 2; L, R = list(A), list(A); L[ax] -= g[ax]; R[ax] += g[ax]; return L, R, g
def cells(md, moving):
    """the cells of the disc that hold the zeros over a box, out of the numbers of the leaf"""
    if md[0] != '.old' and not md.startswith('.str') and not md.startswith('.old'): d = lit(md.split(' ', 1)[1]); three = [(z, r) for z, r in zip(d[:3], d[-3:])]; ax = []          # .thr, .thd: three single zeros
    else:
        # .str: a pair b +- sqrt s on one of two axes, and a single zero b + g
        a = re.fullmatch(r'(?:\.old \()?\.str (⟨.*⟩) (\d+) \((-?\d+)\) \((-?\d+)\) (⟨\w+,\d+,\[[\d,]*\]⟩) (⟨\w+,\d+,\[[\d,]*\]⟩)\)?', md, re.S); d = lit(a.group(1)); tw = int(a.group(2)); b, g = d[0], d[2]; three = [([[x[0] + y[0], x[1] + y[1]] for x, y in zip(b[:10], g[:10])] + [b[10] + g[10]], d[10])]; ax = []; B = linear(b)
        for k in (5, 6):
            on, w, ws = lit(a.group(k))
            if not on: continue
            mk = (lambda c, s, u: add(B, ((c, 0), Z, Z, Z, (s, 0), (0, u), 0))) if k == 5 else (lambda c, s, u: add(B, ((0, c), Z, Z, Z, (0, s), (u, 0), 0))); ax += [mk(0, tw, tw)] + [mk(tw + (2 * i + 1) * w, w, u) for i, u in enumerate(ws)] + [mk(-(tw + (2 * i + 1) * w), w, u) for i, u in enumerate(ws)]
    o = []
    for z, r in three: f = linear(z); o.append(f[:4] + ((r, 0), (0, r), f[6]) if moving else f[:6] + (f[6] + r,))
    return o + ax
def cell(x, cz, CF): return '⟨%s,\n %s⟩' % (afs([value(x, L) for L in CF[:13 if cz.startswith('.t1') else 33]]), cz)

class Tube:
    def __init__(s, data, name):
        s.dir = '%s/%s' % (data, name); s.t = name
        with lzma.open(s.dir + '/tube.json.xz', 'rt', encoding='utf-8') as f: s.d = json.load(f)
        s.ns = 'ZF9.' + name; s.q = 'LBHK.F09' + name; s.H = s.d['hole']; s.box = {}
    def starts(s): return sorted(os.path.basename(f)[:3] for f in glob.glob(s.dir + '/[0-3][0-3][0-3].txt.xz'))
    def load(s, b):
        """the records of one start box: files with their leaves, and the join"""
        if b in s.box: return s.box[b]
        files, join, cur, last = {}, None, None, None
        with lzma.open('%s/%s.txt.xz' % (s.dir, b), 'rt', encoding='utf-8') as f:
            for l in f:
                k, *a = l.rstrip('\n').replace('|', '\n').split('\t')
                if k == 'F': cur = files[a[0]] = dict(style=a[1], jobs=[])
                elif k == 'L': last = []; cur['jobs'].append(('L', int(a[0]), json.loads(a[1]), int(a[2]), a[3] == 'D', a[4], a[5], last))
                elif k == 'G': g = ('G', int(a[0]), a[1], json.loads(a[2]), int(a[3]), []); cur['jobs'].append(g)
                elif k == 'P': last = []; g[5].append((int(a[0]), json.loads(a[1]), a[2], last))
                elif k == 'c': last.append(a[0])
                elif k == 'J': join = (a[0], a[1].split(' '))
        s.box = {b: (files, join)}; return s.box[b]

    # -- files with leaves
    def leaf_file(s, m, f):
        d = s.d; b = m.rsplit('_', 1)[0]; ix = '(%s)' % ', '.join(b[-3:]); full = '%s.%s' % (s.ns, b); o = []; names = []; parts = []
        for j in f['jobs']:
            if j[0] == 'L':
                _, i, B, n, moving, quo, md, cs = j; A, h = B[::2], B[1::2]; CF = [forms(p, e, A, h) for p, e in zip(d['P'], d['E'])]; X = cells(md, moving); assert len(X) == len(cs)
                o.append('theorem l%d : Good D %s := %s ⟨%d,\n %s,\n %s,\n %s,\n %s,\n [%s]⟩ (by decide +kernel)\n' % (i, bx(A, h), 'good_leafD' if moving else 'good_leaf', n, afs(qforms(d['R'], d['ER'], A, h)), '[%s]' % ',\n'.join(map(afs, CF[:n])), quo, md, ',\n'.join(cell(x, c, CF) for x, c in zip(X, cs)))); names.append('l%d' % i); parts.append(names[-1])
            else:
                _, i, k, B, n, P = j; A, h = B[::2], B[1::2]; CF = [forms(p, e, A, h) for p, e in zip(d['P'], d['E'])]
                g = 'def l%s_CR : List AF := %s\n\ndef l%s_CF : List (List AF) := [%s]\n\ntheorem l%s_hC : boxC1 D %s %d l%s_CR l%s_CF = true := by decide +kernel\n' % (k, afs(forms(d['R'], d['ER'], A, h)), k, ',\n'.join(map(afs, CF[:n])), k, bx(A, h), n, k, k); w = []
                for p, q, tree, cs in P:
                    it = iter(tree); ci = iter(cs)
                    def tx(q):
                        c = next(it)
                        if c == 'o': return '.out'
                        if c == 'v': return '.void'
                        if c == 'k': return '.kill %s' % cell(((q[0], q[1]), Z, Z, Z, (q[2], 0), (0, q[3]), 0), next(ci), CF)
                        u, v = halves(c, q); u = tx(u); return '.n%s (%s) (%s)' % (c, u, tx(v))
                    q = tuple(q); w.append('theorem l%d_p%d : GoodS D %s (%d) (%d) %d %d := gs_grid (by decide) l%s_hC\n (%s) (%d) (%d) %d %d (by decide +kernel)\n' % ((i, p, bx(A, h)) + q + (k, tx(q)) + q)); parts.append('l%d_p%d' % (i, p))
                o.append(g + '\n'.join(w))
        if f['style'] != 'm': parts = names + [p for p in parts if '_' in p]
        num = [j[1] for j in f['jobs']]; what = dict(r='boxes %d to %d of the start box %s' % (num[0], num[-1], ix), p='boxes of the start box %s' % ix, m='boxes of the start box %s outside the first walls' % ix)[f['style']]; new = any(j[0] == 'L' and j[4] for j in f['jobs']); grid = any(j[0] == 'G' for j in f['jobs'])
        return 'import %s.Dat\n%s%s\n%s\n/-! # %s.%s (%s): %s -/\n\nnamespace %s\n\n%s%s\n%s\nend %s\n\n%s\n' % (s.ns, 'import ZF9.LeafDV1\n' if new else '', 'import FMXG.GridV3\n' if grid else '', HD, s.ns, m, BY, what, full, OP, 'open FMXG\n' if grid else '', '\n'.join(o), full, '\n'.join('#print axioms %s.%s' % (full, p) for p in parts))

    # -- the join of one start box
    def inside(s, A, h): H = s.H and s.H['box']; return bool(H) and all(H[2 * i] - H[2 * i + 1] <= A[i] - h[i] and A[i] + h[i] <= H[2 * i] + H[2 * i + 1] for i in range(3))
    def meets(s, A, h): H = s.H and s.H['box']; return bool(H) and all(abs(A[i] - H[2 * i]) < h[i] + H[2 * i + 1] for i in range(3))
    def join_file(s, m, code, files):
        b = m[-3:]; ix = '(%s)' % ', '.join(b); A0, h0 = start(b); hole = s.meets(A0, h0); whole = s.d['kind'] == 'whole'; st, nd, g = ('Good D', 'nd', '%s') if whole else ('GoodH D wl hole', 'hd', '(gh %s)') if hole else ('GoodW D wl', 'wd', '(gw %s)'); it = iter(code); tx = []; cnt = [0]; strips = {}; seen = []; grids = []
        def new(k): cnt[0] += 1; return '%s%d' % (k, cnt[0])
        def grid(A, h, q):
            c = next(it)
            if c not in 'xy': seen.append(c); return c
            u, v = halves(c, q); u = grid(A, h, u); v = grid(A, h, v); n = new('q'); tx.append('  have %s : GoodS D %s (%d) (%d) %d %d := gs_%s %s %s (by decide)' % ((n, bx(A, h)) + q + (c, u, v))); return n
        def go(A, h):
            c = next(it)
            if c == 'w': t = '(wout (B := %s) (by decide))' % bx(A, h); return '(hw %s)' % t if hole else t
            if c == 'h': return '(hh (B := %s) (by decide))' % bx(A, h)
            if c == 'q': i = len(seen); t = '(good_of_sq %s)' % grid(A, h, (0, 0, F40, F40)); grids.append(seen[i]); del seen[i + 1:]; return g % t
            if c in '012': ax = int(c); L, R, k = cut(ax, A, h); u = go(L, k); v = go(R, k); n = new('n'); tx.append('  have %s : %s %s := %s%d %s %s (by decide)' % (n, st, bx(A, h), nd, ax, u, v)); return n
            if c[0] == 's': strips[int(c[1:])] = bx(A, h); return g % c
            seen.append(c); return g % c
        names_ = list(code); r = go(A0, h0); old = [c for c in seen if '.' in c]; nold = len(old); n = len(seen); mods = ['%s.%s' % (s.ns, f) for f in files if f.rsplit('_', 1)[0] == m]; where = {}
        for f, x in files.items():
            for j in x['jobs']: where.update({'%s.%s.%s' % (s.ns, f.rsplit('_', 1)[0], w): '%s.%s' % (s.ns, f) for w in (['l%d' % j[1]] if j[0] == 'L' else ['l%d_p%d' % (j[1], p[0]) for p in j[5]])})
        use = sorted({where[c] for c in names_ if c.startswith('ZF9.')}); k = len(strips); hyp = ''.join('(s%d : Good D %s) ' % (i, strips[i]) for i in sorted(strips)); full = '%s.%s' % (s.ns, m)
        if m[0] == 'B': imp = ([] if whole else [s.ns + '.Wl']) + mods; imp = '\n'.join('import ' + i for i in imp) + ('\n' if not whole and not mods else ''); what = ('the start box %s from its %d boxes%s' if whole else 'the start box %s inside the walls from its %d boxes%s') % (ix, n, ' and %d boxes of the strip round the triple curve' % k if k else '')
        else: imp = 'import %s.V4.Wl\n%s\n%s' % (s.ns, '\n'.join('import ' + i for i in use), '\n'.join('import ' + i for i in mods)); what = 'the start box %s inside the walls of version 4: %d boxes compiled before, %d new ones%s' % (ix, nold, n - nold, ', %d boxes of the strip round the triple curve' % k if k else '')
        return '%s\n\n%s\n/-! # %s (%s): %s -/\n\nnamespace %s\n\n%s%s\ntheorem g %s: %s %s := by\n%s\n  exact %s\n\nend %s\n\n#print axioms %s.g\n' % (imp, HD, full, BY, what, full, OP, 'open FMXG\n' if grids else '', hyp, st, bx(A0, h0), '\n'.join(tx), r, full, full)

    # -- the files over the whole tube
    def top(s):
        """name -> function that gives the text"""
        k = s.d['kind']; o = {'Dat': s.dat, 'Rv': s.rv, 'Rs': s.rs}; o.update({'P%d' % g: (lambda g=g: s.expr(g)) for g in range(11)})
        if k == 'whole': o.update({'Tr': s.tr, 'W': s.w, 'V4.S': s.strips})
        else: o.update({'V4.Wl' if k == 'moved' else 'Wl': s.wl, 'V4.Tr' if k == 'moved' else 'Tr': s.tr, 'V4.Ws': s.ws, 'V4.W': s.w, 'V4.S': s.strips})
        return o
    def dat(s):
        dg = lambda L: '[%s]' % ','.join('((%d,%d,%d),%d)' % (tuple(k) + (v,)) for k, v in L); pl = lambda L: '[%s]' % ',\n  '.join('(%s,%s)' % (dg(a), dg(b)) for a, b in L); d = s.d
        return 'import ZF9.TreeV4\n\n%s\n/-! # %s.Dat (%s): the 33 chart expressions and the free row of the tube `%s` as literal polynomials in the masses and the disc variable -/\n\nnamespace %s\n\nopen LBHK.AngT ZF9.Tree\n\n%s\ndef P : List (List (DL × DL)) := [%s]\n\ndef R : List (DL × DL) := %s\n\ndef D : Dat := ⟨P, [%s], R, %d⟩\n\nend %s\n' % (HD, s.ns, BY, s.q, s.ns, '\n'.join('def p%d : List (DL × DL) := %s\n' % (i, pl(L)) for i, L in enumerate(d['P'])), ','.join('p%d' % i for i in range(33)), pl(d['R']), ','.join(map(str, d['E'])), d['ER'], s.ns)
    def small(s, m, what, body, ax): return 'import %s.Dat\nimport %sF\n\n%s\n/-! # %s.%s (%s): %s -/\n\nnamespace %s\n\n%s\n%s\nend %s\n\n%s\n' % (s.ns, s.q, HD, s.ns, m, BY, what, s.ns, OPT, body, s.ns, '\n'.join('#print axioms %s.%s' % (s.ns, a) for a in ax))
    def crot(s): return '((%d),(%d),%d)' % tuple(s.d['crot'])
    def rv(s): return s.small('Rv', 'value of the free row on the centre curve', 'theorem hv : redVal %sF.T %s 24 D.R %d = true := by decide +kernel\n' % (s.q, s.crot(), s.d['E1']), ['hv'])
    def rs(s): dl = '[%s]' % ','.join(map(str, s.d['dl'])); return s.small('Rs', 'slopes of the free row in the nine unknowns over the box; sum of the errors', 'theorem hs : redSlp %sF.T K2 K2_lok %s 14 %s = true := by decide +kernel\n\ntheorem hE : totOK (%sF.T.N - 1) %d %s %sF.T.radN D.ER = true := by decide +kernel\n' % (s.q, s.crot(), dl, s.q, s.d['E1'], dl, s.q), ['hs', 'hE'])
    def expr(s, g): ks = range(3 * g, 3 * g + 3); return s.small('P%d' % g, 'chart expressions %d to %d over the whole tube' % (ks[0], ks[-1]), '\n'.join('theorem e%d : polyOne %sF.T 14 D.P D.E %d = true := by decide +kernel\n' % (i, s.q, i) for i in ks), ['e%d' % i for i in ks])
    def wl(s):
        W = s.d['walls']; moved = s.d['kind'] == 'moved'; v = s.ns + '.V4' * moved; H = s.H
        return 'import ZF9.WallV%d\nimport %s.Dat\n\n%s\n/-! # %s.Wl (%s): the walls of the tube%s: %s < t2 < %s, |t1| < %s -/\n\nnamespace %s\n\nopen ZF9.Tree\n\ndef wl : Wl := ⟨%d, %d, %d⟩\n%s\nend %s\n' % (2 if H else 1, s.ns, HD, v, BY, ', version 4' if moved else '', W[0] / F40, W[1] / F40, W[2] / F40, v, W[0], W[1], W[2], '\n/-- the box that is left out: the strips never come there -/\ndef hole : Bx := %s\n\n/-- the walls below the hole -/\ndef wS : Wl := ⟨%d, %d, %d⟩\n' % (bx(H['box'][::2], H['box'][1::2]), W[0], H['hi'], W[2]) if H else '', v)
    def tr(s):
        """the 64 start boxes joined"""
        d = s.d; k = d['kind']; moved = k == 'moved'; v = s.ns + '.V4' * moved; H = bool(s.H); st, nd = ('Good D', 'nd') if k == 'whole' else ('GoodH D wl hole', 'hd') if H else ('GoodW D wl', 'wd'); G = {}; im = []; use = set(); tx = []
        for b in ('%d%d%d' % (i, j, l) for i in range(4) for j in range(4) for l in range(4)):
            A, h = start(b); out = '(wout (B := %s) (by decide))' % bx(A, h)
            if s.inside(A, h): G[b] = '(hh (B := %s) (by decide))' % bx(A, h); continue
            if b in d['void']: G[b] = '(hw %s)' % out if H else out; continue
            m = '%s.%s%s' % (v, 'C' if moved else 'B', b); im.append(m); a = d['strip_boxes'].get(b, []); use |= set(a); t = '%s.g' % m; t = '(%s%s)' % (t, ''.join(' (good_mono FMXG.%s.b%d (by decide))' % (s.t, i) for i in a)) if a else t; G[b] = '(hw %s)' % t if H and not s.meets(A, h) else t
        def go(lo, n, A, h):
            if n == [1, 1, 1]: return G['%d%d%d' % tuple(lo)]
            ax = next(i for i in range(3) if n[i] > 1); L, R, g = cut(ax, A, h); n2 = list(n); n2[ax] //= 2; l2 = list(lo); l2[ax] += n2[ax]; a = go(lo, n2, L, g); c = go(l2, n2, R, g); tx.append('theorem r%d : %s %s := %s%d %s %s (by decide)' % (len(tx) + 1, st, bx(A, h), nd, ax, a, c)); return 'r%d' % len(tx)
        r = go([0] * 3, [4] * 3, [0] * 3, [F40] * 3); what = dict(whole='all masses of the tube from the 64 start boxes', walls='all masses of the tube inside the walls from its start boxes', moved='all masses of the tube inside the walls of version 4 from its start boxes')[k]
        return '%s\n\n%s\n/-! # %s.Tr (%s): %s%s -/\n\nnamespace %s\n\n%s%s\n%s\n\ntheorem g : %s root := %s\n\nend %s\n\n#print axioms %s.g\n' % ('\n'.join('import ' + i for i in ([] if k == 'whole' else [v + '.Wl']) + im + (['FMXG.%s.Join' % s.t] if use else [])), HD, v, BY, what, '; the strip round the triple curve = %d boxes' % len(use) if use else '', v, OP, 'open FMXG\n' if use else '', '\n'.join(tx), st, r, v, v)
    def masses(s):
        """the three mass polynomials (expressions 17, 18, 19) in the form that the wall theorem reads"""
        P = [s.d['P'][i] for i in (17, 18, 19)]; assert all(len(p) == 1 and not p[0][1] for p in P); a, b, c = ([(tuple(k), v) for k, v in p[0][0]] for p in P); d = dict(b); hi = [(k[0], v) for k, v in b[4:]]; mk = lambda e: [((0, 0, 0), d[0, 0, 0]), ((1, 0, 0), d[1, 0, 0]), ((0, 1, 0), e * d[0, 1, 0]), ((0, 0, 1), d[0, 0, 1])] + [((k, 0, 0), v) for k, v in hi]
        assert b == mk(1) and a == mk(-1) and [k for k, _ in c] == [(0, 0, 0), (1, 0, 0)]; return dict(c0=c[0][1], a0=c[1][1], c=d[0, 0, 0], a=d[1, 0, 0], g=d[0, 1, 0], w=d[0, 0, 1], hi=hi)
    def pieces(s, S, N, E, W, x0, x1):
        """the strip lo m1^p <= m2^a m3^b <= hi m1^p, m2 <= m3 <= (1 + d) m2, x0 <= m1 <= x1 lies inside the walls W: pieces in m1, found by halving"""
        _, _, p, a, b, lo, hi, d = S; n = a + b; C = Q(int((1 + d / 2) ** n / (1 + d) ** b * F40) + 2, F40); assert (1 + d / 2) ** n <= C * (1 + d) ** b; G = lambda z: sum(v * z ** k for k, v in N['hi']); Kc = sum(k * abs(v) for k, v in N['hi']); U = F40; o = []; st = [(x0, x1, 0)]
        def root(x, up):
            v = int(float(x) ** (1. / n) * F40) + (2 if up else -2)
            while (Q(v, F40) ** n < x) if up else (Q(v, F40) ** n > x): v += 1 if up else -1
            return Q(v, F40)
        while st:
            x, y, dep = st.pop(); up, dn = root(C * hi * y ** p, True), root(lo * x ** p, False); z = max(Q(-1), Q(int((U * x - N['c0'] - E) / N['a0'] * F40) - 2, F40)); z2 = min(Q(1), Q(int((U * y - N['c0'] + E) / N['a0'] * F40) + 2, F40)); f = N['c'] + G(z)
            if -1 <= z <= z2 <= 1 and (z == -1 or N['c0'] + N['a0'] * z + E <= U * x) and (z2 == 1 or U * y + E <= N['c0'] + N['a0'] * z2) and U * up - (f + N['a'] * z - Kc * (z2 - z)) + E < N['w'] * Q(W[1], U) and N['w'] * Q(W[0], U) < U * dn - (f + N['a'] * z2 + Kc * (z2 - z)) - E and U * (d * up / 2) + E < N['g'] * Q(W[2], U): o.append((x, y, up, dn, z, z2)); continue
            assert dep < 14, 'strip not inside the walls'; m = (x + y) / 2; st += [(m, y, dep + 1), (x, m, dep + 1)]
        return o, C
    def ws(s):
        d = s.d; N = s.masses(); E = Q(max(d['E'][17:20]), 1 << 24); E = Q(int(E * 1024) + 1, 1024); rq = lambda x: '(%d / %d)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d)' % x.numerator; W = d['walls']; H = s.H; v = s.ns + '.V4'; prop = []; S = [tuple(r[:5]) + tuple(map(Q, r[5:8])) for r in d['strips']]; X = [tuple(map(Q, r[8:10])) for r in d['strips']]
        ty = ['def N : TN := ⟨%d, %d, %d, %d, %d, %d, [%s]⟩\n' % (N['c0'], N['a0'], N['c'], N['a'], N['g'], N['w'], ', '.join('(%d, %d)' % e for e in N['hi']))]
        def piece(r, tag, x0, x1, w):
            L, C = s.pieces(r, N, E, [W[0], H['hi'], W[2]] if w == 'wS' else W, x0, x1); _, _, p, a, b, lo, hi, e = r; pp = 'StripQ %d %d %d %s %s %s %s %s ρ' % (p, a, b, rq(lo), rq(hi), rq(e), rq(x0), rq(x1))
            ty.append('def P%s : List P6 := [%s]\n\ntheorem ok%s : wallOK N %s %s %d %d %d %s %s %s %s %s %s P%s = true := by decide +kernel\n\ntheorem in%s : ∀ (ρ : Fin 3 → ℝ) (t : ℕ → ℝ) (ξ : ℂ), %s → (∀ i, |t i| ≤ 1) → MassT D ρ t ξ → InW %s t :=\n  strip_wall (N := N) (E := %s) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ok%s\n' % (tag, ',\n '.join('⟨⟨%s, %s, %s, %s⟩, %s, %s⟩' % tuple(map(rq, e_)) for e_ in L), tag, rq(E), w, p, a, b, rq(lo), rq(hi), rq(e), rq(x0), rq(x1), rq(C), tag, tag, pp, w, rq(E), tag)); return pp
        for r, (x0, x1) in zip(S, X):
            n = r[0]
            if not H: prop.append(piece(r, n, x0, x1, 'wl')); continue
            # the strip runs below the box that is left out up to m1 = xc, and beside it from there on
            xc = Q(H['xc']); z = Q(int((F40 * xc - N['c0'] - E) / N['a0'] * 4096) - 1, 4096); full = 'StripQ %d %d %d %s %s %s %s %s ρ' % (r[2:5] + tuple(map(rq, r[5:8] + (x0, x1)))); prop.append(full); concl = '∀ (ρ : Fin 3 → ℝ) (t : ℕ → ℝ) (ξ : ℂ), %s → (∀ i, |t i| ≤ 1) → MassT D ρ t ξ → InW wl t ∧ ¬ InB hole t' % full; assert (H['box'][0] + H['box'][1]) < F40 * z and N['c0'] + N['a0'] * z + E <= F40 * xc
            if x1 <= xc: piece(r, n + 'a', x0, x1, 'wS'); ty.append('theorem in%s : %s :=\n  fun ρ t ξ h ht hm => nohole_top (in%sa ρ t ξ h ht hm) (by decide)\n' % (n, concl, n)); continue
            piece(r, n + 'a', x0, xc, 'wS'); piece(r, n + 'b', xc, x1, 'wl')
            ty.append('theorem in%s : %s := by\n  intro ρ t ξ h ht hm\n  obtain ⟨k0, k1, k⟩ := h\n  rcases le_total (ρ 0) (((%s : ℚ)) : ℝ) with hx | hx\n  · exact nohole_top (in%sa ρ t ξ ⟨k0, hx, k⟩ ht hm) (by decide)\n  · exact nohole_t0 (z := %s) (in%sb ρ t ξ ⟨hx, k1, k⟩ ht hm) (t0_ge (N := N) (E := %s) rfl (by decide +kernel) (x := %s) (by decide +kernel) hx hm) (by decide +kernel)\n' % (n, concl, rq(xc), n, rq(z), n, rq(E), rq(xc)))
        ss = [r[0] for r in S]; el = lambda k: 'in%s ρ t ξ' % ss[k] if k == len(ss) - 1 else 'fun h => h.elim (in%s ρ t ξ) (%s)' % (ss[k], el(k + 1))
        return 'import ZF9.WallStripV1\nimport %s.Wl\n\n%s\n/-! # %s.Ws (%s): the strips %s of the region (both wall numbers wider by 3/1000 as in LBHCNT.F09.Wv4..) lie inside the walls of the tube -/\n\nnamespace %s\n\nopen ZF9.Tree LBHCNT.F09\n\n%s\n/-- the masses that are needed -/\ndef Wa (ρ : Fin 3 → ℝ) : Prop := %s\n\ntheorem hW : ∀ (ρ : Fin 3 → ℝ) (t : ℕ → ℝ) (ξ : ℂ), Wa ρ → (∀ i, |t i| ≤ 1) → MassT D ρ t ξ → InW wl t%s := %s\n\nend %s\n\n#print axioms %s.hW\n' % (v if d['kind'] == 'moved' else s.ns, HD, v, BY, ' '.join(ss), v, '\n'.join(ty), ' ∨ '.join('(%s)' % p for p in prop), ' ∧ ¬ InB hole t' if H else '', 'in%s' % ss[0] if len(ss) == 1 else 'fun ρ t ξ => %s' % el(0), v, v)
    def w(s):
        """the theorem of the tube"""
        d = s.d; k = d['kind']; whole = k == 'whole'; v = s.ns if whole else s.ns + '.V4'; q = s.q; H = bool(s.H); imp = ['%s.%s' % (s.ns, m) for m in ['Rv', 'Rs'] + ['P%d' % g for g in range(11)]] + ['%s.Tr' % (v if k == 'moved' else s.ns)] + ([] if whole else [v + '.Ws']) + [q + 'F', q + 'K']
        what = '**every zero of the three-zero tube `%s` is killed** (exact form `ZF9.MixZ.QZ` = `NKDSharp3.HMod.TH`), all masses of the tube' % q if whole else '**every zero of the three-zero tube `%s` over the strips of its region, walls version 4, is killed** (exact form `ZF9.MixZ.QZ` = `NKDSharp3.HMod.TH`)' % q
        return '%s\n\n%s\n/-! # %s.W (%s): %s -/\n\nnamespace %s\n\n%sopen NKTube NKTube.DC%s\n\ntheorem hQ : ProgOK (nzProg %sF.T.N %sF.T.J %sF.T.cl KBW) := %s.progOK_of_b _ (by decide +kernel)\n\n/-- **the kill of the %s** -/\ntheorem kill {M : Set (Fin 3 → ℝ)} (hpos : ∀ ρ ∈ M, 0 < ρ 0 ∧ 0 < ρ 1 ∧ 0 < ρ 2) : ∀ y ∈ LBHK.P23.tubeP %sF.T M, Z10 y.1 y.2 → %sZF9.MixZ.QZ y :=\n  %s %sF.tubeP rfl %s.hpcs (by decide +kernel) K2_lok rfl rfl %s 24 14 14 %d [%s] D (by decide +kernel) %s.prog_ok hv hs hE hQ (by decide +kernel) (fun i hi => by\n    interval_cases i\n    exacts [%s]) g%s hpos\n\nend %s\n\n#print axioms %s.kill\n' % (
            '\n'.join('import ' + i for i in imp), HD, v, BY, what, v, OPT, '' if whole else ' NKTube.DC10 GBC127A1.TP', q, q, q, q, 'whole tube' if whole else 'tube over the strips `Wa`', q, '' if whole else 'Wa y.1 → ', 'kill23' if whole else 'kill23H' if H else 'kill23W', q, q, s.crot(), d['E1'], ','.join(map(str, d['dl'])), q, ', '.join('e%d' % i for i in range(33)), '' if whole else ' hW', v, v)
    def strips(s):
        """the strip theorems (for any kill Q) with the kill of this tube put in"""
        d = s.d; whole = d['kind'] == 'whole'; F = s.q + 'F.T'; T = 'LBHK.P23.tubeP %s M' % F; th = []; U = [r[1] for r in d['strips']]; n = len(U); v = s.ns + '.V4'; t = s.t
        for j, u in enumerate(U):
            q = 'ZF9.MixZ.QZ' if whole else 'fun y => %s.Wa y.1 → ZF9.MixZ.QZ y' % v; wa = 'hM _ hy.1' if n == 1 or j == n - 1 else 'Or.inl (hM _ hy.1)'
            for _ in range(j if n > 1 else 0): wa = 'Or.inr (%s)' % wa
            th.append('''/-- **everything about the tube `F09%s` over a closed `M` in the strip `LBHCNT.F09.%s.M%s` (walls version 4, wider by 3/1000), with its kill** -/
theorem %s {M : Set (Fin 3 → ℝ)} (hc : IsClosed M) (hM : ∀ ρ ∈ M, LBHCNT.F09.%s.M%s ρ) :
    LBHK.P23.MassP %s M ∧ TubeFacts (%s) M ∧ (∀ ρ, {u | Z10 ρ u ∧ (ρ, u) ∈ %s}.ncard ≤ 3) ∧
      (∀ y ∈ %s, Z10 y.1 y.2 → ZF9.MixZ.QZ y) ∧ ∀ ρ ∈ M, ∃ R : ℝ, ∀ᶠ ρ' in 𝓝 ρ, ∀ u, Z10 ρ' u → (ρ', u) ∈ %s → ‖u‖ ≤ R := by
  obtain ⟨a, b, c, d, e⟩ := LBHCNT.F09.%s.%s (Q := %s) (fun _ h => %s.kill h) hc hM
  %s
''' % (t, u, t, u, u, t, F, T, T, T, T, u, t, q, s.ns if whole else v, 'exact ⟨a, b, c, d, e⟩' if whole else 'exact ⟨a, b, c, fun y hy hz => d y hy hz (%s), e⟩' % wa))
        return '''import %s.W
%s

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # %s.S (%s): the strips of the region, walls version 4, over the tube `%s` with the kill of every zero (exact form `ZF9.MixZ.QZ` = `NKDSharp3.HMod.TH`); strip theorems for any kill Q -/

namespace %s.S

open Filter Topology NKTube.DC10 GBC127A1.TP LBHCNT.F09

%s
end %s.S

%s
''' % (s.ns if whole else v, '\n'.join('import LBHCNT.F09.' + u for u in U), v, BY, s.q, v, '\n'.join(th), v, '\n'.join('#print axioms %s.S.%s' % (v, u) for u in U))

    def write(s, out, m, t):
        p = '%s/%s.lean' % (out, ('%s.%s' % (s.ns, m)).replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w', encoding='utf-8') as f: f.write(t)

def job(a):
    """one start box, or the files over the whole tube; want = None: all of them"""
    data, out, name, b, want = a; T = Tube(data, name); n = 0
    if b is None:
        for m, f in T.top().items():
            if want is None or m in want: T.write(out, m, f()); n += 1
        return n
    files, join = T.load(b)
    for m, f in files.items():
        if want is None or m in want: T.write(out, m, T.leaf_file(m, f)); n += 1
    if join and (want is None or join[0] in want): T.write(out, join[0], T.join_file(join[0], join[1], files)); n += 1
    return n

def main(a):
    data, out, a, n = a[0], a[1], a[2:], 1
    if a[0] == '-j': n = int(a[1]); a = a[2:]
    names = [l.strip() for x in a for l in (open(x[1:], encoding='utf-8') if x[0] == '@' else [x]) if l.strip()]; J = {}; asked = 0
    for x in names:
        p = x[4:].split('.', 1) if x.startswith('ZF9.') else x.split('.', 1); t = p[0]
        if len(p) == 1: J.update({(t, b): None for b in [None] + Tube(data, t).starts()}); continue
        b = re.search(r'[BC](\d\d\d)(_\d+)?$', p[1]); k = (t, b.group(1) if b else None); asked += 1
        if J.setdefault(k, set()) is not None: J[k].add(p[1])
    jobs = [(data, out, t, b, w) for (t, b), w in sorted(J.items(), key=lambda x: (x[0][0], x[0][1] or ''))]
    if n > 1:
        with multiprocessing.Pool(n) as p: k = sum(p.imap_unordered(job, jobs, 1))
    else: k = sum(map(job, jobs))
    print('files written: %d' % k)
    if asked and len(names) == asked and k != asked: sys.exit('asked for %d files, %d are known' % (asked, k))

if __name__ == '__main__': sys.setrecursionlimit(100000); main(sys.argv[1:])
