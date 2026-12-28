"""The long numbers of the files of one tube.

A tube is a polynomial map: ten unknowns as polynomials in three mass parameters and one inner variable.  Its main file holds
the coefficients packed into long integers (`parSt`, `lamSt`, `cenSt`, `ySt`).  Three other files hold what Lean's row program
gives for these numbers, written out: `Fl` (the nine kept equations along the tube), `Gl` (the left-out equation on the edge)
and `Yl` (the approximate inverse).  `packed_lists` writes the first four from saved coefficients, `values` computes the three
others: only whole numbers, op for op what the Lean definitions compute, the same digits on every machine.

The inner arithmetic stands twice: here in plain Python (some 30 seconds a tube) and in taylor.c (one to three seconds a tube).
taylor.c is compiled when it is first needed and used only when it gives the numbers of the Python on a test product; without a
C compiler the Python does all the work.  Both give the same numbers."""
import ctypes, os, re, subprocess, sys

if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
WD = 96                                   # width of a packed coefficient
LIM = 1 << 118


# ---- monomials (e0, e1, e2) of degree at most D by rising degree, their number ----
_mono = {}


def monos(D):
    if D not in _mono: _mono[D] = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
    return _mono[D]


def nmon(D): return (D + 1) * (D + 2) * (D + 3) // 6


# ---- packed integers: field f of width 96 = 2 |v| + (v < 0) ----
def fields(c):
    m = (1 << WD) - 1; o = []
    while c: f = c & m; c >>= WD; o.append(-(f >> 1) if f & 1 else f >> 1)
    return o


def packed(v): return int.from_bytes(b''.join(((-x << 1) | 1 if x < 0 else x << 1).to_bytes(WD // 8, 'little') for x in v), 'little')


# ---- saved coefficients: for every packed integer its number of fields, for every field its number of bits plus 128, then all bits behind one another
#      (the sign, then the number without its first digit 1), behind `skip` empty bits ----
def save(lists, skip=0):
    n = len(lists); size = bytearray(); word = []; acc = 0; have = skip
    for l in lists:
        for v in l:
            a = -v if v < 0 else v; b = a.bit_length(); size.append(b + 128)
            if b: acc |= ((((a ^ (1 << (b - 1))) << 1) | (v < 0)) << have); have += b
            if have >= 4096: w = have // 8; word.append((acc & ((1 << (8 * w)) - 1)).to_bytes(w, 'little')); acc >>= 8 * w; have -= 8 * w
    word.append(acc.to_bytes((have + 7) // 8, 'little')); head = b''.join(len(l).to_bytes(2, 'little') for l in lists)
    return n.to_bytes(4, 'little') + len(size).to_bytes(4, 'little') + head + bytes(size) + b''.join(word)


def load(b, skip=0):
    n = int.from_bytes(b[:4], 'little'); m = int.from_bytes(b[4:8], 'little'); p = 8 + 2 * n; le = [int.from_bytes(b[8 + 2 * i:10 + 2 * i], 'little') for i in range(n)]
    size = b[p:p + m]; d = b[p + m:]; o = []; at = skip; k = 0
    for l in le:
        q = []
        for s in size[k:k + l]:
            s -= 128
            if s: w = int.from_bytes(d[at >> 3:(at + s + 7) >> 3], 'little') >> (at & 7); at += s; a = ((w & ((1 << s) - 1)) >> 1) | (1 << (s - 1)); q.append(-a if w & 1 else a)
            else: q.append(0)
        o.append(q); k += l
    return o


# ---- the four lists of the main file ----
def pairs(st): return '[' + ', '.join('(%d, %d)' % (packed(a), packed(b)) for a, b in st) + ']'


def shape(text):
    """the lists of a main file as nested lists of pairs of coefficient lists"""
    pr = lambda t: [(fields(int(a)), fields(int(b))) for a, b in re.findall(r'\((\d+), (\d+)\)', t)]; d = {}
    for n in ('parSt', 'lamSt', 'cenSt'):
        t = re.search(r'noncomputable def %s : List \(List \(ℕ × ℕ\)\) := \[(.*?)\]\n\n' % n, text, re.S).group(1); d[n] = [pr(x) for x in t.split(',\n  ')]
    t = re.search(r'noncomputable def ySt : List \(List \(List \(ℕ × ℕ\)\)\) := \[(.*?)\]\n\n', text, re.S).group(1); d['ySt'] = [[pr(e) for e in re.findall(r'\[([^\[\]]*)\]', r[1:-1])] for r in t.split(',\n  ')]
    return d


def packed_lists(d):
    o = {n: '[' + ',\n  '.join(pairs(st) for st in d[n]) + ']' for n in ('parSt', 'lamSt', 'cenSt')}
    o['ySt'] = '[' + ',\n  '.join('[' + ', '.join(pairs(e) for e in row) + ']' for row in d['ySt']) + ']'; return o


def flat(d):
    """one list of coefficient lists, and the lengths that give the nesting back"""
    L = []; S = []
    for n in ('parSt', 'lamSt', 'cenSt'): S.append([len(st) for st in d[n]]); L += [x for st in d[n] for p in st for x in p]
    S.append([[len(e) for e in row] for row in d['ySt']]); return L + [x for row in d['ySt'] for e in row for p in e for x in p], S


def nested(L, S):
    i = iter(L); take = lambda k: [(next(i), next(i)) for _ in range(k)]
    return {'parSt': [take(k) for k in S[0]], 'lamSt': [take(k) for k in S[1]], 'cenSt': [take(k) for k in S[2]], 'ySt': [[take(k) for k in r] for r in S[3]]}


# ---- inner values: (coefficients of the real part, of the imaginary part, error re, error im, bound re, bound im) ----
class Range(Exception): pass


class Plain:
    """the inner arithmetic in plain Python"""
    def __init__(s, D):
        s.D = D; s.n = nmon(D); ms = monos(D); at = {t: i for i, t in enumerate(ms)}; s.cnt = [nmon(d) for d in range(D + 1)]; s.deg = [sum(t) for t in ms]
        s.ix = [[at[tuple(x + y for x, y in zip(a, b))] for b in ms[:nmon(D - sum(a))]] for a in ms]

    def make(s, re_, im, er=0, ei=0, br=None, bi=None):
        g = lambda d: [d.get(i, 0) for i in range(s.n)]
        return g(re_), g(im), er, ei, sum(map(abs, re_.values())) if br is None else br, sum(map(abs, im.values())) if bi is None else bi

    def chk(s, z):
        if max(z[2:]) >= LIM: raise Range
        return z

    def norms(s, c):
        q = []; a = 0
        for b in s.cnt: q.append(sum(map(abs, c[a:b]))); a = b
        return q

    def add(s, a, b): return s.chk(([x + y for x, y in zip(a[0], b[0])], [x + y for x, y in zip(a[1], b[1])], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5]))
    def neg(s, a): return ([-x for x in a[0]], [-x for x in a[1]]) + tuple(a[2:])

    def pmul(s, x, y):
        r = [0] * s.n
        for a, ix in zip(x, s.ix):
            if a:
                for k, b in zip(ix, y): r[k] += a * b
        return [v >> 64 for v in r]

    def mul(s, x, y):
        a, b, ae, be, abd, bbd = x; c, d, ce, de, cbd, dbd = y; ga, gb, gc, gd = (s.norms(v) for v in (a, b, c, d)); na, nb, nc, nd = map(sum, (ga, gb, gc, gd)); D = s.D
        if max(na + ae + nb + be, nc + ce + nd + de) >= LIM or (abd + bbd) * (cbd + dbd) >> 182: raise Range
        P1 = s.pmul([p + q for p, q in zip(a, b)], c); P2 = s.pmul(b, [p + q for p, q in zip(c, d)]); P3 = s.pmul(a, [q - p for p, q in zip(c, d)]); re_ = [p - q for p, q in zip(P1, P2)]; im = [p + q for p, q in zip(P1, P3)]
        tail = lambda g: [sum(g[e:]) for e in range(D + 1)]; tc, td = tail(gc), tail(gd); hi = lambda g, t: sum(g[i + 1] * t[D - i] for i in range(D)); up = lambda v: (v + (1 << 64) - 1) >> 64
        er = up(na * ce + nc * ae + nb * de + nd * be + ae * ce + be * de + hi(ga, tc) + hi(gb, td)) + 2 * s.n; ei = up(na * de + nd * ae + nb * ce + nc * be + ae * de + be * ce + hi(ga, td) + hi(gb, tc)) + 2 * s.n
        return s.chk((re_, im, er, ei, sum(map(abs, re_)), sum(map(abs, im))))

    def kmul(s, a, kr, ki):
        r, i = abs(kr), abs(ki)
        return s.chk(([x * kr - y * ki for x, y in zip(a[0], a[1])], [y * kr + x * ki for x, y in zip(a[0], a[1])], a[2] * r + a[3] * i, a[3] * r + a[2] * i, a[4] * r + a[5] * i, a[5] * r + a[4] * i))

    def mag(s, a): return sum(map(abs, a[0])) + sum(map(abs, a[1])) + a[2] + a[3]
    def parts(s, a): return a


class Fast:
    """the same through taylor.c"""
    def __init__(s, D, lib): s.D = D; s.n = nmon(D); s.l = lib; s.b = 32 * s.n + 64

    def make(s, re_, im, er=0, ei=0, br=None, bi=None):
        b = bytearray(s.b); br = sum(map(abs, re_.values())) if br is None else br; bi = sum(map(abs, im.values())) if bi is None else bi
        for p, d in ((0, re_), (1, im)):
            for i, v in d.items():
                if abs(v) >> 117: raise Range
                b[16 * (p * s.n + i):16 * (p * s.n + i) + 16] = v.to_bytes(16, 'little', signed=True)
        for j, v in enumerate((er, ei, br, bi)):
            if v >> 118: raise Range
            b[32 * s.n + 16 * j:32 * s.n + 16 * j + 16] = v.to_bytes(16, 'little')
        return ctypes.create_string_buffer(bytes(b), s.b)

    def go(s, f, *a):
        o = ctypes.create_string_buffer(s.b)
        if f(s.D, *a[:a.index(None)], o, *a[a.index(None) + 1:]): raise Range
        return o

    def add(s, a, b): return s.go(s.l.el_add, a, b, None, 1)
    def neg(s, a): return s.go(s.l.el_neg, a, None)
    def mul(s, a, b): return s.go(s.l.el_mul, a, b, None)
    def kmul(s, a, kr, ki): return s.go(s.l.el_kmul, a, ctypes.c_int64(kr), ctypes.c_int64(ki), None)
    def mag(s, a): o = ctypes.create_string_buffer(48); s.l.el_mag(s.D, a, o); return int.from_bytes(o.raw[32:], 'little')

    def parts(s, a):
        r = a.raw; g = lambda i, sg: int.from_bytes(r[16 * i:16 * i + 16], 'little', signed=sg); n = s.n
        return [g(i, True) for i in range(n)], [g(n + i, True) for i in range(n)], g(2 * n, False), g(2 * n + 1, False), g(2 * n + 2, False), g(2 * n + 3, False)


_lib = {}


def library(place):
    """taylor.c compiled into the folder `place` (or the file named in TAYLOR_LIB); None when there is no compiler"""
    if place not in _lib:
        f = os.environ.get('TAYLOR_LIB') or os.path.join(place, 'taylor.so')
        if not os.path.exists(f):
            os.makedirs(place, exist_ok=True); t = f + '.%d' % os.getpid()
            for cc in (os.environ.get('CC'), 'cc', 'gcc', 'clang'):
                try:
                    if cc and subprocess.run([cc, '-O2', '-shared', '-fPIC', '-o', t, os.path.join(HERE, 'taylor.c')], stderr=subprocess.DEVNULL).returncode == 0: os.replace(t, f); break
                except OSError: pass
        try: l = ctypes.CDLL(f) if os.path.exists(f) else None
        except OSError: l = None
        _lib[place] = l if l is not None and same(l) else None
    return _lib[place]


def same(l):
    """does the compiled library give the numbers of the plain Python for a product and a sum?"""
    P, F = Plain(6), Fast(6, l); r = 1; q = []
    for _ in range(4):
        d = {}
        for i in range(P.n): r = (r * 6364136223846793005 + 1442695040888963407) % 2 ** 64; d[i] = (r - 2 ** 63) << 20 >> (i // 4)
        q.append(d)
    a, b, c, d = P.make(*q[:2], 5, 7), P.make(*q[2:], 3, 1), F.make(*q[:2], 5, 7), F.make(*q[2:], 3, 1); one = lambda I, x, y: I.parts(I.add(I.kmul(I.mul(x, y), 3, -2), I.neg(x)))
    return tuple(map(tuple, one(P, a, b)[:2])) + tuple(one(P, a, b)[2:]) == tuple(map(tuple, one(F, c, d)[:2])) + tuple(one(F, c, d)[2:])


# ---- outer values: (list of inner values = coefficients in the inner variable, outer error) ----
class Outer:
    def __init__(s, I, DX): s.I = I; s.DX = DX
    def size(s, X): return sum(s.I.mag(c) for c in X[0])
    def zip(s, f, x, y): n = min(len(x), len(y)); return [f(a, b) for a, b in zip(x, y)] + list(x[n:]) + list(y[n:])
    def add(s, a, b): return s.zip(s.I.add, a[0], b[0]), a[1] + b[1]
    def neg(s, a): return [s.I.neg(c) for c in a[0]], a[1]
    def sub(s, a, b): return s.add(a, s.neg(b))
    def cst(s, kr, ki): return [s.I.make({0: kr << 64}, {0: ki << 64})], 0

    def cstD(s, kr, ki, e):
        if e > 64: return [s.I.make({0: (kr << 64) >> e}, {0: (ki << 64) >> e}, 1, 1)], 0
        return [s.I.make({0: kr << (64 - e)}, {0: ki << (64 - e)})], 0

    def mul(s, a, b):
        I = s.I; A, B = a[0], b[0]; DX = s.DX; ma = [I.mag(c) for c in A]; mb = [I.mag(c) for c in B]; sa, sb = sum(ma), sum(mb); cs = []
        for m in range(min(len(A) + len(B) - 1, DX + 1) if A and B else 0):
            acc = None
            for j in range(max(0, m - len(B) + 1), min(m, len(A) - 1) + 1): p = I.mul(A[j], B[m - j]); acc = p if acc is None else I.add(acc, p)
            cs.append(acc)
        drop = sum(x * y for j, x in enumerate(ma) for k, y in enumerate(mb) if j + k > DX)
        return cs, (a[1] * sb + b[1] * sa + a[1] * b[1] + drop + (1 << 64) - 1) >> 64

    def kmul(s, a, kr, ki): return [s.I.kmul(c, kr, ki) for c in a[0]], a[1] * (abs(kr) + abs(ki))


# ---- the row program of the kit for a chart: registers and lines as in the Lean definition `buildProg` ----
def row_program(N, J, rstar, cl, body, outB, crot):
    LV, KP, Z, XJ, BB = 3 * N + 1, 2 * N + 2, 4 * N, 4 * N + 3 * (N - 1) + 1, 4 * N + 3 * (N - 1) + 2
    keep = lambda m: m if m < rstar else m + 1
    xreg = lambda j: XJ if j == J else LV + (j if j < J else j - 1)
    inp = lambda a: xreg(a) if a < N else a - N
    rm = lambda r: inp(r) if r < N + 3 else BB + (r - (N + 3))
    row = lambda i: rm(outB[i] if i < len(outB) else 0)
    def move(t):
        if t[0] in ('var', 'cst', 'cstD'): return t
        if t[0] in ('add', 'sub', 'mul'): return (t[0], rm(t[1]), rm(t[2]))
        return (t[0], rm(t[1])) + tuple(t[2:])
    T0 = BB + len(body); P = [('var', i) for i in range(LV)] + [('add', 3 + (l if l < J else l + 1), KP + l) for l in range(N - 1)] + [('cst', 0, 0)]
    for l in range(N - 1):
        c = cl[l] if l < len(cl) else (0, 0, 0); P += [('cstD',) + tuple(c), ('mul', Z + 1 + 3 * l, KP + l), ('add', Z + 3 * l, Z + 2 + 3 * l)]
    P += [('sub', 3 + J, Z + 3 * (N - 1))] + [move(t) for t in body]
    for k in range(N - 1): P += [('mul', N + 3 + k, row(keep(k))), ('sub', row(rstar) if k == 0 else T0 + 2 * k - 1, T0 + 2 * k)]
    P += [('cstD',) + tuple(crot), ('mul', T0 + 2 * (N - 1), T0 + 2 * (N - 1) - 1)]
    return P, [row(keep(m)) for m in range(N - 1)], T0 + 2 * (N - 1) + 1


def run(O, env, prog, out):
    R = []; get = lambda i: R[i] if i < len(R) else ([], 0)
    for t in prog:
        k = t[0]
        if k == 'var': v = env[t[1]] if t[1] < len(env) else ([], 0)
        elif k == 'cst': v = O.cst(t[1], t[2])
        elif k == 'cstD': v = O.cstD(t[1], t[2], t[3])
        elif k == 'add': v = O.add(get(t[1]), get(t[2]))
        elif k == 'sub': v = O.sub(get(t[1]), get(t[2]))
        elif k == 'mul': v = O.mul(get(t[1]), get(t[2]))
        elif k == 'neg': v = O.neg(get(t[1]))
        elif k == 'kmul': v = O.kmul(get(t[1]), t[2], t[3])
        elif k == 'pow':
            A = v = get(t[1])
            for _ in range(max(t[2] - 2, 0)): v = O.mul(v, A)
            v = O.mul(v, A)
        else: raise ValueError(t)
        R.append(v)
    return [get(i) for i in out]


# ---- how a value is written ----
PLACE = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}


def hexa(v): return ('0x%x' % v if v > 99 else str(v)) if v >= 0 else '(-%s)' % ('0x%x' % -v if v < -99 else str(-v))


def written(I, X):
    w2, w3 = PLACE[I.D]; at = [192 * (t[0] + w2 * t[1] + w3 * t[2]) for t in monos(I.D)]; o = []
    for c in X[0]:
        re_, im, er, ei, br, bi = I.parts(c)
        o.append('(⟨%s, %s, %s⟩, ⟨%s, %s, %s⟩)' % (hexa(sum(v << a for v, a in zip(re_, at) if v)), hexa(er), hexa(br), hexa(sum(v << a for v, a in zip(im, at) if v)), hexa(ei), hexa(bi)))
    return '⟨[' + ', '.join(o) + '], %s⟩' % hexa(X[1])


class Values:
    """Fl, Gl, Yl of one tube.  d = its lists (see `shape`), LR = degree of the inner polynomials, pcs = the three masses, the others as in the main file and the chart file"""
    def __init__(s, d, LR, pcs, J, rstar, cl, crot, radN, body, outB, lib):
        s.I = Fast(LR, lib) if lib is not None else Plain(LR); at = {t: i for i, t in enumerate(monos(LR))}; N = len(outB); nu = N - 1
        def data(st, D):
            ix = [at[t] for t in monos(D)]; f = lambda l: {ix[i]: v for i, v in enumerate(l) if v}; return [s.I.make(f(a), f(b)) for a, b in st], 0
        def mass(cs):
            q = {}
            for t, c in cs: q[at[tuple(t)]] = q.get(at[tuple(t)], 0) + c
            return [s.I.make(q, {}, br=sum(abs(c) for _, c in cs))], 0
        s.par = [mass(cs) for cs in pcs] + [data(st, 6) for st in d['parSt']] + [data(st, 1) for st in d['lamSt']]; s.cen = [data(st, 6) for st in d['cenSt']]; s.y = d['ySt']; s.data = data
        s.prog, s.out, s.edge = row_program(N, J, rstar, cl, body, outB, crot); s.wide = [(c[0], c[1] + radN[l] + radN[nu + l]) for l, c in enumerate(s.cen)]

    def Fl(s, DX): return '[' + ',\n  '.join(written(s.I, z) for z in run(Outer(s.I, DX), s.par + s.cen, s.prog, s.out)) + ']'
    def Gl(s, DX): return written(s.I, run(Outer(s.I, DX), s.par + s.wide, s.prog, [s.edge])[0])
    def Yl(s): return '[' + ',\n  '.join('[' + ', '.join(written(s.I, s.data(e, 1)) for e in r) + ']' for r in s.y) + ']'


# ---- read back out of the two texts of a tube ----
def ints(t): return [int(x) for x in re.findall(r'-?\d+', t)]
def facts(main, chart):
    """what the long lists need of the main file and the chart file of a tube: LR, pcs, J, rstar, cl, crot, radN, body, outB"""
    g = lambda n, t: re.search(r'def %s : .*? := (.*?)\n\n' % n, t, re.S).group(1); three = lambda s: [tuple(v[i:i + 3]) for v in [ints(s)] for i in range(0, len(v), 3)]
    pcs = [[((a, b, c), v) for a, b, c, v in (ints(x) for x in re.findall(r'\(\(\d+, \d+, \d+\), \(-?\d+\)\)', p))] for p in g('pcs', main).split(',\n  ')]
    body = [(m[0],) + tuple(ints(m[1])) for m in re.findall(r'\.(\w+)((?: \(?-?\d+\)?)*)', g('body', chart))]
    return dict(LR=int(re.search(r'def envR : List \(XG CT\) := genvR2 K(\d+)', main).group(1)), pcs=pcs, J=int(g('J', main)), rstar=int(g('rstar', main)), cl=three(g('cl', main)), crot=tuple(ints(g('crot', main))), radN=ints(g('radN', main)), body=body, outB=ints(g('outB', chart)))
