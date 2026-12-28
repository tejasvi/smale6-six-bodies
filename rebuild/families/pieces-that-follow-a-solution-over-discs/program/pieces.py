"""pieces.py: one piece of the solution set of six equations: a disc in one parameter t and an interval in the other one s, with six polynomials that follow the solution (whole numbers at 2^-60), 36 polynomials for an approximate inverse of the matrix of
derivatives, radii and exact bounds, all packed into one whole number. Given are the box, the degrees, a rough start for the solution over the centre and, for the last digits of this centre, how far the first computation was away from the solution, in units of the last place.
1. centre: Newton's method, then one step in whole numbers with 220 binary places, then the stored units.   2. discs.c: the solution in 256 points around the box and a Fourier transform.   3. bounds.c: exact bounds.   4. radii: exact."""
import ctypes, json, math, os, re, subprocess
SC = 1 << 60; HERE = os.path.dirname(os.path.abspath(__file__)); LIB = None; D = ctypes.c_double; Q = ctypes.c_int64; SH = 220
ROWS = json.load(open(os.path.join(HERE, '..', 'data', 'equations.json'))); TAB = {}


def fast():
    """a processor with fused steps; without them the C library's fma gives the same digits, only slower"""
    try: f = set(re.findall(r'\w+', open('/proc/cpuinfo').read())); return os.uname().machine == 'x86_64' and {'fma', 'avx2'} <= f
    except OSError: return False


def library(out):
    global LIB
    if LIB is None:
        so = os.path.join(os.environ.get('PIECE_LIB') or out, 'pieces.so')
        if not os.path.exists(so):
            os.makedirs(os.path.dirname(so), exist_ok=True); t = so + '.%d' % os.getpid()
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-w', '-ffp-contract=off', '-shared', '-fPIC', '-o', t] + (['-march=x86-64-v3'] if fast() else []) + [HERE + '/discs.c', HERE + '/bounds.c', '-lm'], check=True); os.replace(t, so)
        LIB = ctypes.CDLL(so); LIB.modulus.restype = D
    return LIB


def tables(ch):
    if ch not in TAB:
        r = ROWS[ch]; n = [len(q) for q in r]; k = sum(n); ex = [e for q in r for m, c in q for e in m]; co = [c for q in r for m, c in q]; top = [max(m[i] for q in r for m, c in q) for i in range(8)]
        TAB[ch] = ((ctypes.c_int * 6)(*n), (ctypes.c_int * (8 * k))(*ex), (D * k)(*co), (ctypes.c_int * k)(*co), top, (ctypes.c_int * 8)(*top))
    return TAB[ch]


# ---- the packed form: every whole number as 7 bits for its length and then its digits, sign in the lowest one
def pack(v):
    b = []
    for x in v: z = 2 * x if x >= 0 else -2 * x - 1; l = z.bit_length(); b.append((z << 7 | l, l + 7))
    while len(b) > 1: b = [(b[i][0] | b[i + 1][0] << b[i][1], b[i][1] + b[i + 1][1]) if i + 1 < len(b) else b[i] for i in range(0, len(b), 2)]
    return b[0][0]


def unpack(n):
    """the list of whole numbers (all of it at once, by its binary digits)"""
    s = bin(n)[2:][::-1]; p = 0; o = []; L = len(s); s += '0' * 256
    while p < L: l = int(s[p:p + 7][::-1], 2); z = int(s[p + 7:p + 7 + l][::-1], 2) if l else 0; o.append(z >> 1 if z % 2 == 0 else -(z >> 1) - 1); p += 7 + l
    return o


def exact(ch, u, s, t):
    """the solution near u, rounded: one step of Newton's method in whole numbers (u: 12 real numbers, already right to about 15 digits)"""
    x = [(w(u[2 * i]), w(u[2 * i + 1])) for i in range(6)] + [(w(s), 0), (w(t[0]), w(t[1]))]; n, ex, co, ci, top, _ = tables(ch); P = []
    for (a, b), m in zip(x, top):
        p = [(1 << SH, 0)]
        for _ in range(m): c, d = p[-1]; p.append(((a * c - b * d) >> SH, (a * d + b * c) >> SH))
        P.append(p)
    F = []
    for q in ROWS[ch]:
        fr = fi = 0
        for m, c in q:
            a, b = 1 << SH, 0
            for i, e in enumerate(m):
                if e: g, h = P[i][e]; a, b = (a * g - b * h) >> SH, (a * h + b * g) >> SH
            fr += c * a; fi += c * b
        F.append((fr, fi))
    v = (D * 12)(*u); I = (D * 72)()
    if not LIB.solve(n, ex, co, v, (D * 2)(s, 0.), (D * 2)(*t), I, 1): raise RuntimeError('no solution near the start')
    o = []
    for i in range(6):
        a = b = 0
        for j in range(6): g, h = w(I[2 * (6 * i + j)]), w(I[2 * (6 * i + j) + 1]); a += g * F[j][0] - h * F[j][1] >> SH; b += g * F[j][1] + h * F[j][0] >> SH
        o += [(x[i][0] - a) / (1 << SH), (x[i][1] - b) / (1 << SH)]
    return o


def w(v): a, b = float(v).as_integer_ratio(); return (a << SH) // b
def near(ch, start, s, t):
    n, ex, co, *_ = tables(ch); u = (D * 12)(*start); I = (D * 72)()
    if not LIB.solve(n, ex, co, u, (D * 2)(s, 0.), (D * 2)(*t), I, 1): raise RuntimeError('no solution near the start')
    return list(u)


def centre(ch, start, s, t, units):
    r = exact(ch, near(ch, start, s, t), s, t); return [float.fromhex(k) if isinstance(k, str) else v + k * math.ulp(v) for v, k in zip(r, units)]


def two(v): v &= (1 << 128) - 1; a, b = v & ((1 << 64) - 1), v >> 64; return a - (1 << 64) if a >> 63 else a, b - (1 << 64) if b >> 63 else b
def wide(V): return (Q * (2 * len(V)))(*[x for v in V for x in two(v)])
def back(A): return [(A[i] & ((1 << 64) - 1)) | ((A[i + 1] & ((1 << 64) - 1)) << 64) for i in range(0, len(A), 2)]


def numbers(ch, box, deg, yc, floor, sky, s0, hs):
    """box: s0, hs, t0 (2), rt at 2^-60 (s0 and hs once more as real numbers, they may be no whole numbers at 2^-60); the six polynomials, the 36 of the inverse (each as a list by rows) and the six scales"""
    nc, np, nv, nj = deg; a, b, rt = [v / SC for v in box[2:]]; n, ex, co, ci, top, ct = tables(ch); K = [max(LIB.modulus(D(yc[2 * i]), D(yc[2 * i + 1])), floor) for i in range(6)]; Y, J = (D * (12 * (nc + 1) ** 2))(), (D * (72 * (np + 1) ** 2))()
    if LIB.coefficients(n, ex, co, (D * 12)(*yc), D(s0), D(hs), (D * 2)(a, b), D(rt), nc, np, (D * 6)(*K), Y, J, sky): raise RuntimeError('no solution in a point around the box')
    g = lambda A, o, m: [int(A[o + 2 * (i * (m + 1) + k) + c]) for i in range(m + 1) for k in range(m + 1 - i) for c in (0, 1)]
    return [g(Y, 2 * i * (nc + 1) ** 2, nc) for i in range(6)], [g(J, 2 * i * (np + 1) ** 2, np) for i in range(36)], [max(1, int(round(k * SC))) for k in K]


def radii(ch, box, C, Y, K, Fb, Bb, r):
    """r = (numerator, exponent), r = numerator / 2^exponent. The two last numbers of a piece: q = largest sum of a row (a contraction factor) at 2^-20 and the radius rs of the inclusion at 2^-64, both rounded up. Everything as whole numbers over a common denominator"""
    rn, re_ = r; maj = lambda p: sum(map(abs, p)); a = [maj(p) for p in C] + [abs(box[0]) + abs(box[1]), abs(box[2]) + abs(box[3]) + abs(box[4])]; U = 70 << re_          # everything in units of 1 / (U 2^60)
    A = [v * U for v in a]; B = [v * U + (99 * K[i] * rn if i < 6 else 0) for i, v in enumerate(a)]; one = U << 60; pw = lambda X, m: [X ** e for e in range(m + 1)]; top = tables(ch)[4]; PA, PB = [pw(x, m) for x, m in zip(A, top)], [pw(x, m) for x, m in zip(B, top)]; G = max(sum(m) for q in ROWS[ch] for m, c in q); on = [one ** e for e in range(G + 1)]; Dm = []
    for l, q in enumerate(ROWS[ch]):
        for j in range(6):
            s = 0
            for m, c in q:
                if m[j]:
                    g = h = 1; d = 0
                    for i, e in enumerate(m):
                        e -= i == j
                        if e: g *= PB[i][e]; h *= PA[i][e]; d += e
                    s += abs(c * m[j]) * (g - h) * on[G - d]
            Dm.append(s)
    yb = [maj(p) for p in Y]; den = on[G] << 120; q_, need = [], []                      # entry (i, j) = Bb / 2^60 + sum_l yb[i][l] D[l][j] K[j] / (2^120 one^G)
    for i in range(6): t = sum((Bb[6 * i + j] << 60) * on[G] + sum(yb[6 * i + l] * Dm[6 * l + j] for l in range(6)) * K[j] for j in range(6)); q_.append(2 * t); need.append((sum(yb[6 * i + l] * Fb[l] for l in range(6)) * on[G], den - 2 * t))        # E / (1 - q), E = sum / 2^120
    q = -((-max(q_) << 20) // den); rs = max(-(-(x * 11 << 64) // (10 * y)) for x, y in need); return q, rs


def low(a, e):
    """a / 2^e in lowest terms"""
    if a == 0: return 0, 1
    k = min(e, (a & -a).bit_length() - 1); return a >> k, 1 << (e - k)


def piece(ch, box, deg, yc, floor, sky, r, s0, hs):
    """the packed whole number, and what a view of the piece shows: the six polynomials, the scales, r and rs in lowest terms"""
    n, ex, co, ci, top, ct = tables(ch); C, Y, K = numbers(ch, box, deg, yc, floor, sky, s0, hs); nc, np, nv, nj = deg; Fb, Bb = (Q * 12)(), (Q * 72)()
    if LIB.bounds(n, ex, ci, ct, wide([v for p in C for v in p]), nc, wide([v for p in Y for v in p]), np, wide(box), wide(K), nv, nj, Fb, Bb): raise RuntimeError('degree too large')
    Fb, Bb = back(Fb), back(Bb); q, rs = radii(ch, box, C, Y, K, Fb, Bb, r); rows = lambda p, m: [p[2 * (a * (m + 1) - a * (a - 1) // 2):2 * ((a + 1) * (m + 1) - (a + 1) * a // 2)] for a in range(m + 1)]; shape = lambda p, m: [m + 1] + [x for r_ in rows(p, m) for x in [len(r_) // 2] + r_]; r_, s_ = low(*r), low(rs, 64)
    return pack([1, nv, nj, *box, *K, *r_, *s_, *low(q, 20), *top, *Fb, *Bb] + [x for p in C for x in shape(p, nc)] + [x for p in Y for x in shape(p, np)]), ([rows(p, nc) for p in C], K, r_, s_)


DEGREES = [(6, 3, 7, 3), (7, 3, 8, 4), (8, 3, 10, 6), (12, 3, 14, 6)]


def from_line(l, out):
    """one line of data/pieces: chart, S0 HS (fractions), t0 (2) and rt (m.e = m / 2^e), degrees, start (12 times m.e = m 2^e), units (12), kind of digits, r (numerator.exponent); or the number itself"""
    library(out); w_ = l.split('\t')
    if w_[1] == 'raw':
        n = int(w_[2], 16); v = unpack(n) + [0] * 200; p = 70; C = []          # zeros at the end leave no digits
        for _ in range(6):
            k = v[p]; p += 1; C.append([])
            for _ in range(k): l = 2 * v[p]; C[-1].append(v[p + 1:p + 1 + l]); p += 1 + l
        return n, (C, v[8:14], v[14:16], v[16:18]), v[3:8]
    ch = w_[1]; f = [tuple(map(int, (v + '/1').split('/')[:2])) for v in w_[2].split(' ')]; box = [a * SC // b for a, b in f]
    for v in w_[3].split(' '): a, _, e = v.partition('.'); box.append(int(a) * SC >> int(e or 0))
    st = [math.ldexp(int(a), int(e)) for a, e in (v.split('.') for v in w_[5].split(' '))]; un = [v if 'x' in v else int(v) for v in w_[6].split(' ')]; s0, hs = (a / b for a, b in f)
    return piece(ch, box, DEGREES[int(w_[4])], centre(ch, st, s0, (box[2] / SC, box[3] / SC), un), .5 if ch == 'ChI' else .05, int(w_[7]), tuple(map(int, w_[8].split('.'))), s0, hs) + (box,)
