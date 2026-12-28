#!/usr/bin/env python3
"""tubes subr/rowgen.py: BOX-SIDE: narrow pair rows of the first chart over parts of the tubes that stand (Lean: FCPU.*): search in floating numbers, level 1 with the exact twin of the kit, one Lean text a job.
usage: rowgen.py JOBS.jsonl OUTDIR SUBR_DIR LANES MODNAME ROWS_PER_MODULE [MARG]    JOBS: {id, q, sec, part, root, k, k2, cov, path, box, lo, hi}"""
import sys, os, json, math, itertools, collections, time, glob
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # copies of mixtm4_twin_v1 (models), restr_twin_v1, shear_twin_v1 (restriction)
import mixtm4_twin_v1 as T, restr_twin_v1 as RT, shear_twin_v1 as SH  # noqa: E401,E402
HERE = os.path.dirname(os.path.abspath(__file__)); T120, T64, U, S120 = 2. ** 120, 2. ** 64, 1 << 64, 1 << 120; SB_, KB_ = 40, 44
MO = [tuple(int(v) for v in m) for m in json.loads(open(HERE + '/../recs/HEAD_ALL_v2.json').readline())['mono']]
K10, K7, K5, K4, K3 = (T.mk_kit(d, 64) for d in (10, 7, 5, 4, 3)); KIT = {3: K3, 4: K4, 5: K5, 7: K7}; BIN = np.array([[math.comb(i, j) for i in range(8)] for j in range(8)], dtype=float)
assert set(MO) == set(T.monos(7))
polF = lambda c, x: sum(Fr(k[0], 1 << k[-1]) * x ** j for j, k in enumerate(c)); pol = lambda c, x: sum(k[0] / 2. ** k[-1] * x ** j for j, k in enumerate(c)); polc = lambda c, x: sum(complex(k[0], k[1]) / 2. ** k[-1] * x ** j for j, k in enumerate(c))  # noqa: E731
XC = RD = TU = CV = PI = None
def load(SD):
    global XC, RD, TU, CV, PI
    XC = np.load(SD + '/XC.npy', mmap_mode='r'); RD = np.load(SD + '/RD.npy'); ME = json.load(open(SD + '/META.json')); TU, CV = ME['tubes'], ME['curves']; PI = collections.defaultdict(list)
    for r, t in TU.items(): pc, h = [int(v) for v in t[5]], [int(v) for v in t[6]]; PI[t[2]].append(dict(rec=int(r), mod=t[0], th=t[1], cv=t[-1], pci=pc, hi=h, pc=np.array(pc) / T64, h=np.array(h) / T64, ch=t[3], N=t[4], b=tuple(x / T64 for i in range(3) for x in (pc[i] - h[i], pc[i] + h[i]))))
class No(Exception): pass
# ---- the kit in Python (twin)
def pcstD(K, k, e): return T.pconst(K, k * 2 ** (64 - e)) if e <= 64 else (lambda r: T.PM(r.v, r.e + 1, r.bd))(T.pconst(K, (k * U) // 2 ** e))
def ccstD(K, a, b, e): return (pcstD(K, a, e), pcstD(K, b, e))
def hornT(K, S, c):
    R = T.czero
    for k in reversed(c): n, m, e = (k[0], 0, k[1]) if len(k) == 2 else k; R = T.cadd(K, T.cmulC(K, R, S), ccstD(K, n, m, e))
    return R
def nrm(K, Y, kn, ke, e): q = T.cmulC(K, (Y, T.pzero), ccstD(K, kn, 0, ke))[0]; return T.PM(q.v, q.e + e, q.bd)
KE = 40
def nb(h): return [((1 << (64 + KE)) + x // 2) // x for x in h]
def nbe(h, kn): return max(-(-abs((1 << (64 + KE)) - k * x) // (1 << KE)) for k, x in zip(kn, h))
XT = {}
def tubeX(t):
    """the polynomials of the tube as models of the residual kit (xR), exact"""
    if t['rec'] not in XT:
        if len(XT) > 40: XT.clear()
        src = SRC(t); XT[t['rec']] = src
    return XT[t['rec']]
def SRC(t):
    f = open(FILES[t['rec']][0], 'rb'); f.seek(FILES[t['rec']][1]); d = json.loads(f.readline()); assert d['rec'] == t['rec']; o = []
    for x in d['X']:
        c = []
        for part in (x['re'], x['im']): v = sum(int(a) << (160 * T.pexp(K7.L, m)) for a, m in zip(part, MO)); c.append(T.PM(v, 0, 0))
        o.append((c[0], c[1], int(x['rad_re']), int(x['rad_im'])))
    return o
FILES = {}
def index(dirs):
    for d in dirs:
        for f in sorted(glob.glob(d + '/R_*.jsonl')):
            with open(f, 'rb') as g:
                p = 0
                for l in g: FILES[int(l[8:l.index(b',')])] = (f, p); p += len(l)
def level1(t, W, cv, K, K2):
    """lv1 of FCPU.LeafV1, exact: the list of eleven models in the kit K2"""
    sc, sh, rm, rh, um, uh = W; pc, h = t['pci'], t['hi']; kn = nb(h); e = nbe(h, kn); sg = (T.plin(K, sc, sh, 0), T.pzero)
    P0 = nrm(K, T.plin(K, sc - pc[0], sh, 0), kn[0], KE, e); P1 = nrm(K, T.psub(K, T.plin(K, rm - pc[1], rh, 1), hornT(K, sg, cv[1])[0]), kn[1], KE, e); P2 = nrm(K, T.psub(K, T.plin(K, um - pc[2], uh, 2), hornT(K, sg, cv[2])[0]), kn[2], KE, e); z = []
    for a, b, r, i in tubeX(t):
        w = T.csan(K10, T.ccast(K7, K10, (a, b))); w = T.caddErr(T.ccast(K10, K, w), r, i); z.append(SH.cresShear(K, 2, P2, SH.cresShear(K, 1, P1, SH.cresShear(K, 0, P0, w))))
    H = T.cmulC(K, z[0], ccstD(K, 1, 0, 1)); V = hornT(K, sg, cv[3]); L = [T.csub(K, T.cmulC(K, H, H), z[1]), z[2], T.cadd(K, z[3], T.cmulC(K, z[4], H)), z[4], T.cadd(K, z[5], T.cmulC(K, z[6], H)), z[6], T.cadd(K, z[7], T.cmulC(K, z[8], H)), z[8], T.cadd(K, z[9], T.cmulC(K, z[10], H)), z[10], T.cadd(K, V, H)]
    return [T.ccast(K, K2, x) for x in L], (kn, e)
def written(K2, L):
    """short numbers: digits (96 bits each, offset 2^95) and errors; the floats of the same list"""
    N, E, n = [], [], K2.L.D + 1; F = np.zeros((11, n, n, n), complex); er = np.zeros(11); M = T.monos(K2.L.D)
    for j, z in enumerate(L):
        w = []
        for x in z: d = T.digits(K2, x); assert max(abs(v) for v in d.values()) < 1 << 94; w.append(sum((d[m] + (1 << 95)) << (96 * i) for i, m in enumerate(M))); y = T.PM(sum(d[m] << (160 * T.pexp(K2.L, m)) for m in M), 0, 0); assert T.csan(K2, (y, y))[0].v == x.v
        N.append(tuple(w)); E.append((z[0].e, z[1].e)); er[j] = max(E[-1]) / T64; a, b = T.digits(K2, z[0]), T.digits(K2, z[1])
        for m in M: F[(j,) + m] = complex(a[m] / T64, b[m] / T64)
    return N, E, F, er * (1 + 1e-9) + 1e-18
# ---- rectangles in floating numbers (as in sim9)
pt = lambda z: (z.real, z.real, z.imag, z.imag); add = lambda x, y: (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3]); neg = lambda x: (-x[1], -x[0], -x[3], -x[2]); sub = lambda x, y: add(x, neg(y))  # noqa: E731
def mul(x, y):
    p = lambda a, b, c, d: (min(a * c, a * d, b * c, b * d), max(a * c, a * d, b * c, b * d)); q, r, s, t = p(x[0], x[1], y[0], y[1]), p(x[2], x[3], y[2], y[3]), p(x[0], x[1], y[2], y[3]), p(x[2], x[3], y[0], y[1]); return (q[0] - r[1], q[1] - r[0], s[0] + t[0], s[1] + t[1])
def inv(x):
    sl = lambda a, b: 0. if a <= 0 <= b else min(a * a, b * b); sh = lambda a, b: max(a * a, b * b); n0, n1 = sl(x[0], x[1]) + sl(x[2], x[3]), sh(x[0], x[1]) + sh(x[2], x[3])  # noqa: E731
    if n0 <= 1e-12: return None
    lo = lambda a: a / (n1 if a >= 0 else n0); return (lo(x[0]), -lo(-x[1]), lo(-x[3]), -lo(x[2]))  # noqa: E731
nm = lambda x: math.hypot(max(abs(x[0]), abs(x[1])), max(abs(x[2]), abs(x[3])))  # noqa: E731
def shift(C, cen, wid):
    n = C.shape[1]
    for ax in range(3): M = np.array([[BIN[j, i] * cen[ax] ** (i - j) * wid[ax] ** j if i >= j else 0. for i in range(n)] for j in range(n)]); C = np.moveaxis(np.tensordot(M, C, axes=(1, ax + 1)), 0, ax + 1)
    return C
class Lin:
    def __init__(s, D, er): s.D, s.er = D, er
    def rd(s, L):
        A = sum(k * s.D[j] for j, k in L); e = sum((abs(k.real) + abs(k.imag)) * s.er[j] for j, k in ((j, complex(k)) for j, k in L)); a = A[0, 0, 0]; r, i = (np.abs(A.real).sum() - abs(a.real) + e) * (1 + 1e-9), (np.abs(A.imag).sum() - abs(a.imag) + e) * (1 + 1e-9); return (a.real - r, a.real + r, a.imag - i, a.imag + i)
dy = lambda x: round(x * 2. ** SB_); dz = lambda a: a / 2. ** SB_  # noqa: E731
def members(P):
    """the two members: rectangles X0 .. X5 and the numbers MB of Lean"""
    d0 = P.D[0][0, 0, 0]; z1 = np.sqrt(d0 + 0j); za, zb = dy(z1.real), dy(z1.imag); z1 = complex(dz(za), dz(zb)); E = nm(sub(P.rd([(0, 1.)]), pt(z1 * z1))) * (1 + 1e-7) + 1e-15; R = math.sqrt(nm(P.rd([(0, 1.)]))) * (1 + 1e-7) + 1e-14; a1 = abs(z1) * (1 - 1e-12); far = a1 ** 2 > E * (1 + 1e-5); O = []
    if far: r = (E / (a1 + math.sqrt(a1 * a1 - E))) * (1 + 1e-6) + 1e-14; far = r < .8 * R
    if not far: r, za, zb, z1 = R, 0, 0, 0j
    ms = []
    for z in ((z1, -z1) if far else (0j,)):
        dv = (-r, r, -r, r); X = [P.rd([(1, 1.)])]; m5 = []
        for j in (10, 2, 4, 6, 8):
            ka = 1. if j == 10 else P.D[j + 1][0, 0, 0]; mu = complex(ka / (2 * z)) if far else 0j; mu = complex(dz(dy(mu.real)), dz(dy(mu.imag))); m5.append((dy(mu.real), dy(mu.imag)))
            L = [(j, 1.), (0, mu)] + ([(j + 1, z)] if j != 10 else []); k = -mu * z * z + (z if j == 10 else 0); G = sub(add(P.rd([(j + 1, 1.)]) if j != 10 else (1., 1., 0., 0.), pt(-2 * mu * z)), mul(pt(mu), dv)); X.append(add(add(P.rd(L), pt(k)), mul(dv, G)))
        O.append(X); ms.append(m5)
    ri = lambda x: int(math.ceil(x * T64)) + 1  # noqa: E731
    return O, dict(far=far, za=za, zb=zb, r=ri(r * (1 + 1e-9)), E=ri(E) if far else 0, D0=int(math.floor(a1 * T64 * (1 - 1e-12))) if far else 0, m=ms[0], m2=ms[1] if far else [])
def quant(ch, X, Q, P):
    if ch[2:] == 'G1': return [X[1], inv(X[1]), X[2], X[3], X[4], mul(P, X[4]), X[5], mul(P, X[5])]                                  # e i s a1 b0 b1 c1 d2
    if ch[2:] == 'G2': q = mul(mul(Q, Q), X[1]); a = mul(mul(P, P), X[0]); a = (a[0], a[1], a[2] + 1, a[3] + 1); k = mul(mul(X[2], a), X[5]); return [inv(q), q, X[2], X[3], mul(P, X[3]), mul(X[2], X[4]), k, mul(P, k)]   # e i s a0 a1 b1 c1 d2
    k = mul(mul(P, P), X[1]); e = neg(mul(X[2], (1 + k[0], 1 + k[1], k[2], k[3]))); return [e, inv(e), X[2], X[3], mul(P, X[3]), X[4], mul(P, X[4]), X[5]]     # e i s a0 a1 b0 b1 d2
# places of these quantities among the sixteen of a row: e i s S E v a1 b1 d2 a0 b0 c1 a3 b3 c2 w
IDQ = dict(G1=(0, 1, 2, 6, 10, 7, 11, 8), G2=(0, 1, 2, 9, 6, 7, 11, 8), G3m=(0, 1, 2, 9, 6, 10, 7, 8)); SOFT = dict(G1=(1,), G2=(0,), G3m=(1,))
def vals(ch, z, sg, rho):
    if ch[2:] == 'G1': return [z[1], 1 / z[1], z[2], z[3], z[4], rho * z[4], z[5], rho * z[5]]
    if ch[2:] == 'G2': q = sg * sg * z[1]; k = z[2] * (1j + rho ** 2 * z[0]) * z[5]; return [1 / q, q, z[2], z[3], rho * z[3], z[2] * z[4], k, rho * k]
    e = -z[2] * (1 + rho ** 2 * z[1]); return [e, 1 / e, z[2], z[3], rho * z[3], z[4], rho * z[4], z[5]]
def place(TB, cv, N, t, rho, u):
    sg = t ** (1 / N); a, b = rho - pol(cv[1], sg), u - pol(cv[2], sg)
    for q in TB:
        w = (np.array([sg, a, b]) - q['pc']) / q['h']
        if np.abs(w).max() <= 1 + 1e-9: x = XC[q['rec']] @ np.prod(w[None, :] ** np.array(MO), axis=1); d = np.sqrt(x[0] ** 2 / 4 - x[1] + 0j); return [[x[2], polc(cv[3], sg) + v] + [x[j] + x[j + 1] * v for j in (3, 5, 7, 9)] for v in (x[0] / 2 + d, x[0] / 2 - d)], sg
    return None
def iroot(n, N):
    """floor of the N-th root"""
    x = int(round(n ** (1. / N))) if n < 1 << 1000 else 0
    while x ** N > n: x -= max(1, (x ** N - n) // (N * max(1, x) ** (N - 1)))
    while (x + 1) ** N <= n: x += max(1, (n - x ** N) // (N * (x + 1) ** (N - 1)))
    return x
def supB(c, m, h):
    """supB of FCPW.PolV1 for the polynomial c (Fractions)"""
    d = [Fr(0)] * len(c)
    for a in reversed(c): d = [a + m * d[0]] + [d[i - 1] + (m * d[i] if i < len(d) else 0) for i in range(1, len(d))]
    s = Fr(0)
    for a in reversed(d[1:]): s = abs(a) + h * s
    return d[0] + h * s if d else Fr(0)
class Row:
    def __init__(s, j, marg, deg):
        s.j = j; q, sec = j['q'], j['sec']; TB = PI.get(q, [])
        if not TB: raise No('no tubes')
        cs = collections.Counter(t['cv'] for t in TB); m = j.get('cv') or cs.most_common(1)[0][0]; s.TB = sorted([t for t in TB if t['cv'] == m], key=lambda t: -np.prod(t['h'])); s.cv = CV[m]; s.N = TB[0]['N']; s.ch = TB[0]['ch']; assert s.ch[0] == sec; s.b = tuple(j['box']); s.lo, s.hi, s.sm = j['lo'], j['hi'], j['sm']; s.K2 = KIT[deg]; s.K1 = K7
        s.fr = [Fr(k[0], 1 << k[-1]) for k in s.cv[1]], [Fr(k[0], 1 << k[-1]) for k in s.cv[2]]; b = s.b; g = np.linspace(0, 1, 5); W = []; miss = 0; rx = []; W2 = []
        for x, y, z in itertools.product(g, repeat=3):
            t, r, u = (b[0] + (b[1] - b[0]) * x) / T120, (b[2] + (b[3] - b[2]) * y) / T64, (b[4] + (b[5] - b[4]) * z) / T64; r4 = r ** 4; r3, ss = (1 - t * (1 + r4 * (1 - u)), 1 - t * r4 * u / 2) if sec == 'A' else (1 - t * (1 - r4 * u), 1 - t * r4 * (1 - u) / 2)
            nd = s.lo <= r3 * T64 * (1 + 1e-12) and r3 * T64 * (1 - 1e-12) <= s.hi and ss * T64 * (1 + 1e-12) >= s.sm; p = place(s.TB, s.cv, s.N, t, r, u)
            if not nd:
                if p is not None: W2 += [vals(s.ch, z_, p[1], r) for z_ in p[0]]
                continue
            if p is None: miss += 1; continue
            W += [vals(s.ch, z_, p[1], r) for z_ in p[0]]
        if miss: raise No('%d needed places without a tube' % miss)
        s.empty = not W; W = W or W2
        if W: W = np.array(W); lo = np.stack([W.real.min(0), W.imag.min(0)], 1); hi = np.stack([W.real.max(0), W.imag.max(0)], 1); s.mg = marg * (hi - lo).max(1) + 1e-5; s.Y = np.stack([lo[:, 0] - s.mg, hi[:, 0] + s.mg, lo[:, 1] - s.mg, hi[:, 1] + s.mg], 1)
        # the letters of the leaf
        s0, s1 = iroot(b[0] * (1 << (64 * s.N)) // S120, s.N) - 1, iroot(b[1] * (1 << (64 * s.N)) // S120, s.N) + 2; m2 = lambda a, c: ((a + c) // 2, (c - a) // 2 + ((c - a) >> 40) + 4)  # noqa: E731
        s.W = m2(s0, s1) + m2(b[2], b[3]) + m2(b[4], b[5]); s.L1 = {}; s.parts = []; s.ev = 0
    def void(s, B):
        A = s.ch[0] == 'A'; t0, t1, r0, r1, u0, u1 = B[0] / T120, B[1] / T120, B[2] / T64, B[3] / T64, B[4] / T64, B[5] / T64; r04, r14 = r0 ** 4, r1 ** 4
        xlo, xhi, ylo = (r04 * (1 - u1), r14 * (1 - u0), r04 * u0) if A else (-r14 * u1, -r04 * u0, r04 * (1 - u1)); e = 1e-9; return (1 + xlo > e and 1 - t0 * (1 + xlo) < s.lo / T64 - e) or (1 + xhi > e and s.hi / T64 + e < 1 - t1 * (1 + xhi)) or (ylo >= 0 and 1 - t0 * ylo / 2 < s.sm / T64 - e)
    def frame(s, B, low=0):
        """box H of the frame (integers) that holds the box B: the numbers of incF; exact roots (a leaf may begin at the edge of a tube); low = 1: the parity is made up at the lower end"""
        N = s.N; lo0 = iroot(B[0] * (1 << (64 * N)) // S120, N); v = -(-(B[1] * (1 << (64 * N))) // S120); hi0 = iroot(v - 1, N) + 1
        if (lo0 + hi0) % 2: lo0, hi0 = (lo0 - 1, hi0) if low else (lo0, hi0 + 1)
        m, d = Fr(lo0 + hi0, 1 << 65), Fr(hi0 - lo0, 1 << 65); H = [lo0, hi0]
        for c, a, b in ((s.fr[0], B[2], B[3]), (s.fr[1], B[4], B[5])): l = math.floor(a - supB(c, m, d) * U) - 1; h = math.ceil(b + supB([-x for x in c], m, d) * U) + 1; h += (l + h) % 2; H += [l, h]
        return H
    def tree(s, H, use, dep=0):
        """tree of cuts: the box H in the union of the tubes; indexes into use (filled)"""
        for i, t in enumerate(s.TB):
            if all(t['pci'][a] - t['hi'][a] <= H[2 * a] and H[2 * a + 1] <= t['pci'][a] + t['hi'][a] for a in range(3)):
                if i not in use: use.append(i)
                return ('l', i)
        if dep > 14: return None
        best = None
        for i, t in enumerate(s.TB):
            lo = [max(H[2 * a], t['pci'][a] - t['hi'][a]) for a in range(3)]; hi = [min(H[2 * a + 1], t['pci'][a] + t['hi'][a]) for a in range(3)]
            if any(h - l <= 0 for l, h in zip(lo, hi)): continue
            v = math.prod((hi[a] - lo[a]) / (H[2 * a + 1] - H[2 * a]) for a in range(3))
            if best is None or v > best[0] * 1.0001: best = (v, lo, hi)
        if best is None: return None
        _, lo, hi = best
        for a in range(3):
            for c in (lo[a], hi[a]):
                if H[2 * a] < c < H[2 * a + 1]:
                    H1, H2 = list(H), list(H); H1[2 * a + 1] = c; H2[2 * a] = c; l = s.tree(H1, use, dep + 1); r = l and s.tree(H2, use, dep + 1); return ('n', a, c, l, r) if l and r else None
        return None
    def cover(s, B):
        for m in (1, 2, 4, 8, 16):
            use, S = [], []; cut = [B[0] + (B[1] - B[0]) * k // m for k in range(m + 1)]
            for k in range(m):
                H = s.frame((cut[k], cut[k + 1]) + tuple(B[2:])); u0_ = list(use); tr = s.tree(H, use)
                if tr is None: use[:] = u0_; H = s.frame((cut[k], cut[k + 1]) + tuple(B[2:]), 1); tr = s.tree(H, use)
                if tr is None: break
                S.append((cut[k + 1], H, tr))
            else: return use, S
        return None
    def lev(s, i):
        if i not in s.L1: L, n = level1(s.TB[i], s.W, s.cv, s.K1, s.K2); N, E, F, er = written(s.K2, L); s.L1[i] = dict(N=N, E=E, F=F, er=er, nb=n)
        return s.L1[i]
    def sbx(s, B):
        """sub-box of the letters of the leaf (integers over 2^KB_) that holds the box B"""
        sc, sh, rm, rh, um, uh = s.W; N, k = s.N, KB_; o = []
        a = iroot((B[0] << ((64 + k) * N)) // S120, N) - 1; b = iroot((B[1] << ((64 + k) * N)) // S120, N) + 2; E = [(a, b, sc, sh), (B[2] << k, B[3] << k, rm, rh), (B[4] << k, B[5] << k, um, uh)]
        for lo, hi, m, g in E: x = (lo - (m << k)) // g; y = -((-(hi - (m << k))) // g); y += (x + y) % 2; c, w = (x + y) // 2, (y - x) // 2; w = max(w, 1); assert abs(c) + w <= 1 << k, (c, w); o += [c, w]
        return o
    def over(s, B, keep=False):
        c = s.cover(B)
        if c is None: return 98., -1, None
        use, S = c; bx = s.sbx(B); q = 2. ** KB_; cen, wid = [bx[2 * i] / q for i in range(3)], [bx[2 * i + 1] / q for i in range(3)]; s0, s1 = (B[0] / T120) ** (1 / s.N), (B[1] / T120) ** (1 / s.N); w, why, out = -9., None, []
        for i in use:
            l = s.lev(i); s.ev += 1; P = Lin(shift(l['F'], cen, wid), l['er']); O, M = members(P); Z = [quant(s.ch, X, (s0 * (1 - 1e-12), s1 * (1 + 1e-12), 0., 0.), (B[2] / T64, B[3] / T64, 0., 0.)) for X in O]
            for z in Z:
                for j, v in enumerate(z):
                    if j in SOFT[s.ch[2:]]: continue
                    if v is None: return 99., j, None
                    d = max(s.Y[j][0] - v[0], v[1] - s.Y[j][1], s.Y[j][2] - v[2], v[3] - s.Y[j][3]) / s.mg[j]
                    if d > w: w, why = d, j
            out.append((i, M, Z, [X[0] for X in O]))
        return w, why, (use, S, bx, out)
    def search(s, cap=60, dmax=10):
        def go(B, d):
            if s.void(B): return ('v',)
            w, why, o = s.over(B)
            if w <= 0: s.parts.append((B, o)); return ('p', len(s.parts) - 1)
            if d >= dmax or len(s.parts) > cap: raise No('too many parts, reason %s over %.2f' % (why, w))
            best = None
            for ax in range(3):
                m = (B[2 * ax] + B[2 * ax + 1]) // 2; B1, B2 = list(B), list(B); B1[2 * ax + 1] = m; B2[2 * ax] = m; ws = [0. if s.void(x) else s.over(tuple(x))[0] for x in (B1, B2)]; sc = max(ws[0], ws[1], 0) + .3 * max(0, min(ws))
                if best is None or sc < best[0]: best = (sc, ax, m, tuple(B1), tuple(B2))
            _, ax, m, B1, B2 = best; return ('n', ax, m, go(B1, d + 1), go(B2, d + 1))
        s.t = ('v',) if s.empty and s.void(s.b) else go(s.b, 0)
        # the numbers of the row
        n = 8; H = [None] * n; none = [False] * n; X0 = None; un = lambda a, b: b if a is None else (min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3]))  # noqa: E731
        for B, (use, S, bx, out) in s.parts:
            for i, M, Z, x0 in out:
                for x in x0: X0 = un(X0, x)
                for z in Z:
                    for j, v in enumerate(z):
                        if v is None: none[j] = True
                        else: H[j] = un(H[j], v)
        y = [[0, 1 << 60, 0, 1 << 60] for _ in range(16)]
        for j, h in enumerate(H):
            if h is None or none[j] or max(abs(v) for v in h) > 5e5: continue
            f = lambda v: math.floor((v - 1.5e-7) * 2 ** 20) + (1 << 40); g = lambda v: math.floor((v + 1.5e-7) * 2 ** 20) + 1 + (1 << 40); y[IDQ[s.ch[2:]][j]] = [f(h[0]), g(h[1]), f(h[2]), g(h[3])]  # noqa: E731
        s.y = [v for q in y for v in q]; s.rx = [math.floor((X0[0] - 1e-9) * T64), math.ceil((X0[1] + 1e-9) * T64), math.floor((X0[2] - 1e-9) * T64), math.ceil((X0[3] + 1e-9) * T64)] if X0 else [0, 0, 0, 0]
# ---- Lean text
Z_ = lambda v: str(v) if v >= 0 else '(%d)' % v; LI = lambda v: '[' + ', '.join(Z_(x) for x in v) + ']'  # noqa: E731
def ctT(t, ix): return '(.leaf %d)' % ix[t[1]] if t[0] == 'l' else '(.node %d %s %s %s)' % (t[1], Z_(t[2]), ctT(t[3], ix), ctT(t[4], ix))
def lean(s, n):   # n = text of the number
    """definitions and the theorem r<n> of one row; modules needed"""
    CH = {'A_G1': 'AG1', 'C_G1': 'CG1', 'A_G2': 'AG2', 'C_G3m': 'CG3m'}[s.ch]; A = 'true' if s.ch[0] == 'A' else 'false'; d = s.K2.L.D; ids = sorted({i for _, o in s.parts for i in o[0]}); t0 = s.TB[0]; cur = 'FCPX.Curve.' + t0['mod'].split('.')[2]; b = s.b; o = []; ty = {}; k_ = {i: 'k%d' % a for a, i in enumerate(ids)}; imp = {'FCPU.%sV1' % CH} | {s.TB[i]['mod'] for i in ids}
    o.append('def W%s : FCPU.WB := ⟨%s⟩' % (n, ', '.join(map(Z_, s.W)))); hyp = []
    for i in ids:
        t = s.TB[i]; l = s.L1[i]; p = '%s.%s' % (t['mod'], t['th'][:-5]); kn, e = l['nb']; a = '%s_%d' % (n, ids.index(i)); ty[i] = (p, t)
        o.append('def N%s : List (Nat × Nat) := [%s]' % (a, ', '.join('(%d, %d)' % x for x in l['N']))); o.append('def E%s : List (Nat × Nat) := [%s]' % (a, ', '.join('(%d, %d)' % x for x in l['E'])))
        o.append('theorem L%s : FCPU.L1 K10 K7 K%d %s_pc %s_h W%s %s.rc %s.uc %s.vc %s_rR %s_rI %s_X (FCPU.xlD K%d (FCPL.unL K%d FCPL.pos%d_160 N%s) E%s) := FCPU.lv1_in (n := ⟨%d, %d, %d, %d, %d⟩) K10_lok K7_lok K%d_lok rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)' % (a, d, p, p, n, cur, cur, cur, p, p, p, d, d, d, a, a, kn[0], kn[1], kn[2], KE, e, d))
        hyp.append('(%s : OLFP.%s.KT2 K %s.rc %s.uc %s.vc %s.prog2 %s.out2 K10 K7 %s_pc %s_h %s_rR %s_rI %s_X)' % ((k_[i], CH) + (cur,) * 5 + (p,) * 5))
    o.append('def y%s : FCF.R2.Rw := FCF.R2.Rw.mk %d %s' % (n, s.j['k'], ' '.join(map(str, list(b) + s.y)))); o.append('def x%s : FCF.Rc.RR := FCF.Rc.RR.mk %s' % (n, ' '.join(map(Z_, s.rx)))); D = ('OLFP.%s' % CH)
    def tm(t):
        if t[0] == 'v': return '(FCPU.rowPL_void (by decide +kernel))'
        if t[0] == 'n': return '(FCPU.rowPL_%s %d (by decide +kernel) %s %s)' % ('TRU'[t[1]], t[2], tm(t[3]), tm(t[4]))
        B, (use, S, bx, out) = s.parts[t[1]]; ix = {i: a for a, i in enumerate(use)}; L = '[%s]' % ', '.join('(%s_pc, %s_h)' % (ty[i][0], ty[i][0]) for i in use); SS = '[%s]' % ', '.join('(%d, (%s, %s), %s)' % (m, LI([(H[2 * a] + H[2 * a + 1]) // 2 for a in range(3)]), LI([(H[2 * a + 1] - H[2 * a]) // 2 for a in range(3)]), ctT(tr, ix)) for m, H, tr in S); al = 'FCPW.all_nil'
        for i, M, _, _ in reversed(out):
            p, tb = ty[i]; ml = lambda v: '[%s]' % ', '.join('(%d, %d)' % x for x in v)  # noqa: E731
            al = '(FCPW.all_cons (FCPU.%s.on %s.D rfl %s_tube K%d_lok rfl L%s_%d (by decide) (s := %d) (b := ⟨%s, %d⟩) (M := ⟨%s, %s, %s, %d, %d, %d, %s, %s⟩) (by decide +kernel) %s hJ) %s)' % (CH, cur, p, d, n, ids.index(i), SB_, ', '.join(map(Z_, bx)), KB_, 'true' if M['far'] else 'false', Z_(M['za']), Z_(M['zb']), M['r'], M['E'], M['D0'], ml(M['m']), ml(M['m2']), k_[i], al)
        return '(FCPU.rowPL_part (N := %d) (L := %s) (S := %s) (by decide) %s (by decide +kernel))' % (s.N, L, SS, al)
    o.append('theorem r%s {K J : Real -> Real -> Real -> Complex -> FCF.R2.Tup -> Prop} (hJ : OLFP.JOK %s J) %s : FaceJ.RowPL %s K J %d %d %d y%s x%s :=\n  %s' % (n, A, ' '.join(hyp), A, s.lo, s.hi, s.sm, n, n, tm(s.t))); return o, imp, [ty[i][1]['mod'] + '.' + ty[i][1]['th'] for i in ids]
def solve(j, marg, deg, dep, tag):
    """rows of one job: a leaf that needs too many parts is halved (own numbers for each half)"""
    try: r = Row(j, marg, deg); r.search(); return [(tag, 'ok', r)]
    except No as e:
        if dep >= 4 or not str(e).startswith('too many'): return [(tag, str(e), None)]
        b = j['box']; w = [(b[1] / b[0] - 1) / .04, (b[3] - b[2]) / T64 / .012, (b[5] - b[4]) / T64 / .031]; ax = w.index(max(w)); m = (b[2 * ax] + b[2 * ax + 1]) // 2; o = []
        for k in (0, 1): c = list(b); c[2 * ax + 1 - k] = m; o += solve(dict(j, box=c), marg, deg, dep + 1, tag + 'ab'[k])
        return o
def one(a):
    j, marg, deg = a; T0 = time.time(); out = []
    try: Q = solve(j, marg, deg, 0, '')
    except Exception as e: Q = [('', 'error ' + repr(e)[:200], None)]
    for tag, st, r in Q:
        if r is None: out.append((j['id'], tag, st, 0, None, None, None, None)); continue
        try: o, imp, tb = lean(r, '%d%s' % (j['n'], tag)); out.append((j['id'], tag, 'ok', len(r.parts), o, sorted(imp), tb, dict(b=list(r.b), y=r.y, x=r.rx, nd=[r.lo, r.hi, r.sm])))
        except Exception as e: out.append((j['id'], tag, 'error ' + repr(e)[:200], 0, None, None, None, None))
    return out, time.time() - T0
if __name__ == '__main__':
    from multiprocessing import get_context
    JF, OD, SD, NL, MN, RPM = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], int(sys.argv[6]); marg = float(sys.argv[7]) if len(sys.argv) > 7 else .35; deg = int(os.environ.get('DEG', '3')); load(SD); index(os.environ['RECS'].split(',')); J = [json.loads(l) for l in open(JF)]; os.makedirs(OD + '/src/FCPU', exist_ok=True); C = collections.Counter(); par = []; tim = 0.; T0 = time.time(); HD = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', 'set_option linter.all false', '', '/-! tubes subr/rowgen.py: narrow pair rows of the first chart over parts of the tubes that stand (FCPU.RowV1) -/', '']
    for i, j in enumerate(J): j['n'] = i % RPM
    tab = open(OD + '/ROWS_%s.jsonl' % MN, 'w')
    with get_context('fork').Pool(NL, maxtasksperchild=60) as p:
        buf = []
        for i, (z, tt) in enumerate(p.imap(one, [(j, marg, deg) for j in J], chunksize=1)):
            buf.append((J[i], z)); tim += tt; [C.update([q[2].split(',')[0][:40]]) for q in z]; par += [q[3] for q in z if q[2] == 'ok']
            if len(buf) == RPM or i == len(J) - 1:
                m = '%s%04d' % (MN, i // RPM); ok = [(j, q) for j, z_ in buf for q in z_ if q[2] == 'ok']
                if ok:
                    imp = sorted({x for _, q in ok for x in q[5]}); tx = ['import MixTMKitLok160V1', 'import FaceJ.PairV1', 'import FCPL.DataV1'] + ['import ' + x for x in imp] + [''] + HD + ['namespace FCPU.%s' % m, '', 'open MixTM5 MixTMS MixTMKits5', '', 'set_option maxHeartbeats 0', '']
                    for _, q in ok: tx += q[4] + ['']
                    open(OD + '/src/FCPU/%s.lean' % m, 'w').write('\n'.join(tx + ['end FCPU.%s' % m, ''] + ['#print axioms FCPU.%s.r%d%s' % (m, j['n'], q[1]) for j, q in ok]) + '\n')
                for j, z_ in buf:
                    for q in z_: tab.write(json.dumps(dict(id=q[0] + ('/' + q[1] if q[1] else ''), ok=q[2], parts=q[3], module='FCPU.' + m, theorem='r%d%s' % (j['n'], q[1]), tubes=q[6], row=q[7], job={k: j[k] for k in ('q', 'sec', 'part', 'root', 'k', 'k2', 'cov', 'path', 'A', 'B')})) + '\n')
                tab.flush(); buf = []
                if (i // RPM) % 100 == 99: print(i + 1, 'of', len(J), dict(C), '%.0f s' % (time.time() - T0), flush=True)
    par.sort(); print(dict(C)); print('parts a row: median', par[len(par) // 2], 'mean %.1f' % (sum(par) / len(par)), 'max', par[-1], 'time a job %.1f s' % (tim / len(J)), 'all %.0f s' % (time.time() - T0))
