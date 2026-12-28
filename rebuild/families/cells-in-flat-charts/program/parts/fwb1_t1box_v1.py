#!/usr/bin/env python3
"""exact data for the kill T1 over a whole box (Lean: FWSG.PairT:
one(C, ci, hi, EX, UNK)       one zero, unknowns P or Z<k>: dict(X, U, S, r, D) or None
one_parts(C, ci, hi, EX, UNK, most)   one zero, part by part (Lean: FWSG.OneP): dict(kind 'TP1', tree, n, points) or None
two(C, ci, hi, EX, UNK, J)    two zeros, unknowns P or Z<k>: dict(kind 'T', Y, E, O, w, S, r, D) or dict(kind 'T2', Y, E, O, d, A, B, S, r, D, D2) or None
C: cen_st, rinN of the box.  lean(d, ..): the Lean text of the data."""
import sys, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + '/t1']
import disc_emit_v3 as DE
from fwb1_chartZ_v1 import T6
T64 = 1 << 64; T6 = [tuple(m) for m in T6]; I0 = T6.index((0, 0, 0)); others = lambda s: [i for i in range(4) if i != s]; PQ = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def digs(s):
    s = int(s); o = []
    for _ in range(len(T6)): f = s & ((1 << 96) - 1); s >>= 96; o.append(-(f >> 1) if f & 1 else f >> 1)
    return o
EVEN = [i != I0 and all(e % 2 == 0 for e in m) for i, m in enumerate(T6)]
def rg(d, s):
    """(centre, radius) of the polynomial over the cube and s: monomials with even exponents lie in [0, 1] (FWSG.K.rgL)"""
    c2 = 2 * d[I0]; s2 = 2 * s
    for i, v in enumerate(d):
        if v == 0 or i == I0: continue
        if EVEN[i]: c2 += v; s2 += abs(v)
        else: s2 += 2 * abs(v)
    v = c2 // 2; return v, (abs(c2 - 2 * v) + s2 + 1) // 2
def ball(C, N, j):
    """the ball of the unknown j over the box: range of the centre polynomial + inner radius"""
    a, ra = rg(digs(C['cen_st'][j][0][0]), int(C['rinN'][j])); b, rb = rg(digs(C['cen_st'][j][0][1]), int(C['rinN'][N + j])); return a, b, max(ra, rb)
def mul(x, y): return (x[0] * y[0] - x[1] * y[1]) // T64, (x[0] * y[1] + x[1] * y[0]) // T64, ((abs(x[0]) + abs(x[1])) * y[2] + (abs(y[0]) + abs(y[1])) * x[2] + 2 * (x[2] * y[2])) // T64 + 2
def add(x, y): return x[0] + y[0], x[1] + y[1], x[2] + y[2]
def sub(x, y): return x[0] - y[0], x[1] - y[1], x[2] + y[2]
def up(x): return abs(x[0]) + abs(x[1]) + 2 * x[2]
Z0 = (0, 0, 0); ONE = (T64, 0, 0)
def masses(ci, hi, EX, r=3, S=1 << 40):
    """ml a <= S m_a / m_r <= mh a over the box, the best whole numbers of FWSG.K.msOK"""
    lo = [max(0, int(c) - int(h)) for c, h in zip(ci, hi)]; up_ = [max(0, int(c) + int(h)) for c, h in zip(ci, hi)]; ml, mh = [], []
    pr = lambda f, e: f[0] ** e[0] * f[1] ** e[1] * f[2] ** e[2]
    for a in range(4):
        A = [max(0, EX[k][a] - EX[k][r]) for k in range(3)]; B = [max(0, EX[k][r] - EX[k][a]) for k in range(3)]; u, v = 1 << (64 * sum(A)), 1 << (64 * sum(B))
        ml.append(S * pr(lo, A) * v // (pr(up_, B) * u)); d = pr(lo, B) * u
        if d == 0: return None
        mh.append(-((-S * pr(up_, A) * v) // d))
    return ml, mh
def disc(M, U, rr): q = dict(ml=M[0], mh=M[1], cr=[u[0] for u in U], ci=[u[1] for u in U], r=rr); s = DE.solve(q); assert s is None or DE.check(s); return s
def entries(X, UNK):
    """the six R in balls from the unknowns of one zero (FWSG.K.roP, roZ)"""
    if UNK == 'P': return X[4:10]
    pl = others(int(UNK[1])) + [int(UNK[1])]; s2 = mul(X[3], X[3]); U = [None] * 6; px = lambda i, j: PQ.index(tuple(sorted((pl[i], pl[j]))))
    for (i, j), v in (((0, 1), mul(s2, X[4])), ((0, 2), mul(s2, X[5])), ((1, 2), mul(s2, X[6])), ((0, 3), X[7]), ((1, 3), X[8]), ((2, 3), X[9])): U[px(i, j)] = v
    return U
def one(C, ci, hi, EX, UNK):
    if UNK[0] not in 'PZ': return None
    X = [Z0] * 10
    for j in (range(4, 10) if UNK == 'P' else range(3, 10)): X[j] = ball(C, 10, j)
    U = entries(X, UNK)
    M = masses(ci, hi, EX); D = M and disc(M, U, [2 * u[2] for u in U]); return D and dict(kind='T', X=X, U=U, S=1 << 40, r=3, D=D)
hpl = lambda J, j: 10 + j if j < J else 9 + j
def jset(UNK, J): js = range(4, 10) if UNK == 'P' else range(3, 10); return sorted(set(js) | {hpl(J, j) for j in js if j != J} | {19})
def EO(UNK, J, Y):
    """even and odd parts of the six R in balls:"""
    hb = lambda j: ONE if j == J else Y[hpl(J, j)]
    if UNK == 'P': return Y[4:10], [hb(j) for j in range(4, 10)]
    G = Y[19]; eB = lambda A1, A2, B1, B2: add(mul(A1, B1), mul(G, mul(A2, B2))); oB = lambda A1, A2, B1, B2: add(mul(A1, B2), mul(A2, B1)); a, b = Y[3], hb(3); t, r = eB(a, b, a, b), oB(a, b, a, b); pl = others(int(UNK[1])) + [int(UNK[1])]; px = lambda i, j: PQ.index(tuple(sorted((pl[i], pl[j])))); E, O = [None] * 6, [None] * 6
    for j, i, k in ((4, 0, 1), (5, 0, 2), (6, 1, 2)): E[px(i, k)] = eB(t, r, Y[j], hb(j)); O[px(i, k)] = oB(t, r, Y[j], hb(j))
    for j, i, k in ((7, 0, 3), (8, 1, 3), (9, 2, 3)): E[px(i, k)] = Y[j]; O[px(i, k)] = hb(j)
    return E, O
def two(C, ci, hi, EX, UNK, J):
    if UNK[0] == 'S': return None
    Y = [Z0] * 20
    for j in jset(UNK, J): Y[j] = ball(C, 20, j)
    E, O = EO(UNK, J, Y); w = math.isqrt(up(Y[19]) * T64) + 1; M = masses(ci, hi, EX)
    if not M: return None
    D = disc(M, E, [2 * e[2] + (w * up(o) // T64 + 1) for e, o in zip(E, O)]); b = dict(Y=Y, E=E, O=O, S=1 << 40, r=3)
    if D: return dict(b, kind='T', w=w, D=D)
    # a disc per zero: a root of D in the ball d
    a = complex(Y[19][0], Y[19][1]) / 2. ** 64; s = a ** .5
    if abs(s) == 0: return None
    dc = (int(round(s.real * 2. ** 64)), int(round(s.imag * 2. ** 64))); lo = max(abs(dc[0]), abs(dc[1]))
    if lo == 0: return None
    e = up(sub(Y[19], mul((*dc, 0), (*dc, 0)))) * T64; d = (*dc, -(-e // lo))
    if d[2] > lo // 2: return None
    A = [add(x, mul(d, o)) for x, o in zip(E, O)]; B = [sub(x, mul(d, o)) for x, o in zip(E, O)]; D1 = disc(M, A, [2 * u[2] for u in A]); D2 = D1 and disc(M, B, [2 * u[2] for u in B])
    return dict(b, kind='T2', d=d, A=A, B=B, D=D1, D2=D2) if D2 else None
# ---------------------------------------------------------------- the kill on parts of the box (Lean: FWSG.PairP), ends of the parts in sixteenths of the half widths
import functools
T33 = 2 * 16 ** 8
def rgP(a, b, e): return (1, 1) if e == 0 else (a ** e, b ** e) if e % 2 else ((0 if a <= 0 <= b else min(a ** e, b ** e)), max(a ** e, b ** e))
def mulI(x, y): q = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]); return min(q), max(q)
@functools.lru_cache(maxsize=4096)
def weights(A):
    o = []
    for t in T6: r = mulI(mulI(rgP(*A[0], t[0]), rgP(*A[1], t[1])), rgP(*A[2], t[2])); f = 16 ** (8 - sum(t)); o.append((r[0] * f, r[1] * f))
    return tuple(o)
def rgw(W, d, s):   # centre and least radius of FWSG.K.rgW
    c, q = 0, T33 * s
    for (l, h), e in zip(W, d):
        if e: c += e * (l + h); q += abs(e) * (h - l)
    v = c // T33; return v, -(-(abs(c - T33 * v) + q) // T33)
class Parts:
    """T1 of a two-zero box (unknowns P or Z<k>) on parts"""
    def __init__(s, C, ci, hi, EX, J, most=64, deep=3, UNK='P'):
        s.C, s.c, s.h, s.EX, s.J, s.most, s.deep, s.UNK = C, [int(v) for v in ci], [int(v) for v in hi], EX, J, most, deep, UNK; s.js = jset(UNK, J); s.D = {j: (digs(C['cen_st'][j][0][0]), digs(C['cen_st'][j][0][1])) for j in s.js}; s.n = 0
    def balls(s, A):
        W = weights(A); Y = [Z0] * 20
        for j in s.js: a, ra = rgw(W, s.D[j][0], int(s.C['rinN'][j])); b, rb = rgw(W, s.D[j][1], int(s.C['rinN'][20 + j])); Y[j] = (a, b, max(ra, rb))
        lo = [(16 * c + h * a[0]) // 16 for c, h, a in zip(s.c, s.h, A)]; hi = [-(-(16 * c + h * a[1]) // 16) for c, h, a in zip(s.c, s.h, A)]; c2 = [(l + u) // 2 for l, u in zip(lo, hi)]; h2 = [max(c - l, u - c) for c, l, u in zip(c2, lo, hi)]; return Y, c2, h2
    def leaf(s, A):
        Y, c2, h2 = s.balls(A); E, O = EO(s.UNK, s.J, Y); w = math.isqrt(up(Y[19]) * T64) + 1; M = masses(c2, h2, s.EX); size = sum(e[2] for e in E) + sum(w * o[2] // T64 for o in O) + sum(b - a for a, b in zip(*M)) * (1 << 24) if M else 1 << 200
        if not M: return None, size
        D = disc(M, E, [2 * e[2] + (w * up(o) // T64 + 1) for e, o in zip(E, O)]); b = dict(A=A, Y=Y, E=E, O=O, S=1 << 40, r=3, c2=c2, h2=h2)
        if D: return dict(b, kind='T', w=w, D=D), size
        a = complex(Y[19][0], Y[19][1]) / 2. ** 64; t = a ** .5; dc = (int(round(t.real * 2. ** 64)), int(round(t.imag * 2. ** 64))); lo = max(abs(dc[0]), abs(dc[1]))
        if lo:
            d = (*dc, -(-(up(sub(Y[19], mul((*dc, 0), (*dc, 0)))) * T64) // lo))
            if d[2] <= lo // 2:
                P_ = [add(x, mul(d, o)) for x, o in zip(E, O)]; Q_ = [sub(x, mul(d, o)) for x, o in zip(E, O)]; D1 = disc(M, P_, [2 * u[2] for u in P_]); D2 = D1 and disc(M, Q_, [2 * u[2] for u in Q_])
                if D2: return dict(b, kind='T2', d=d, A1=P_, B1=Q_, D=D1, D2=D2), size
        return None, size
    def run(s, A=((-16, 16),) * 3):
        q, _ = s.leaf(A)
        if q: s.n += 1; return q if s.n <= s.most else None
        best = None
        for ax in range(3):
            a, b = A[ax]
            if b - a <= 32 >> s.deep: continue
            m = (a + b) // 2; z = max(s.leaf(A[:ax] + (e,) + A[ax + 1:])[1] for e in ((a, m), (m, b)))
            if best is None or z < best[0]: best = (z, ax, m)
        if best is None or s.n >= s.most: return None
        _, ax, m = best; a, b = A[ax]; l = s.run(A[:ax] + ((a, m),) + A[ax + 1:]); r = l and s.run(A[:ax] + ((m, b),) + A[ax + 1:]); return (ax, m, l, r) if r else None
def parts(C, ci, hi, EX, UNK, J, most=64):
    """dict(kind 'TP', tree, n) or None"""
    if UNK[0] == 'S': return None
    for deep, mm in ((2, most), (3, 2 * most)):
        P = Parts(C, ci, hi, EX, J, mm, deep, UNK); t = P.run()
        if t: return dict(kind='TP', tree=t, n=P.n)
    return None
# one zero (Lean: FWSG.OneP)
def value(R):
    """least value of the check with one heavy body (T1 holds below 1), also above 1: for the choice of the cuts"""
    zp = [DE.cen(R, DE.PSI[k]) for k in range(4)]; best = 99.
    for d in (3, 2, 1, 0):
        if R['ml'][d] <= 0: continue
        ud = DE.upp(zp[d]); t = 0.
        for k in range(4):
            if k == d: continue
            z = (DE.cen(R, DE.SIG[(k, d)]), zp[k], zp[d]); b = DE.lin(z, ud); e = DE.sch(z, ud, b[0] if b else None); q = [x[0] for x in (b, e) if x]
            if not q: break
            t += R['mh'][k] * min(q)
        else: best = min(best, t / (R['ml'][d] * DE.T))
    return best
class Parts1:
    """T1 of a one-zero box (unknowns P or Z<k>) on parts; ends in sixteenths of the half widths, finest part = one sixteenth"""
    def __init__(s, C, ci, hi, EX, UNK, most=64, fine=1):
        s.C, s.c, s.h, s.EX, s.UNK, s.most, s.fine, s.n = C, [int(v) for v in ci], [int(v) for v in hi], EX, UNK, most, fine, 0; s.js = range(4, 10) if UNK == 'P' else range(3, 10); s.D = {j: (digs(C['cen_st'][j][0][0]), digs(C['cen_st'][j][0][1])) for j in s.js}
    def data(s, A):
        W = weights(A); X = [Z0] * 10
        for j in s.js: a, ra = rgw(W, s.D[j][0], int(s.C['rinN'][j])); b, rb = rgw(W, s.D[j][1], int(s.C['rinN'][10 + j])); X[j] = (a, b, max(ra, rb))
        lo = [(16 * c + h * a[0]) // 16 for c, h, a in zip(s.c, s.h, A)]; hi = [-(-(16 * c + h * a[1]) // 16) for c, h, a in zip(s.c, s.h, A)]; c2 = [(l + u) // 2 for l, u in zip(lo, hi)]; h2 = [max(c - l, u - c) for c, l, u in zip(c2, lo, hi)]; return X, entries(X, s.UNK), masses(c2, h2, s.EX), c2, h2
    def val(s, A):
        X, U, M, c2, h2 = s.data(A); return 99. if not M else value(dict(ml=M[0], mh=M[1], cr=[u[0] for u in U], ci=[u[1] for u in U], r=[2 * u[2] for u in U]))
    def points(s, m=5): g = [round(-16 + 32 * i / (m - 1)) for i in range(m)]; return max(s.val(((a, a), (b, b), (c, c))) for a in g for b in g for c in g)
    def leaf(s, A):
        X, U, M, c2, h2 = s.data(A); D = M and disc(M, U, [2 * u[2] for u in U]); return D and dict(kind='T', A=A, X=X, U=U, S=1 << 40, r=3, c2=c2, h2=h2, D=D)
    def run(s, A=((-16, 16),) * 3):
        q = s.leaf(A)
        if q: s.n += 1; return q if s.n <= s.most else None
        best = None
        for ax in range(3):
            a, b = A[ax]
            if b - a <= s.fine: continue
            m = (a + b) // 2; z = max(s.val(A[:ax] + (e,) + A[ax + 1:]) for e in ((a, m), (m, b)))
            if best is None or z < best[0]: best = (z, ax, m)
        if best is None or s.n >= s.most: return None
        _, ax, m = best; a, b = A[ax]; l = s.run(A[:ax] + ((a, m),) + A[ax + 1:]); r = l and s.run(A[:ax] + ((m, b),) + A[ax + 1:]); return (ax, m, l, r) if r else None
def one_parts(C, ci, hi, EX, UNK, most=256, why=None):
    """dict(kind 'TP1', tree, n, D with the largest value) or None (why: value at the points, parts so far)"""
    if UNK[0] not in 'PZ': return None
    P = Parts1(C, ci, hi, EX, UNK, most); v = P.points(3)
    if v < 1: v = max(v, P.points(5)) if most > 8 else v
    if v >= 1:
        if why is not None: why.append((v, 0))
        return None
    t = P.run()
    if t is None:
        if why is not None: why.append((v, P.n))
        return None
    return dict(kind='TP1', tree=t, n=P.n, points=v, D=dict(value=max(q['D']['value'] for q in leaves_of(t))))
def leaves_of(t): return [t] if isinstance(t, dict) else leaves_of(t[2]) + leaves_of(t[3])
wname = lambda A: 'W' + '_'.join(('m%d' % -v if v < 0 else '%d' % v) for e in A for v in e); pA = lambda A: '(%s)' % ', '.join('(%d, %d)' % e for e in A)
def lean_w(As, ns):
    """twice the centres and radii of the ranges of the monomials over the parts used in a module"""
    L = ['namespace ' + ns]
    for A in sorted(As):
        for n, d, v in (('MA', 'wMid', [q[0] + q[1] for q in weights(A)]), ('MB', 'wRad', [q[1] - q[0] for q in weights(A)])): L += ['def %s%s : List ℤ := [%s]' % (n, wname(A), ', '.join(map(str, v))), 'theorem %s%s_ok : %s%s = FWSG.K.%s %s FWSG.Ch.ts := by decide +kernel' % (n, wname(A), n, wname(A), d, pA(A))]
    return L + ['end ' + ns, '']
STD = {(-16, 16), (-16, 0), (0, 16), (-16, -8), (-8, 0), (0, 8), (8, 16)}; std = lambda A: all(e in STD for e in A)   # these lists stand in FWSG.PrtW
z3 = lambda v: '(%s)' % ', '.join('%d' % x for x in v)
def lean_parts(q, RO, ok, name, st, ns):
    L = []; n = [0]
    def go(t):
        if isinstance(t, tuple): return '(FWSG.K.kp_cut%d (m := %d) %s %s)' % (t[0], t[1], go(t[2]), go(t[3]))
        i = n[0]; n[0] += 1; s = str(i); L.extend([bls('tY' + s, t['Y']), bls('tE' + s, t['E']), bls('tO' + s, t['O']), dat('tD' + s, t['D'])])
        w_ = wname(t['A']); nq = 'FWSG.WP' if std(t['A']) else ns; hd = 'okc loc rfl rfl FWSG.Sw.len8 ts8 (A := %s) (MA := %s.MA%s) (MB := %s.MB%s) %s.MA%s_ok %s.MB%s_ok (c\' := %s) (h\' := %s)' % (pA(t['A']), nq, w_, nq, w_, nq, w_, nq, w_, z3(t['c2']), z3(t['h2']))
        if t['kind'] == 'T': pf = '  FWSG.K.t1_part %s %s %s (Y := tY%s) (E := tE%s) (O := tO%s) (w := %d) (r := %d) (S := %d) (D := tD%s) %s' % (RO, ok, hd, s, s, s, t['w'], t['r'], t['S'], s, ' '.join([DK] * 6))
        else:
            L.extend([dat('tG' + s, t['D2']), bls('tA' + s, t['A1']), bls('tB' + s, t['B1'])]); pf = '  FWSG.K.t1_partS %s %s %s (Y := tY%s) (E := tE%s) (O := tO%s) (A1 := tA%s) (B1 := tB%s) (d := %s) (r := %d) (r\' := %d) (S := %d) (S\' := %d) (D := tD%s) (D\' := tG%s) %s' % (RO, ok, hd, s, s, s, s, s, bl(t['d']), t['r'], t['r'], t['S'], t['S'], s, s, ' '.join([DK] * 11))
        L.extend(['theorem kp%s : FWSG.K.KPt %%s T c h %s :=' % (s, pA(t['A'])), pf]); return 'kp' + s
    top = go(q['tree']); return L, 'theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.kp_all okc rfl %s)' % top
bl = lambda x: '⟨%s, %s, %d⟩' % (*['(%d)' % v if v < 0 else '%d' % v for v in x[:2]], x[2]); bls = lambda n, L: 'def %s : List FWSG.K.Bl := [%s]' % (n, ', '.join(bl(x) for x in L))
def dat(n, s): L = lambda l: '[' + ', '.join('(%d)' % x if x < 0 else '%d' % x for x in l) + ']'; return 'def %s : FFarGap1.T1Disc.Dat := { %s }' % (n, ', '.join('%s := %s' % (k, L(s[k]) if isinstance(s[k], list) else s[k]) for k in ('ml', 'mh', 'cr', 'ci', 'r', 'd', 'a', 'c', 'md', 'lo', 'up', 'v', 'ls', 'ua', 'C1', 'C2')))
DK = '(by decide +kernel)'
odd_parts = lambda q: sorted({t['A'] for t in leaves_of(q['tree']) if not std(t['A'])}) if q['kind'] == 'TP1' else []   # parts whose lists do not stand in FWSG.PrtW: lean_w in the module, namespace put for @NS@
def lean_one(q, RO, ok, name='kill', st=None):
    """data and the theorem of the kill; RO = the conversion, ok = proof of C.ok, st = statement"""
    if q['kind'] == 'TP1':
        import re
        Cn = re.search(r'FWSG\.K\.ZK (\S+) T', st).group(1); Kd = re.search(r'→ (\(?[^→]*?\)?)\.Rel x u', st).group(1).strip(); L = []; n = [0]
        def go(t):
            if isinstance(t, tuple): return '(FWSG.K.kq_cut%d (m := %d) %s %s)' % (t[0], t[1], go(t[2]), go(t[3]))
            i = str(n[0]); n[0] += 1; w_ = wname(t['A']); nq = 'FWSG.WP' if std(t['A']) else '@NS@'; L.extend([bls('tX' + i, t['X']), bls('tU' + i, t['U']), dat('tD' + i, t['D'])])
            L.extend(['theorem kq%s : FWSG.K.KP1 %s %s T c h %s :=' % (i, Kd, Cn, pA(t['A'])), "  FWSG.K.t1_part1 %s %s okc loc rfl rfl FWSG.Sw.len8 FWSG.K.ts8 (A := %s) (MA := %s.MA%s) (MB := %s.MB%s) %s.MA%s_ok %s.MB%s_ok (c' := %s) (h' := %s) (X := tX%s) (U := tU%s) (r := %d) (S := %d) (D := tD%s) %s" % (RO, ok, pA(t['A']), nq, w_, nq, w_, nq, w_, nq, w_, z3(t['c2']), z3(t['h2']), i, i, t['r'], t['S'], i, ' '.join([DK] * 6))]); return 'kq' + i
        top = go(q['tree']); return L + ['theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.kq_all okc rfl %s)' % top]
    return [bls('tX', q['X']), bls('tU', q['U']), dat('tD', q['D']), 'theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.t1_one %s %s okc loc rfl (X := tX) (U := tU) (r := %d) (S := %d) (D := tD) %s)' % (RO, ok, q['r'], q['S'], ' '.join([DK] * 5))]
def lean_two(q, RO, ok, name='kl', st=None):
    L = [bls('tY', q['Y']), bls('tE', q['E']), bls('tO', q['O']), dat('tD', q['D'])]
    if q['kind'] == 'T': return L + ['theorem %s : %s :=' % (name, st), '  FWSG.K.ka_of_t1 (FWSG.K.t1_two %s %s okc loc rfl (Y := tY) (E := tE) (O := tO) (w := %d) (r := %d) (S := %d) (D := tD) %s)' % (RO, ok, q['w'], q['r'], q['S'], ' '.join([DK] * 5))]
    return L + [dat('tD2', q['D2']), bls('tA', q['A']), bls('tB', q['B']), 'theorem %s : %s :=' % (name, st),
                '  FWSG.K.ka_of_t1 (FWSG.K.t1_twoS %s %s okc loc rfl (Y := tY) (E := tE) (O := tO) (A := tA) (B := tB) (d := %s) (r := %d) (r\' := %d) (S := %d) (S\' := %d) (D := tD) (D\' := tD2) %s)' % (RO, ok, bl(q['d']), q['r'], q['r'], q['S'], q['S'], ' '.join([DK] * 10))]
if __name__ == '__main__':   # fwb1_t1box_v1.py NP CERT.pkl.gz ..: exact pass counts of T1 on two-zero boxes, and of the forms H (floating point) or T1
    import pickle, gzip, multiprocessing as mp; sys.set_int_max_str_digits(0); NP = int(sys.argv[1])
    def job(f):
        d = pickle.load(gzip.open(f)); EX = [list(map(int, r)) for r in d['EX']]; BX = [b for b in d['boxes'] if b['kind'].lower() == 'two' and b['rc'] == 0 and b['C']]; r = [two(b['C'], b['ci'], b['hi_'], EX, d['unk'], int(b['J'])) for b in BX]
        from fwb1_killtest_v1 import kills
        h = [kills(b, d['unk'], EX)[1] > .003 for b in BX]; bad = [b['number'] for b, q, g in zip(BX, r, h) if q is None and not g]
        return os.path.basename(f), d['unk'], len(BX), sum(q is not None and q['kind'] == 'T' for q in r), sum(q is not None and q['kind'] == 'T2' for q in r), sum(q is None for q in r), 'H', sum(h), 'neither', len(bad), ' '.join(map(str, bad[:12]))
    with mp.get_context('fork').Pool(NP) as P:
        for r in P.imap(job, sys.argv[2:]): print('\t'.join(map(str, r)), flush=True)
