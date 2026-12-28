"""short_twin.py (maker02, 2026-12-23): float twin of R0SC.BoxLeafV1.boxS for one box of a tube: chooses the exponents of every register (least variation), records the conversions as table monomials, and runs the leaf test.
Bases: 0 = r, 1 = 1 (unused), 2 = X1 = y_i r^a, 3 = X2 = y_j r^b.  result: dict(ok, stage, data for the emitter)."""
import os, sys, json, math
os.environ.setdefault('TMDEG', '5'); F_ = __import__('os').environ['H84'] + '/fc/'; sys.path[:0] = [F_ + 'py', F_ + 'ext/pk2fast', F_ + 'ext']
from tm_v2 import TM, Bad, l1, one, lin, HALF, DEG, MON, IX, N, np, comb
from fractions import Fraction as Q
PR = {pv: json.load(open(F_ + 'prog/%s.json' % n)) for pv, n in ((False, 'short2'), (True, 'short2p'))}
BASE = {'G1': (3, 1), 'G2': (4, 1), 'G3p': (5, 2), 'G3m': (5, 2), 'G4': (1, 5), 'G5': (2, 5)}      # chart unknowns y_i, y_j
FRAME = {'G1': (0, 0, -1, 0, -1), 'G2': (0, 0, 0, -1, -1), 'G4': (3, 0, 3, 0, 2), 'G5': (0, 3, 0, 3, 2)}      # powers of r of e, f, u, v, w (unknowns y1 .. y5)
W3 = np.exp(2j * np.pi / 3); Z4 = (0, 0, 0, 0)
def ratio(v): a = abs(v.c[0]); return (l1(v.c[1:]) + v.r) / a if a > 0 else 1e300
def root(x, n, z0):
    y = one(z0)
    for _ in range(6):
        y2 = y
        for _ in range(n - 2): y2 = y2 * y
        y = TM((y - (y2 * y - x) * TM((y2.scale(n)).c).inv()).c)
    y2 = y
    for _ in range(n - 2): y2 = y2 * y
    d = (y2 * y - x).norm(); return y, d
class Run:
    def __init__(s, B, free): s.PW = [{0: one(1.), 1: b} for b in B]; s.free = free; s.mono = set(); s.cost = 0
    def pw(s, i, n):
        P = s.PW[i]
        if n not in P: P[n] = P[1].inv() if n == -1 else s.pw(i, n + 1) * s.pw(i, -1) if n < 0 else s.pw(i, n - 1) * P[1]
        return P[n]
    def mon(s, d):
        v = None
        for i in range(4):
            if d[i]: q = s.pw(i, d[i]); v = q if v is None else v * q
        return v
    def conv(s, x, d):
        """number (e, tm) with the monomial d multiplied into the model"""
        if d == Z4: return x
        s.cost += 1; return (tuple(a - b for a, b in zip(x[0], d)), x[1] * s.mon(d))
    def best(s, x, lim):
        w = ratio(x[1]); q = x
        if w < lim: return Z4
        for _ in range(16):
            imp = None
            for i in (0, 2, 3):
                for d in (1, -1):
                    if i == 0 and not s.free and d < 0: continue
                    if i == 0 and not s.free: continue
                    y = s.conv(q, tuple(d if j == i else 0 for j in range(4))); w2 = ratio(y[1])
                    if w2 < w - 1e-3 and (imp is None or w2 < imp[0]): imp = (w2, y)
            if imp is None: break
            w, q = imp
        return tuple(a - b for a, b in zip(x[0], q[0]))
def run_steps(R, steps, regs, ann, pen=.01):
    for op in steps:
        k = op[0]; a = (Z4, Z4, Z4)
        if k in ('add', 'sub', 'cadd'):
            if k == 'cadd': x = regs[op[4]]; y = (Z4, one(complex(op[1], op[2]) / op[3]))
            else: x, y = regs[op[1]], regs[op[2]]
            if x[0] == y[0]: z = (x[0], x[1] + y[1] if k != 'sub' else x[1] - y[1])
            else:
                lo0 = min(x[0][0], y[0][0]); cand = {x[0], y[0]} if R.free else {(lo0,) + x[0][1:], (lo0,) + y[0][1:]}; B_ = None
                for e in sorted(cand):
                    dx, dy = tuple(p - q for p, q in zip(x[0], e)), tuple(p - q for p, q in zip(y[0], e)); u, v = R.conv(x, dx), R.conv(y, dy); z = u[1] + v[1] if k != 'sub' else u[1] - v[1]; w = ratio(z) + pen * sum(abs(t) for t in e[2:])
                    if B_ is None or w < B_[0]: B_ = (w, (e, z), (dx, dy, Z4))
                z, a = B_[1], B_[2]
        elif k == 'mul': x, y = regs[op[1]], regs[op[2]]; z = (tuple(p + q for p, q in zip(x[0], y[0])), x[1] * y[1])
        elif k == 'neg': x = regs[op[1]]; z = (x[0], -x[1])
        elif k == 'smul': x = regs[op[4]]; z = (x[0], x[1].scale(complex(op[1], op[2]) / op[3]))
        elif k == 'inv': x = regs[op[1]]; d = R.best(x, .35); y = R.conv(x, d); z = (tuple(-t for t in y[0]), y[1].inv()); a = (d, Z4, Z4)
        regs.append(z); ann.append(a)
def tmlog(v):
    a = v.c[0]; g = TM((v.c / a).copy(), v.r / abs(a)); g.c[0] = 0.; q = g.norm()
    if not q < .98: return None
    h = one(1 / 5.)
    for n in (4, 3, 2, 1): h = h * g + one((1. if n % 2 else -1.) / n)
    h = h * g; h.r += q ** 6 / (6 * (1 - q)); return h
class Fac:
    """logarithmic data of the factors; products"""
    def __init__(s, F, B, rr): s.e = [x[0] for x in F] + [Z4, Z4]; M = [x[1] for x in F] + [B[2], B[3]]; s.L = [tmlog(m) for m in M]; s.c = [m.c[0] for m in M]; s.n = len(F); s.rr = rr
    def prod(s, L):
        w = np.zeros(len(s.L))
        for i, m in L: w[i] += m
        for q in (2, 3): w[s.n + q - 2] = sum(w[i] * s.e[i][q] for i in range(s.n))
        c = np.zeros(N, complex); r = 0.; lg = ar = 0.
        for i in range(len(w)):
            if w[i]:
                if s.L[i] is None: return None
                c += w[i] * s.L[i].c; r += abs(w[i]) * s.L[i].r; lg += w[i] * math.log(abs(s.c[i])); ar += w[i] * math.atan2(s.c[i].imag, s.c[i].real)
        er = sum(w[i] * s.e[i][0] for i in range(s.n)); up = lg + float(np.abs(c.real).sum()) + r; up += er * math.log(s.rr[1] if er > 0 else max(s.rr[0], 1e-300)) if er else 0.; return up, ar, float(np.abs(c.imag).sum()) + r
wrap = lambda x: (x + np.pi) % (2 * np.pi) - np.pi
def notpos(p, m=1.03): return p is not None and (abs(math.sin(p[1])) > m * p[2] and abs(wrap(p[1])) > m * p[2] or (abs(wrap(p[1])) > np.pi / 2 and p[2] * m <= 1.))
def notreal(p, m=1.03): return p is not None and p[2] < 1. and p[2] * m < abs(math.sin(p[1])) * (1 - p[2] ** 2 / 2)
def sector(p, m=1.03): return p is not None and 2 * p[2] * m <= 1.7319 * math.cos(p[1]) + abs(math.sin(p[1]))
Lmu = [(2, 1), (0, -1)]
Lw1 = lambda W, g, h: [(3, 2), (1, 2), (4, -1), (5, -1), (6, 1), (7, 1), (8, 1), (9, 1), (h, -1), (W, -1), (12, 1), (g, 1), (11, 2), (2, -2)]
Lw2 = lambda W, g, h: [(2, 4), (1, 2), (4, -3), (5, -3), (6, 3), (7, 3), (8, 3), (9, 3), (10, 6), (h, -3), (W, -3), (12, 3), (g, 3), (11, 6)]
Lb = lambda W: [(4, 3), (5, 3), (6, -3), (7, -3), (8, -3), (9, -3), (10, -6), (W, 3), (12, -6), (11, -6), (1, -2), (2, -4)]
Lp = lambda W: [(3, 1), (10, 3), (1, 2), (2, 1), (4, -2), (5, -2), (6, 2), (7, 2), (8, 2), (9, 2), (W, -2), (12, 4), (11, 4)]
def tests(F):
    """open labels"""
    o = []; lt = lambda p, x: p is not None and p[0] < math.log(x) - .15
    for W, g, h in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22)):
        if not (lt(F.prod(Lw1(W, g, h)), 1 / 384.) and lt(F.prod(Lw2(W, g, h)), 1 / 216.)): o.append(W)
    for W in (13, 14):
        if not notreal(F.prod(Lb(W))):
            p = F.prod(Lp(W))
            if not (notreal(p) and sector(p)): o.append(W)
    return o
def box(fam, sec, c, h, X, rad):
    """X: 6 x N polynomial coefficients on the box, rad: radii"""
    pv = fam == 'G3p'; P = PR[pv]; free = c[1] - h[1] > .25 * h[1]; Y = [TM(X[i].copy(), rad[i]) for i in range(6)]; r_ = lin(c[1], h[1], 1); R1 = Run([r_, one(1.), one(1.), one(1.)], free); al = []
    b = BASE[fam]
    for i in b:                                                          # X = y_i r^a with the least variation
        x = (Z4, Y[i]); d = R1.best(x, .03) if free else Z4; al.append(d[0])
    Xb = [R1.conv((Z4, Y[i]), (a, 0, 0, 0))[1] for i, a in zip(b, al)]; R = Run([r_, one(1.), Xb[0], Xb[1]], free); R.PW[0] = R1.PW[0]
    p = lin(c[0], h[0], 0); k = lin(c[2], h[2], 2); uu, vv = {'A': (one(1.), k), 'B': (k, one(1.)), 'C': (one(-1.), k)}[sec]; t = one(1.) - r_ * r_ * vv; s, ds = root(t, 3, abs(t.c[0]) ** (1 / 3.)); s.r = 2 * ds; s2 = s * s; is2 = TM(s2.c, s2.r).inv(); A2 = []
    for z in (W3, W3.conjugate()): x = (one(1.) + s2) * (one(1.) + s2.scale(z)) * is2; q, dq = root(x, 2, np.sqrt(x.c[0])); q.r = 2 * dq; A2.append(q)
    def unk(i, f):
        """register of y_i * r^f"""
        if i in b: q = b.index(i); e = [f - al[q], 0, 0, 0]; e[2 + q] = 1; return (tuple(e), one(1.))
        return ((f, 0, 0, 0), Y[i])
    if fam in ('G3p', 'G3m'): raise Bad('G3 prelude not here')
    fr = FRAME[fam]; regs = [(Z4, p), ((1, 0, 0, 0), one(1.)), (Z4, uu), (Z4, vv), (Z4, Y[0])] + [unk(i + 1, fr[i]) for i in range(5)] + [(Z4, s), (Z4, A2[0]), (Z4, A2[1]), (Z4, one(W3)), (Z4, one(W3.conjugate()))]; ic = [Z4] * len(regs)
    for j in range(5, 10):                                                # partner unknowns as multiples of the bases
        if regs[j][1].c[0] != 0 and ratio(regs[j][1]) > .05 and free: ic[j] = R.best(regs[j], .05); regs[j] = R.conv(regs[j], ic[j])
    R0 = list(regs); n0, n1 = P['n0'], P['n1']; ann = []; rr = (max(c[1] - h[1], 0.), c[1] + h[1]); run_steps(R, P['steps'][n0:n0 + n1], regs, ann); O = P['outs']
    def fac(L): f = [(j, R.best(regs[j], .12)) for j in L]; return f, Fac([R.conv(regs[j], d) for j, d in f], [r_, None, Xb[0], Xb[1]], rr)
    f1, F1 = fac([O[0], O[2]]); D = dict(fam=fam, sec=sec, c=c, h=h, al=al, ic=ic, free=free)
    if notpos(F1.prod([(1, 1), (0, -1)])): return dict(D, ok=True, stage=1, ann=ann, f1=f1, f2=f1[:1] + [f1[0]] + f1[1:], cost=R.cost, R=R, regs=regs, open=[])
    run_steps(R, P['steps'][n0 + n1:], regs, ann); f2, F2 = fac(O); op = tests(F2); return dict(D, ok=not op, stage=2, ann=ann, f1=f1, f2=f2, cost=R.cost, R=R, regs=regs, open=op)
