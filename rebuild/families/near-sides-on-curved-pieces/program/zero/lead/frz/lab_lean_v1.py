from twin_forms_v1 import M, MQ, W, XG, EN, KT, Dn
import twin_forms_v1 as T
D = XG.D; S1 = XG.SB(2 ** 30, 2 ** 30); SQ3D = 998459311558907193; HALF = XG.cst(0, D // 2, 0, 0); TWO = XG.gint(2)
ZEF = (XG.gint(1), XG.cst(0, -576460752303423488, SQ3D, 2), XG.cst(0, -576460752303423488, -SQ3D, 2))
class LF(EN.Fail):
    def __init__(s, why, rel): EN.Fail.__init__(s, why); s.rel = rel
def spread(g):
    c = abs(complex(g.a[0], g.b[0])); return (g.linL() + g.linQ() + g.r) / c if c else 50.
def cstep(n, x): return (2 * x + n // (x * x)) // 3 + 1
def icbrt(n):
    x = 1 << (XG.log2(n) // 3 + 1)
    for _ in range(8): x = cstep(n, x)
    return x
def lowre(g): return g.a[0] - g.linL() - g.linQ()
def cbF(G):
    C = XG.cst(0, icbrt(max(G.a[0], 0) * D * D), 0, 0)
    for _ in range(3): C = XG.mul(XG.add(S1, XG.mul(TWO, C), XG.mul(G, XG.inv(XG.sq(C)))), XG.THIRD)
    C = XG.GQ(0, C.a, [0] * 10, 0); E = XG.sub(S1, G, XG.cube(C)); L = lowre(C)
    if not (G.o == 0 and E.o == 0 and L > 0): raise LF('cube root', spread(G))
    return XG.GQ(0, C.a, [0] * 10, 4 * D * D * (E.U() + E.r) // (3 * L ** 2) + 1)
def posRe(g): return g.o == 0 and 0 < lowre(g) - g.r
def negRe(g): return g.o == 0 and g.a[0] + g.linL() + g.linQ() + g.r < 0
d3 = lambda m: m - m % 3
def thM(E, F):

    x = F.x; e = x.e; G = E.shN(*(z - d3(z) for z in e), x.g)
    if G.o % 3: raise LF('grade', 50.)
    m = G.o // 3; G0 = XG.GQ(0, G.a, G.b, G.r)
    if 0 < lowre(G0) - G0.r: g = cbF(G0)
    elif G0.a[0] + G0.linL() + G0.linQ() + G0.r < 0: g = XG.neg(cbF(XG.neg(G0)))
    else: raise LF('sign of theta', spread(G0))
    return M(MQ(tuple(d3(z) // 3 for z in e), XG.GQ(m, g.a, g.b, g.r)))
def isqC(a, b):
    n = XG.root(XG.nsq(a, b)); p = XG.root(max(n + a, 0) // 2 * D); q = XG.root(max(n - a, 0) // 2 * D); return XG.cst(0, p, -q if b < 0 else q, 0)
def csqF(G):
    C = isqC(G.a[0], G.b[0])
    for _ in range(3): C = XG.mul(XG.add(S1, C, XG.mul(G, XG.inv(C))), HALF)
    C = XG.GQ(0, C.a, C.b, 0); E = XG.sub(S1, G, XG.mul(C, C)); L = lowre(C)
    if not (G.o == 0 and E.o == 0 and L > 0): raise LF('square root', spread(G))
    return XG.GQ(0, C.a, C.b, (E.U() + E.r) * D // L + 1)
def okm(x, nm):
    if not XG.ok(x.x.g): raise LF(nm, spread(x.x.g))
    return x
class Lab:

    def __init__(s, E, F):
        s.E = E; s.Th = okm(thM(E, F), 'theta'); s.t2 = okm(s.Th * s.Th, 'theta^2'); s.t3 = okm(s.t2 * s.Th, 'theta^3'); s.ith = M(T.minv(s.Th.x)); s.rK = M(T.minv(s.t2.x)); s.R3 = M(KT.IQ) * M(T.minv(s.t3.x)); s.c = {}; s.tpos = posRe(s.Th.x.g)
        if not (s.tpos or negRe(s.Th.x.g)): raise LF('sign of theta', spread(s.Th.x.g))
    def root(s, k):
        if k not in s.c:
            w = (W(1) + s.t2) * (M(MQ((0, 0, 0), ZEF[k])) + s.t2)
            if any(w.x.e): raise LF('exponent of (theta alpha)^2', 50.)
            s.c[k] = csqF(w.x.g)
        return s.c[k]
    def al(s, k, pos):

        P = s.root(k); N = XG.neg(P); d = s.tpos == pos; ex = (lambda X: negRe(XG.cube(X))) if d else (lambda X: posRe(XG.cube(X))); eN = ex(N)
        if not (eN or ex(P)): raise LF('branch', 1.5)
        return M(MQ((0, 0, 0), P if eN else N)) * s.ith
    def ze(s, k): return M(MQ((0, 0, 0), ZEF[k]))
