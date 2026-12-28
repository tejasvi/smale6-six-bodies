import cmath, math
from fractions import Fraction as Fr
PI = math.pi
def arc_numbers(p, q, m, ap=0., aq=0., am=0., den=100000):

    mu = cmath.phase(m)
    for j in range(3):
        ro = mu / 3 + 2 * PI * j / 3; f = [(cmath.phase(z) - ro) % (2 * PI) for z in (p, q)]
        if max(f) < 2 * PI / 3:
            g1, g2 = min(f[0] - ap, f[1] - aq), min(2 * PI / 3 - f[0] - ap, 2 * PI / 3 - f[1] - aq); lo = am / 1.5
            if min(g1, g2) <= lo: return None
            e1, e2 = min((g1 + lo) / 2, .3), min((g2 + lo) / 2, .3); d = lambda a: (round(den * math.cos(a)), round(den * math.sin(a)))
            return dict(g1=d(ro + e1), g0=d(ro + PI / 3), g2=d(ro + 2 * PI / 3 - e2), h1=d(-1.5 * e1), h2=d(-PI + 1.5 * e2), room=(g1 - lo, g2 - lo))
    return None

sqm = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0], p[2] * q[2] - p[3] * q[3], p[2] * q[3] + p[3] * q[2]); sqc = lambda p: (p[0], -p[1], p[2], p[3]); sqn = lambda s, p: (-p[0], -p[1], p[2], p[3]) if s else p
gm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]); gc = lambda a: (a[0], -a[1])
tIm = lambda p, w: p[3] * abs(w[0] * p[0] - w[1] * p[1]) < p[2] * (w[0] * p[1] + w[1] * p[0])
t4 = lambda n, h, g, g_: tIm(n, gm(h, gm(g, gm(g, g)))) and tIm(n, gm(h, gm(gm(g, g), g_))) and tIm(n, gm(h, gm(g, gm(g_, g_)))) and tIm(n, gm(h, gm(g_, gm(g_, g_))))
def okArc(P, Q, M, n):
    g1, g0, g2, h1, h2 = (tuple(Fr(v) for v in n[k]) for k in ('g1', 'g0', 'g2', 'h1', 'h2'))
    return gm(gc(g1), g0)[1] > 0 and gm(gc(g0), g2)[1] > 0 and h1[1] <= 0 and h2[1] <= 0 and t4(sqc(M), h1, g1, g0) and t4(sqc(M), h2, g0, g2) and tIm(P, gc(g1)) and tIm(sqc(P), g2) and tIm(Q, gc(g1)) and tIm(sqc(Q), g2)
def prS(L):
    r = (Fr(1), Fr(0), Fr(1), Fr(0))
    for p in reversed(L): r = sqm(p, r)
    return r
def prOk(L): return all(sqm(L[i], prS(L[i + 1:]))[2] > 0 for i in range(len(L)))
okSec = lambda d, s: d[0] ** 2 + d[1] ** 2 > 0 and s >= 0 and d[2] ** 2 * (1 + s * s) <= s * s * (d[0] ** 2 + d[1] ** 2)
dadd = lambda a, b: (a[0] + b[0], a[1] + b[1], a[2] + b[2]); dsub = lambda a, b: (a[0] - b[0], a[1] - b[1], a[2] + b[2]); drl = lambda l, u: ((l + u) / 2, Fr(0), (u - l) / 2); dsg = lambda s, d: (-d[0], -d[1], d[2]) if s else d
dmul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0], (abs(a[0]) + abs(a[1])) * b[2] + (abs(b[0]) + abs(b[1])) * a[2] + a[2] * b[2])
S3 = Fr(7800463371553962, 9007199254740992); DZE = ((Fr(1), Fr(0), Fr(0)), (Fr(-1, 2), S3, Fr(1, 2 ** 52)), (Fr(-1, 2), -S3, Fr(1, 2 ** 52)))
MM = Fr(7071, 10000); mmd = lambda d: max(abs(d[0]), abs(d[1]), (abs(d[0]) + abs(d[1])) * MM); okS = lambda d: 0 <= d[2] < mmd(d); slo = lambda d: d[2] / (mmd(d) - d[2])
def discs(D, T, R, sg, neg, k, b):
    t1, t2, h1, h2, q1, q2 = T; qq = drl(q1, q2); GG = dmul(dadd((Fr(1), Fr(0), Fr(0)), qq), dadd(qq, DZE[k])); zz = dsub(dmul(qq, qq), DZE[k]); A0 = dsg(b, R[k]); T3 = dsg(sg, drl(t1, t2)); gg = dsub(dmul(GG, A0), T3)
    TT = dsg(sg != neg, drl(t1 * h1, t2 * h2)); BB = dsub(dmul(D[13], gg), dmul(TT, D[14])); S4 = dadd(dmul(dsg(neg, drl(h1, h2)), D[17]), D[6]); return zz, BB, GG, S4
def sectors(D, T, R, sg, neg, k, b):
    zz, BB, GG, S4 = discs(D, T, R, sg, neg, k, b); sD = lambda d: (d[0], d[1], Fr(1), slo(d))
    W = [sD(zz), sD(BB), sD(D[5]), sD(D[1]), sqc(sD(GG)), sqc(sD(D[3])), sqc(sD(D[2])), sqc(sD(D[4])), sqc(sD(D[4])), sqc(sD(S4))]
    return [sqn(neg, sD(D[19])), sqc(sD(S4))], W, [prS(W), prS(W), sqc(sD(D[0]))], [sD(S4), sD(S4), sD(D[0])], (zz, BB, GG, S4)
def okXF(D, T, R, sg, neg, n):

    if not all(okS(D[i]) for i in (5, 1, 3, 2, 4, 0, 19)): return False, None
    for k in range(3):
        for b in (False, True):
            ds = discs(D, T, R, sg, neg, k, b)
            if not all(okS(d) for d in ds): return False, (k, b)
            P, W, Q, M, _ = sectors(D, T, R, sg, neg, k, b)
            if not (prOk(P) and prOk(M) and prOk(W) and prOk(Q) and okArc(prS(P), prS(Q), prS(M), n[k, b])): return False, (k, b)
    return True, None
def fill(D, T, R, sg, neg):

    o = {}
    if not all(okS(D[i]) for i in (5, 1, 3, 2, 4, 0, 19)): return None, (0, False)
    for k in range(3):
        for b in (False, True):
            if not all(okS(d) for d in discs(D, T, R, sg, neg, k, b)): return None, (k, b)
            P, W, Q, M, _ = sectors(D, T, R, sg, neg, k, b); sc = lambda z: z / max(abs(z), 1e-300); c = lambda L: sc(complex(*[float(v / max(abs(prS(L)[0]), abs(prS(L)[1]))) for v in prS(L)[:2]])); h = lambda L: math.atan2(float(prS(L)[3]), float(prS(L)[2])); o[k, b] = arc_numbers(c(P), c(Q), c(M), h(P), h(Q), h(M))
            if o[k, b] is None: return None, (k, b)
    ok, w = okXF(D, T, R, sg, neg, o); return (o, None) if ok else (None, w)
def lean(n):
    g = lambda v: '⟨%d, %d⟩' % tuple(v); a = lambda r: '⟨%s⟩' % ', '.join(g(r[k]) for k in ('g1', 'g0', 'g2', 'h1', 'h2')); return '{ %s }' % ', '.join('r%d%d := %s' % (k, b, a(n[k, bool(b)])) for k in range(3) for b in (0, 1))
