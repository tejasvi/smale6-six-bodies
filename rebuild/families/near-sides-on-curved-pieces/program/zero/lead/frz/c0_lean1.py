import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import cmath, math, json, time
from fractions import Fraction as Fr
import c0_w16 as W16
from c0_w16 import *
import c0_trip as TP
from c0_near1 import setkf, _cb
setkf(0)
PFM = P3.M; two30 = 1 << 30; _E = W16.energy
CHX = dict(PL=((1, 0, 0), (0, 1, 0), (0, 0, 1)), R2=((1, 0, 0), (0, 3, 0), (2, 8, 1)), R1w=((1, 0, 0), (0, 3, 3), (0, 0, 8)), R2p=((1, 0, 0), (0, 1, 0), (2, 0, 1)), R1e=((1, 0, 1), (0, 1, 0), (0, 0, 2)))
def gq(a, b, r): return XG.GQ(0, a, b, r)
def lin1(v, l, h): a = [0] * 10; a[0] = (l + h) * 536870912; a[1 + v] = (h - l) * 536870912; return gq(a, [0] * 10, 0)
def cq(q): return gq([math.floor(Fr(q) * Dn)] + [0] * 9, [0] * 10, 1)
def aff(F, k, s): return XG.addE(XG.mul(F, cq(k)), cq(s))
def cz(a, b): return gq([a] + [0] * 9, [b] + [0] * 9, 0)
def comp1(g, U0, U1):
    A, m = XG.addE, XG.mul; r = A(A(A(A(cz(g.a[0], g.b[0]), m(cz(g.a[1], g.b[1]), U0)), m(cz(g.a[2], g.b[2]), U1)), m(cz(g.a[4], g.b[4]), m(U0, U0))), A(m(cz(g.a[5], g.b[5]), m(U0, U1)), m(cz(g.a[7], g.b[7]), m(U1, U1))))
    return XG.GQ(r.o, r.a, r.b, r.r + g.r)
def evS(B): c = lin1(2, B[4], B[5]); return KT.EV((B[0], B[2], B[4]), (B[1], B[3], B[5]), lin1(0, B[0], B[1]), lin1(1, B[2], B[3]), XG.mul(c, c), c)
def cover(st, e, B, bits=(6, 7, 8, 9, 10, 11)):

    E = evS(B); out = []
    for ax in (0, 1):
        c, h = st[3][ax]; c, h = Fr(c), Fr(h); lo, hi = (Fr(E.loN(*e[ax]) << 34) - c) / h, (Fr(E.hiN(*e[ax]) << 34) - c) / h
        for k in bits:
            a, b = Fr(math.floor(lo * 2 ** k), 2 ** k), Fr(math.ceil(hi * 2 ** k), 2 ** k)
            if b - a <= (hi - lo) * Fr(21, 20): break
        out.append(((a + b) / 2, (b - a) / 2))
    return (out[0][0], out[1][0], Fr(0), out[0][1], out[1][1], Fr(1))
def own1(st, e, B, r):

    chart, polys, rin, box, sd, cls = st; assert cls == 'mix2'; E = evS(B); P0, P1 = E.mon(*e[0]), E.mon(*e[1]); (c0, h0), (c1, h1) = box[0], box[1]
    U0 = aff(P0, Fr(2 ** 64) / (Fr(h0) * r[3]), -((Fr(c0) / h0 + r[0]) / r[3])); U1 = aff(P1, Fr(2 ** 64) / (Fr(h1) * r[4]), -((Fr(c1) / h1 + r[1]) / r[4])); t3 = tuple(3 * z for z in e[2]); lt, ht = E.loN(*t3), E.hiN(*t3); G = gq([(lt + ht) * 536870912] + [0] * 9, [0] * 10, (ht - lt) * 536870912)
    E0 = KT.EV((E.loN(*e[0]), E.loN(*e[1]), lt), (E.hiN(*e[0]), E.hiN(*e[1]), ht), P0, P1, XG.mul(G, G), G); Ws = [comp1(free(KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], r), (2,)), U0, U1) for j in range(6)]
    rr0 = KT.CHARTS[chart](E0, Ws)
    if rr0 is None: raise EN.Fail('ownOK')
    rl = lambda z: M(MQ(tuple(z.e[0] * e[0][q] + z.e[1] * e[1][q] + z.e[2] * t3[q] for q in range(3)), z.g)); O, U, Cd = [rl(z) for z in rr0[0]], rl(rr0[1]), rl(rr0[2]); M.E = E; one = W(1); td = M(MQ(t3, XG.gint(1)))
    it = M(KT.IQ) * td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one + it, one - it; P2 = Pl * (U * O[0]) + Mi; Cq = Cd * Mi; R = P2 * inv(Cq); own1.O = O
    x2 = O[0] * O[0]; x3 = x2 * inv(R * R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2] * iy1; d12, d13, d23 = sg(O[3] * iy1), sg(O[5] * iy1), sg(O[4] * iy1); rho2 = inv(U); rho3 = Cd * rho2
    X2D, X3D = x2 * sq(d25), x3 * sq(d35); FA, FB, FAB = one - X2D, one - X3D, X2D - X3D; Dd = cb(d25) - cb(d35); T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA)), -((d13 * sq(d35)) * inv(FB)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); iD = inv(Dd)
    R5 = ((T1A - T1B) + TAB) * iD; Jm = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD; m1 = inv(Jm); m5 = R5 * m1; m2 = rho2 * m1; m3 = rho3 * m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D)
    S4 = (((one + rho2) + rho3) + R5) * m1; Y1 = (m2 * c12) * (x2 - y2) + (m3 * c13) * (x3 - y3); Yc = ((Y1 * S4 + m1) + m2 * y2) + m3 * y3
    X = dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one - x2, o3=one - x3, x23=x2 - x3, A2=one - y2, A3=one - y3, Dy=y2 - y3, Y1=Y1, Yc=Yc, z2=-(Cd * x3), a2=inv(O[0]), a3=R * inv(O[0]), dc1=c13 - c12, dc5=-Dd)
    return X, U, O[0], Cd, td, E, rho2, rho3, R5, Jm
def okM(m): return mok(m.x)
def chkD1(st, e, B, r):

    try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own1(st, e, B, r); q = chainL(X, O0, Cd, td, E, rho2, rho3)
    except (EN.Fail, AssertionError) as x: return False, None, 9.
    return q['ok'], q['k'], q['rr']
def chainL(X, O0, Cd, td, E, rho2, rho3):

    c = TP.chain(X, O0, Cd, td, E, rho2, rho3); T = TP; k = c['k']

    D = c['D3']; return dict(ok=D is not None and mok(D.x), k=k, rr=TP.rr(D) if D is not None else 9.)

class Ex:
    def __init__(s, E): s.l, s.h = E.l, E.h; s.c = {}
    def bden(s, e): return s.l[0] ** max(-e[0], 0) * s.l[1] ** max(-e[1], 0) * s.l[2] ** max(-e[2], 0) << (30 * (max(e[0], 0) + max(e[1], 0) + max(e[2], 0)))
    def bnum(s, e): return s.h[0] ** max(e[0], 0) * s.h[1] ** max(e[1], 0) * s.h[2] ** max(e[2], 0) << (30 * (max(-e[0], 0) + max(-e[1], 0) + max(-e[2], 0)))
    def bdQ(s, e):
        k = ('b', e)
        if k not in s.c: d = s.bden(e); s.c[k] = Fr((s.bnum(e) << 60) // d + 1, 1 << 60) if d > 0 else None
        return s.c[k]
    def loR(s, e): v = s.bdQ(tuple(-z for z in e)); return Fr(0) if v is None else 1 / v
ade = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))
def reP(d, g): z = lambda a, b: d[0] * a - d[1] * b; return Fr(z(g.a[0], g.b[0]) - sum(abs(z(g.a[i], g.b[i])) for i in range(1, 10)) - (abs(d[0]) + abs(d[1])) * g.r, Dn)
def tvQ(X, lo, hi, r, q, t):

    l, e, n = t; D_ = ade(e, r, -1)
    if l >= 0:
        if q <= n:
            if lo is None: return l * X.loR(D_) if n == q else Fr(0)
            return l * lo[1] ** (n - q) * X.loR(ade(D_, lo[0], n - q))
        return l / hi[1] ** (q - n) * X.loR(ade(D_, hi[0], n - q))
    if q <= n: b = X.bdQ(ade(D_, hi[0], n - q)); return None if b is None else l * hi[1] ** (n - q) * b
    if lo is None: return None
    b = X.bdQ(ade(D_, lo[0], n - q)); return None if b is None else l / lo[1] ** (q - n) * b
def wqQ(X, lo, hi, r, q, ts):
    s = Fr(0)
    for t in ts:
        v = tvQ(X, lo, hi, r, q, t)
        if v is None: return False
        s += v
    return s > 0
def rwQ(X, lo, hi, v, wa, wb):
    g = v.x.g; b = X.bdQ(ade(v.x.e, hi[0]))
    if b is None or wa <= 0: return None
    sl = Fr(0) if lo is None else lo[1] * X.loR(ade(v.x.e, lo[0])); sh = hi[1] * b; x, y, a0, b0 = Fr(wa, Dn), Fr(wb, Dn), Fr(g.a[0], Dn), Fr(g.b[0], Dn); sm = (sl + sh) / 2
    dl = abs(x ** 3 - 3 * x * y * y - 1 - sm * a0) + abs(3 * x * x * y - y ** 3 - sm * b0) + (sh - sl) / 2 * (abs(a0) + abs(b0)) + sh * Fr(g.linL() + g.linQ() + g.r, Dn); return Fr(4, 3) * dl / x ** 2
lowA = lambda m: PFM.lowA(js(m)['g']); upA = lambda m: PFM.upA(js(m)['g'])
DI = [(round(1024 * math.cos(2 * math.pi * k / 72)), round(1024 * math.sin(2 * math.pi * k / 72))) for k in range(72)]; DN_ = [math.hypot(*d) for d in DI]
class FT:

    __slots__ = ('e', 'l', 'm', 'u')
    def __init__(s, m): g = m.x.g; s.m, s.e = m, m.x.e; a = [x / Dn for x in g.a]; b = [x / Dn for x in g.b]; r = g.r / Dn; s.l = [((d[0] * a[0] - d[1] * b[0]) - sum(abs(d[0] * x - d[1] * y) for x, y in zip(a[1:], b[1:])) - (abs(d[0]) + abs(d[1])) * r) / n for d, n in zip(DI, DN_)]; s.u = math.hypot(a[0], b[0])
class Lab1:
    def __init__(s, Z, A, L, E, T0, Th, MF):
        M.E = E; s.E, s.X, s.R = E, Ex(E), rng(E); s.Z, s.MF = Z, MF; one = W(1); s.fA = [(FT((Z['b'] * Z['b']) * Z['b']), 0), (FT(Z['V3']), 3), (FT(Z['V4']), 4)]; s.fB = [(FT(Z['T%d' % i]), i) for i in range(4)]
        uF = W(2) * inv(one + inv(L['R3'])); s.rF = A['Yr'] * uF; cc = A['r5'] * Z['cc']; s.v4 = ((one + L['rK']) * A['Wt']) * inv(cc); s.s3 = -((Z['G9'] * A['Wt']) * inv(W(9) * cc)); s.fyW = Z['fY'] * A['Wt']; s.Wt = A['Wt']; u = upA(Th); s.cap = (tuple(2 * z for z in Th.x.e), Fr(T0) * u * u)
        s.mk = [M(MQ((0, 0, 0), LL.ZEF[k])) * MF for k in range(3)]; s.t2 = [(s.mk[k] * s.Wt) * s.s3 for k in range(3)]; s.c = {}; s.err = (FT(s.rF), FT(s.fyW)); s.uE = (float(upA(s.rF)), float(upA(s.fyW))); s.ft2 = [FT(z) for z in s.t2]; g = s.v4.x.g; s.v4c = complex(g.a[0], g.b[0]) / Dn; s.v4r = (g.linL() + g.linQ() + g.r) / Dn
    def w0(s, wa, wb):
        k = (wa, wb)
        if k not in s.c:
            M.E = s.E; w = M(MQ((0, 0, 0), gq([wa] + [0] * 9, [wb] + [0] * 9, 0))); s.c[k] = (FT(s.rF * w), [FT(((s.Z['fY'] * w) + s.mk[i] * s.Z['S']) * s.Wt) for i in range(3)])
        return s.c[k]
    def fl(s, lo, hi, ts, dirs=range(72)):

        best = (-9., None); R = s.R; pre = []
        for ref, (f0, n0, x0) in enumerate(ts):
            if x0 is not None: continue
            rs = []
            for f, n, x in ts:
                q = n - n0; D_ = ade(f.e, f0.e, -1)
                if q == 0: a, b = R(D_); up, dn = b, a
                elif q > 0: up = ml(R(ade(D_, hi[0], q))[1], pw(hi[2], q)); dn = 0. if lo is None else ml(R(ade(D_, lo[0], q))[0], pw(lo[2], q))
                else: dn = ml(R(ade(D_, hi[0], q))[0], 1 / max(pw(hi[2], -q), 1e-300)) if pw(hi[2], -q) < INF else 0.; up = INF if lo is None else ml(R(ade(D_, lo[0], q))[1], 1 / max(pw(lo[2], -q), 1e-300))
                rs.append((dn, up))
            pre.append((f0, n0, rs))
        for i in dirs:
            for f0, n0, rs in pre:
                P = N_ = tot = 0.
                for (f, n, x), (dn, up) in zip(ts, rs):
                    l = f.l[i] if x is None else x
                    if l >= 0: dn = min(dn, 1e200); P += l * dn; tot += (f.u if x is None else 0.) * dn
                    elif up == INF or up != up: N_ = INF; break
                    else: N_ -= l * up
                if N_ < INF and tot > 0:
                    v = (P - N_) / tot
                    if v > best[0]: best = (v, i, f0.e, n0)
        return best
    def tA(s, lo, hi): v = s.fl(lo, hi, [(f, n, None) for f, n in s.fA]); return v[0], [v]
    def tB(s, lo, hi): v = s.fl(lo, hi, [(f, n, None) for f, n in s.fB]); return v[0], [v]
    def tF(s, lo, hi):
        e4 = s.v4.x.e; sh = ml(s.R(ade(e4, hi[0]))[1], hi[2]); sl = 0. if lo is None else min(ml(s.R(ade(e4, lo[0]))[0], lo[2]), sh)
        if not sh < 1e100: return -9., None
        sm = (sl + sh) / 2; z = 1 + sm * s.v4c; w = cmath.exp(cmath.log(z) / 3) if abs(z) > 1e-9 else 0j
        if abs(z - 1) < 1e-4: w = 1 + 0j
        wa, wb = round(w.real * 2 ** 24) << 36, round(w.imag * 2 ** 24) << 36
        if wa <= 0: return -9., None
        x, y = wa / Dn, wb / Dn; c = complex(x, y) ** 3 - 1 - sm * s.v4c; rw = 4 / 3 * (abs(c.real) + abs(c.imag) + (sh - sl) / 2 * (abs(s.v4c.real) + abs(s.v4c.imag)) + sh * s.v4r) / x ** 2
        if rw > .7: return -9., None
        r0, t1 = s.w0(wa, wb); out = []; m = 9.; f = 1.4143
        for k in range(3):
            v = s.fl(lo, hi, [(r0, 0, None), (t1[k], 1, None), (s.ft2[k], 2, None), (s.err[0], 0, -f * rw * s.uE[0]), (s.err[1], 1, -f * rw * s.uE[1])]); m = min(m, v[0]); out.append(v)
            if m <= 0: return m, None
        return m, (wa, wb, out)
    def exact(s, kd, lo, hi, v):

        lq, hq = None if lo is None else (lo[0], lo[1]), (hi[0], hi[1]); X = s.X
        if kd in 'AB':
            _, i, r, q = v[0]; d = DI[i]; ts = [(reP(d, f.m.x.g), f.e, n) for f, n in (s.fA if kd == 'A' else s.fB)]
            return dict(kd=0 if kd == 'A' else 1, hi=hq, d=[d, (0, 0), (0, 0)], r=r, q=q, wa=0, wb=0) if wqQ(X, lq, hq, r, q, ts) else None
        wa, wb, vs = v; rw = rwQ(X, lq, hq, s.v4, wa, wb)
        if rw is None: return None
        r0, t1 = s.w0(wa, wb); ds = []

        cand = [(z[2], z[3]) for z in sorted(vs, key=lambda z: z[0])]
        for r, q in cand:
            ds = []
            for k in range(3):
                got = None
                for i in [vs[k][1]] + [(vs[k][1] + j) % 72 for j in (1, 71, 2, 70, 4, 68, 7, 65, 10, 62)]:
                    d = DI[i]; n = abs(d[0]) + abs(d[1]); ts = [(reP(d, r0.m.x.g), r0.e, 0), (reP(d, t1[k].m.x.g), t1[k].e, 1), (reP(d, s.t2[k].x.g), s.t2[k].x.e, 2), (-(n * rw * upA(s.rF)), s.rF.x.e, 0), (-(n * rw * upA(s.fyW)), s.fyW.x.e, 1)]
                    if wqQ(X, lq, hq, r, q, ts): got = d; break
                if got is None: break
                ds.append(got)
            if len(ds) == 3: return dict(kd=2, hi=hq, d=ds, r=r, q=q, wa=wa, wb=wb)
        return None
    def walk(s, need=.006):
        E = s.E; h = [z / two30 for z in E.h]; l = [z / two30 for z in E.l]; pts = [[(1 - f) * a + f * b for a, b in zip(l, h)] for f in (.5, .97)] + [[(1 - f) * a + f * b for a, b, f in zip(l, h, g)] for g in ((.5, .2, .97), (.5, .97, .2))]
        def at(z, p): return (math.log(z[2]) if z[2] > 0 else -1e9) + sum(z[0][q] * math.log(max(p[q], 1e-30)) for q in range(3))
        def d3(e): return tuple(z // 3 for z in e) if all(z % 3 == 0 for z in e) else None
        u = lambda i, F: F[i][0].u; A, Bf = s.fA, s.fB; BS = []; q = lambda a, b: a / b if b > 0 else 0.
        for e, c in ((d3(ade(A[0][0].e, A[1][0].e, -1)), q(u(0, A), u(1, A)) ** (1 / 3)), (ade(Bf[0][0].e, Bf[1][0].e, -1), q(u(0, Bf), u(1, Bf))), (ade(Bf[1][0].e, Bf[2][0].e, -1), q(u(1, Bf), u(2, Bf))), (ade(A[1][0].e, A[2][0].e, -1), q(u(1, A), u(2, A))), (ade(Bf[2][0].e, Bf[3][0].e, -1), q(u(2, Bf), u(3, Bf)))):
            if e is not None and 0 < c < 1e200 and all(e != y[0] or not .7 < c / y[1] < 1.4 for y in BS): BS.append((e, c))
        BS.sort(key=lambda z: -sum(at((z[0], None, z[1]), p) for p in pts)); cap = (s.cap[0], s.cap[1], float(s.cap[1])); lo = None; wins = []; mm = 9.; T_ = (('A', s.tA), ('B', s.tB), ('F', s.tF))
        def tryw(lo, hi):
            for nm, f in T_:
                m, v = f(lo, hi)
                if m > need:
                    x = s.exact(nm, lo, hi, v)
                    if x is not None: return nm, m, x
            return None
        while True:
            g = tryw(lo, cap)
            if g: wins.append(g[2]); return True, min(mm, g[1]), wins, ''
            if len(wins) >= 24: return False, mm, wins, 'many windows'
            got = None
            for e, c in BS:
                for f in GS:
                    cf = Fr(c * f).limit_denominator(10 ** 6) if c * f > 1e-3 else Fr(max(1, round(c * f * 2 ** 80)), 2 ** 80); hi = (e, cf, float(cf)); pr = [(at(hi, p) - at(lo, p)) if lo else 9. for p in pts]
                    if max(pr) < .035 or min(pr) < -1.: break
                    got = tryw(lo, hi)
                    if got: break
                if got: break
            if not got: return False, -1., wins, 'stuck after %d windows' % len(wins)
            wins.append(got[2]); mm = min(mm, got[1]); lo = (got[2]['hi'][0], got[2]['hi'][1], float(got[2]['hi'][1]))
def muF(A, E):

    M.E = E; z = A['r5'] * A['m1']; q = z * z; f = _cb(q)
    if f is None: return None, 'exponents %s' % (q.x.e,)
    g = f.x.g; Z0 = M(MQ(f.x.e, gq(list(g.a), list(g.b), 0))); F = ((Z0 * Z0) * Z0) - q; lw = lowA(Z0)
    if lw <= 0 or F.x.e != q.x.e or any(3 * a != b for a, b in zip(f.x.e, q.x.e)): return None, 'cube root'
    return M(MQ(f.x.e, gq(list(g.a), list(g.b), math.ceil(Fr(4, 3) * upA(F) * Dn / lw ** 2) + 1))), ''
def piece1(st, e, B, r, k4=(4, 5, 6)):

    try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own1(st, e, B, r)
    except EN.Fail as x: return dict(ok=False, why='block %s' % x)
    Ow = own1.O; env = C.block2(X, rho2, rho3, R5, Jm); cands = []
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail: continue
        cands.append((max(rad(n['Q'])[0], rad(n['C0'])[0]), f, b, n, P_))
    if not cands: return dict(ok=False, why='no network')
    cands.sort(key=lambda z: z[0]); ph = Fr(E.hiN(*e[0]), two30); en = (None, '')
    for m in k4:
        T0 = Fr(max(1, math.ceil(float(ph) * m * 256)), 256); en = _E((E), Ow, U, Cd, td, st[4], st[5], [T0], None); M.E = E
        if en[0] == 'H': break
    if en[0] != 'H': return dict(ok=False, why='energy ' + str(en[1]) if en[0] is None else 'sign', sgn=en[0] == 'S')
    why = ''
    for _, f, b, n, P_ in cands[:2]:
        A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; M.E = E
        try: LB = LL.Lab(E, td)
        except EN.Fail as x: return dict(ok=False, why='theta')
        MF, w = muF(A, E)
        if MF is None: return dict(ok=False, why=w)
        lits = {}; mg = 9.; (sb, sc), = chs; ok = True
        for zi in range(3):
            for pos in (True, False):
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); la = Lab1(Z, A, L, E, T0, LB.Th, MF)
                except EN.Fail as x: ok = False; why = 'inverse %s' % x; break
                g, m, ws, t = la.walk()
                if not g: ok = False; why = 'z%d%s %s' % (zi, '+' if pos else '-', t); break
                lits[zi, pos] = ws; mg = min(mg, m)
            if not ok: break
        if ok: return dict(ok=True, fb=f + b, T0=T0, en=en[2], MF=MF, lits=lits, marg=mg, nw=sum(len(v) for v in lits.values()), why='')
    return dict(ok=False, why=why)
