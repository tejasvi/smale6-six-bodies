import sys, os, math, time, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import diagkit_v6 as D6, diagkit_v2 as D2
from diagkit_v5 import cub, fin
isq, cdiv = math.isqrt, D2.cdiv
G = D6.setup(64, 6); TK, mp, C = D6.TK, D6.mp, D6.C; P = 64; T = 1 << P; Kb, Kd = 3, int(os.environ.get("XYD_KD", "2"))
UNIT = 1 << 32; END2 = os.environ.get("XYD_END2", "0") == "1"
def rP(x, u=UNIT): return cdiv(x, u) * u
def rM(x, u=UNIT): return (x // u) * u
def rco(p, u=UNIT):
    a, b = p[0] - p[1], p[2] - p[3]; a, b = ((v + u // 2) // u * u for v in (a, b)); return (max(a, 0), max(-a, 0), max(b, 0), max(-b, 0))
def rtk(f): return ([[rco(p) for p in A] for A in f[0]], [rco(p) for p in f[1]], 0)
def cv(p): return complex(C.ptv(p))

def pt_of(q): n = q * T; assert n.denominator == 1; n = int(n); return (max(n, 0), max(-n, 0), 0, 0)
class Boxes:
    def __init__(s): s.D, s.W = {}, {}; s.used = {}
    def inv(s, D, f): c = rtk(G.make_inv_cand(Kb, D, f)); return c, G.cert_inv(Kb, D, f, c)
    def raw(s, box):
        x, y, hx = box; r = T >> hx; D = (r, r, []); o = C.Ops(Kb, D); mul, sq, cu = o.mul, o.sq, o.cu; one = C.cst(1); X = C.add(TK.tk_ofPt(pt_of(x)), G.tk_varX()); Y = C.add(TK.tk_ofPt(pt_of(y)), G.tk_varY()); x3, y3 = cu(X), cu(Y)
        cd, iD = s.inv(D, C.sub(y3, x3))
        if iD is None: return None
        m2 = mul(mul(C.neg(X), C.add(one, y3)), iD); m3 = mul(mul(Y, C.add(one, x3)), iD); cS, iS = s.inv(D, C.add(C.add(one, m2), m3))
        if iS is None: return None
        return dict(D=D, a2=X, a3=Y, A2=C.neg(sq(X)), A3=C.neg(sq(Y)), w1=iS, w2=mul(m2, iS), w3=mul(m3, iS), mu2=m2, mu3=m3), cd, cS
    def drop(s, b): return {k: (G.drop_order(Kd, b["D"], v) if k != "D" else v) for k, v in b.items()}
    def getD(s, box, sw):
        if (box, sw) not in s.D:
            q = s.raw(box); s.D[(box, sw)] = None if q is None else (s.drop(D2.swap(q[0]) if sw else q[0]), dict(cd=q[1], cS=q[2]))
        return s.D[(box, sw)]
    def getW(s, box, sw):
        if (box, sw) not in s.W:
            q = s.raw(box); r = None
            if q is not None:
                b = dict(D2.swap(q[0]) if sw else q[0]); D = b["D"]; o = C.Ops(Kb, D); mul, cu = o.mul, o.cu; a33, a23 = cu(b["a3"]), cu(b["a2"]); cX, iX = s.inv(D, b["a2"]); cG, iG = s.inv(D, C.add(C.cst(1), a33))
                if iX is not None and iG is not None: kh = mul(b["a3"], iX); b.update(kap=kh, k3=cu(kh), g=mul(C.sub(a33, a23), iG)); r = (s.drop(b), dict(cd=q[1], cS=q[2], cX=cX, cG=cG))
            s.W[(box, sw)] = r
        return s.W[(box, sw)]

def kill(n, u):
    t = T; N = type("N", (), n); up, dn = (lambda x: rP(x, u)), (lambda x: rM(x, u)); l12, l13 = dn(N.L12), dn(N.L13); U2 = up(cub(t, l12)) if l12 > 0 else None; U3 = up(cub(t, l13)) if l13 > 0 else None
    zL = dn(isq(t ** 5 // N.u23 ** 3)) if N.u23 > 0 else 0; sl = dn(N.LS); w1l = dn(N.Lw1)
    if U2 and U3 and sl > 0:
        su = N.uv * (N.ua3 * N.uS * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t); ml = dn(N.Lm)
        if zL > 0 and ml > 0 and su < sl * zL * ml * t * t: return ("C", [U2, l12, U3, l13, zL, sl, ml])
        SB = up(cdiv(su, t ** 4)); k1 = up(isq(cdiv(SB ** 2 * N.ue ** 3 * N.un, sl ** 2 * t * t)) + 1); A2l = dn(N.LA2)
        if k1 < A2l and N.ue > 0:
            cn = up(cdiv(N.uA3 * t, A2l - k1)); zc = dn(isq(t ** 5 // cn ** 3)); M = N.uv ** 3 * (N.g2 * U2 + N.g3 * U3); Pl = dn(N.LP); R = Pl * zc * t ** 5
            if N.ue ** 2 * M < R and w1l > 0:
                d0 = dn(w1l * (R - N.ue ** 2 * M) // (N.uA2 * N.uA3 * N.uc3 * N.ue ** 2 * t * t + 1)); a = up(cdiv(N.fa * U2 + N.fb * U3, t)); Cb = up(cdiv(N.uC1 * t * t, sl ** 2))
                if fin(t, a, t, Cb, d0): return ("N", [U2, l12, U3, l13, SB, k1, cn, zc, a, Cb, d0, sl, w1l, A2l, Pl])
    dl, vl = dn(N.LD), dn(N.Lv)
    if zL > 0 and dl > 0 and vl > 0 and sl > 0 and w1l > 0:
        r = up(cdiv(N.um * t, dl)); Cb = up(cdiv(N.uC1 * t * t, sl ** 2)); a2l, a3l = dn(N.La2), dn(N.La3); q2l, q1l = dn(N.Lq2), dn(N.Lq1)
        if U2 and q2l > 0 and a2l > 0:
            bb = up(t + cdiv(N.m3p * r * N.uc3, vl * t)); M = N.um * N.uv ** 2 + N.uA32 * N.uq1 * t; a = up(cdiv(U2 * (N.fa * a2l * q2l * t * t + N.w3p * N.uS * M), a2l * q2l * t ** 3)); Bk = a3l ** 3 * zL - N.uv ** 3 * U2
            if Bk > 0:
                d0 = dn(w1l * sl * dl * Bk // max(1, N.ua2 * N.uq2 * N.uc3 * t ** 3))
                if fin(t, a, bb, Cb, d0): return ("A", [U2, l12, zL, r, a, bb, Cb, d0, sl, vl, dl, q2l, w1l, a2l, a3l])
        if U3 and q1l > 0 and a3l > 0:
            bb = up(t + cdiv(N.m2p * r * N.uc3, vl * t)); M = N.uA22 * N.uq2 * N.uS ** 2 + N.um * N.uv ** 2 * t; a = up(cdiv(U3 * (N.fb * a3l * q1l * t * t + N.w2p * M), a3l * q1l * t ** 3)); Bk = sl ** 3 * a2l ** 3 * zL - N.uv ** 3 * U3 * t ** 3
            if Bk > 0:
                d0 = dn(w1l * dl * Bk // max(1, N.ua3 * N.uq1 * N.uc3 * t ** 5))
                if fin(t, a, bb, Cb, d0): return ("B", [U3, l13, zL, r, a, bb, Cb, d0, sl, vl, dl, q1l, w1l, a2l, a3l])
    return None
def kill2(n):
    k = kill(n, UNIT)
    if k: return ("s",) + k
    k = kill(n, 1); return ("r",) + k if k else None

EX = os.environ.get("XYD_EX", "0") == "1"
PH = os.environ.get("XYD_PH", "0") == "1"
def killH(c, n, u):
    t = T; N = type("N", (), n); up, dn_ = (lambda x: rP(x, u)), (lambda x: rM(x, u)); l12, l13, sl = dn_(N.L12), dn_(N.L13), dn_(N.LS)
    if min(l12, l13, sl) <= 0: return None
    if not hasattr(c, "lw23"): c.lw23 = (c.lo(c.b["w2"]), c.lo(c.b["w3"]))
    U2, U3 = up(cub(t, l12)), up(cub(t, l13)); w1l, w2l, w3l = dn_(N.Lw1), dn_(c.lw23[0]), dn_(c.lw23[1]); W = dn_((w1l * w2l + w1l * w3l + w2l * w3l) // t); a = up(cdiv(N.fa * U2 + N.fb * U3, t)); Cb = up(cdiv(N.uC1 * t * t, sl * sl)); C3 = Cb ** 3
    ok = C3 * a * a < W ** 3 * t * t and C3 * (9 * a * a + 2 * a * t) <= 27 * W * W * t ** 3 and C3 * (18 * a + t) <= (243 * W * t + 72 * W * W) * t * t and 9 * C3 <= 729 * t ** 3 + 1296 * W * t * t
    return ("H", [U2, l12, U3, l13, a, Cb, sl, w1l, w2l, w3l, W]) if ok else None
def killC(n, u):
    t = T; N = type("N", (), n); up, dn_ = (lambda x: rP(x, u)), (lambda x: rM(x, u)); l12, l13, sl, ml = dn_(N.L12), dn_(N.L13), dn_(N.LS), dn_(N.Lm); zL = dn_(isq(t ** 5 // N.u23 ** 3)) if N.u23 > 0 else 0
    if min(l12, l13, sl, ml, zL) <= 0: return None
    U2, U3 = up(cub(t, l12)), up(cub(t, l13)); return ("C", [U2, l12, U3, l13, zL, sl, ml]) if N.uv * (N.ua3 * N.uS * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t) < sl * zL * ml * t * t else None
def kill3(c, j):
    n = c.nums(j)
    if PH:
        for f in (lambda u: killC(n, u), lambda u: killH(c, n, u)):
            for u in (UNIT, 1):
                k = f(u)
                if k: return ("s" if u == UNIT else "r",) + k
    k = kill2(n)
    if k is None and PH: k = c.phase2(j, n)
    return k
def phase(c, n, form, sT, dn, q2, q1, c3, t23, u):
    t = T; N = type("N", (), n); up, dn_ = (lambda x: rP(x, u)), (lambda x: rM(x, u)); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu
    if N.u23 <= 0: return None
    zL = dn_(isq(t ** 5 // N.u23 ** 3)); l = dn_(N.L12 if form == 1 else N.L13); al = dn_(N.La3 if form == 1 else N.La2); sl = dn_(N.LS)
    if min(zL, l, al, sl) <= 0: return None
    U = up(cub(t, l)); den = al ** 3 * zL if form == 1 else sl ** 3 * al ** 3 * zL
    dlt = up(cdiv(N.uv ** 3 * U * t, den) if form == 1 else cdiv(N.uv ** 3 * U * t ** 4, den)); e1 = up(cdiv(2 * dlt * t + dlt * dlt, t))
    if 2 * e1 > t: return None
    if form == 1: nT, mT = sq(mul(sT, dn)), mul(sq(mul(q2, c3)), cu(t23))
    else: nT, mT = sq(mul(cu(sT), dn)), mul(sq(mul(q1, c3)), cu(t23))
    bN, bM = TK.tk_toCB(P, c.D, nT), TK.tk_toCB(P, c.D, mT); uN, uM = C.cb_up(bN), C.cb_up(bM); a, b, a2, b2 = bN[0] - bN[1], bN[2] - bN[3], bM[0] - bM[1], bM[2] - bM[3]; im, re = b * a2 - a * b2, a * a2 + b * b2; er = bN[4] * uM + uN * bM[4]
    return ("P%d" % form, [U, l, zL, sl, al, dlt, e1]) if (abs(im) * t > er * t + e1 * uN * uM or re + er < 0) else None
def eqsq(c, n, form, sT, vT, m, q1, q2, t12, t13, t23, a2, a3, u):
    t = T; N = type("N", (), n); up, dn_ = (lambda x: rP(x, u)), (lambda x: rM(x, u)); mul, sq, cu = c.o.mul, c.o.sq, c.o.cu

    if form == 3: l = dn_(N.L12); tu = up(c.up(t13)); num = N.ua3 * N.uS * N.uq1; al, ql = dn_(N.La2), dn_(N.Lq2)
    else: l = dn_(N.L13); tu = up(c.up(t12)); num = N.ua2 * N.uq2 * t; al, ql = dn_(N.La3), dn_(N.Lq1)
    sl = dn_(N.LS) if form == 2 else t
    if min(l, tu, al, ql, sl) <= 0: return None
    U = up(cub(t, l)); Wl = dn_(isq(t ** 5 // tu ** 3))
    if Wl <= 0: return None
    dlt = up(cdiv(num * U * t, al * ql * sl * Wl)); e1 = up(cdiv(2 * dlt * t + dlt * dlt, t))
    if e1 > 4 * t: return None
    if form == 3: x1 = mul(sq(mul(sT, m)), cu(t13)); x3 = mul(sq(mul(mul(a2, vT), q2)), cu(t23))
    else: x1 = mul(sq(m), cu(t12)); x3 = mul(sq(mul(mul(a3, vT), q1)), cu(t23))
    bd, b3 = TK.tk_toCB(P, c.D, C.sub(x1, x3)), TK.tk_toCB(P, c.D, x3); lo = isq(C.cb_lo2(bd)); return ("E%d" % form, [U, l, Wl, tu, al, ql, sl, dlt, e1]) if lo * t > e1 * C.cb_up(b3) else None
class CellS(D6.CellS):
    def root(s):
        w = C.ptv(TK.cen(s.rho))
        if w == 0: return False
        s.vC = rtk(G.make_cbrt_cand(s.K, s.rho, mp.cbrt(w))); s.v0 = G.cert_cbrt(s.K, s.D, s.rho, s.vC); return s.v0 is not None
    def vtype(s):
        t = T; b = s.b; mul, up, lo = s.o.mul, s.up, s.lo; uv = rP(D6.D5.icbrt_up(up(s.rho) * t * t)); uv2 = rP(cdiv(uv * uv, t)); m12, m13 = rM(lo(mul(s.o2, mul(b["A2"], s.s2)))), rM(lo(mul(s.o3, b["A3"]))); uo2, uo3 = up(s.o2), up(s.o3)
        l12, l13 = max(0, m12 - (uo2 * uv2 // t + 1)), max(0, m13 - (uo3 * uv2 // t + 1))
        if l12 == 0 or l13 == 0: return None
        n = dict(s.n0, uo2=uo2, uv=uv, uq1=up(mul(s.A22, s.s2)) + uv2, uq2=s.n0["uA32"] + uv2, uC1=up(mul(b["w1"], s.s2)) + (up(b["w2"]) * uv2 // t + 1) + (up(mul(b["w3"], s.s2)) * uv2 // t + 1), L12=l12, L13=l13, Lv=0, LD=0, Lq1=0, Lq2=0)
        k = kill2(n); return None if k is None else ("V", [uv, uv2, m12, m13], k)
    def phase2(s, k, n):
        b = s.b; mul, sq = s.o.mul, s.o.sq; v = s.v0 if k == 0 else mul(G.tk_omg() if k == 1 else G.tk_omg2(), s.v0); v2 = sq(v); q1 = C.sub(mul(s.A22, s.s2), v2); q2 = C.sub(s.A32, v2); s2v2 = mul(s.s2, v2); dn = C.sub(C.add(mul(mul(mul(b["A2"], b["A3"]), s.e), s.s2), mul(mul(b["A2"], s.o2), s2v2)), mul(mul(b["A3"], s.o3), v2))
        for f in (1, 2):
            for u in (UNIT, 1):
                r = phase(s, n, f, s.s, dn, q2, q1, s.c3, s.t23, u)
                if r: return ("s" if u == UNIT else "r",) + r
        if not EX: return None
        t12 = mul(s.o2, C.sub(mul(b["A2"], s.s2), v2)); t13 = mul(s.o3, C.sub(b["A3"], v2))
        for f in (3, 2):
            for u in (UNIT, 1):
                r = eqsq(s, n, f, s.s, v, s.m, q1, q2, C.neg(t12), C.neg(t13), s.t23, b["a2"], b["a3"], u)
                if r: return ("s" if u == UNIT else "r",) + r
        return None
def _disc(K, b, R):
    import inspect, textwrap; g = inspect.getsource(D6.D5.Cell.__init__); g = textwrap.dedent(g).replace("[((1449 * h) >> 10) + 1]", "[h]").replace("def __init__", "def _init"); ns = {}; exec(g, D6.D5.__dict__, ns); o = CellS.__new__(CellS); ns["_init"](o, K, b, (0, 0, 0, 0), R); return o
class CellW(D6.CellW):
    def phase2(s, k, n):
        b = s.b; mul, sq = s.o.mul, s.o.sq; r = s.r0 if k == 0 else mul(G.tk_omg() if k == 1 else G.tk_omg2(), s.r0); r2 = sq(r); ss = mul(b["kap"], r); nn = mul(b["A3"], C.sub(s.one, r2)); q1 = mul(b["A3"], C.add(mul(b["A2"], r2), s.w2)); q2 = mul(b["A3"], C.add(b["A3"], s.w2)); dn = mul(s.A33, C.add(mul(s.e, r2), mul(s.w2, C.sub(s.o3, mul(s.o2, r2)))))
        for f in (1, 2):
            for u in (UNIT, 1):
                z = phase(s, n, f, ss, dn, q2, q1, C.sub(s.k3R, s.one), mul(s.e, nn), u)
                if z: return ("s" if u == UNIT else "r",) + z
        if not EX: return None
        vT = mul(b["a3"], s.w); mm = mul(b["A3"], C.sub(b["A3"], mul(b["A2"], r2))); t12 = mul(mul(s.o2, b["A3"]), C.add(r2, s.w2)); t13 = mul(mul(s.o3, b["A3"]), C.add(s.one, s.w2))
        for f in (3, 2):
            for u in (UNIT, 1):
                z = eqsq(s, n, f, ss, vT, mm, q1, q2, C.neg(t12), C.neg(t13), mul(s.e, nn), b["a2"], b["a3"], u)
                if z: return ("s" if u == UNIT else "r",) + z
        return None
    def root(s):
        c = C.ptv(TK.cen(s.R))
        if c == 0: return False
        s.vC = rtk(G.make_cbrt_cand(s.K, s.R, mp.cbrt(c))); s.r0 = G.cert_cbrt(s.K, s.D, s.R, s.vC); return s.r0 is not None

class Search:
    def __init__(s, bx, sw, R0, maxb, maxs, fac): s.bx, s.sw, s.R0, s.maxb, s.maxs, s.fac = bx, sw, R0, maxb, maxs, fac; s.st = {}; s.fail = []; s.R2 = 0
    def cnt(s, k): s.st[k] = s.st.get(k, 0) + 1
    def start(s, box):
        a2, a3 = (box[1], box[0]) if s.sw else (box[0], box[1]); s.R1 = min(T, rM(int(abs(a3 / a2) * F(s.fac) * T))); r = F(1, 2 ** box[2]); s.Wr = 1
        while s.Wr * (abs(a3) - r) < 1: s.Wr *= 2
        H = T // 2; s.sq = [((-H, H), H), ((H, H), H)]; s.S = [s.run(box, z, h) for z, h in s.sq]; H = s.Wr * T // 2; s.wq = [((-H, H), H), ((H, H), H)]; s.W = [s.runw(box, z, h) for z, h in s.wq] if s.R1 < T else None
    def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
        if split == "B" and db >= s.maxb: split = "S"
        if split == "S" and ds >= maxs: split = "B"
        if split == "B" and db >= s.maxb: s.cnt(tag + "FAIL"); s.fail.append((tag, tuple(map(str, box)), z[0] / T, z[1] / T, h / T, why)); return ("FAIL",)
        if split == "B": s.cnt(tag + "splitB"); q = F(1, 2 ** (box[2] + 1)); bs = [(box[0] + a * q, box[1] + c_ * q, box[2] + 1) for a in (-1, 1) for c_ in (-1, 1)]; return ("B", bs, [run(b, z, h, db + 1, ds) for b in bs])
        s.cnt(tag + "splitS"); h2 = h // 2; return ("S", [run(box, (z[0] + a * h2, z[1] + c_ * h2), h2, db, ds + 1) for a in (-1, 1) for c_ in (-1, 1)])
    def pick(s, c, f, r):
        why = "".join("-" if k is None else k[1][0] for k in r) if r else "cbrt"; lin = sum(abs(cv(a)) for a in f[0][1]) * c.D[0] if len(f[0]) > 1 else 0; slot = abs(cv(f[1][0])) * c.D[2][0] if f[1] else 0; return ("B" if lin > 1.5 * slot else "S"), why
    def run(s, box, z, h, db=0, ds=0):
        x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0)
        if ax * ax + ay * ay >= (s.R1 + 1) ** 2: s.cnt("s:out"); return ("out",)
        if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= s.R0 ** 2: s.cnt("s:skip"); return ("skip",)
        why = "size"; sp = "S"
        if h <= T // 8:
            q = s.bx.getD(box, s.sw); s.cnt("s:tried")
            if q is None: sp = "B"; why = "base"
            else:
                c = CellS(Kd, q[0], (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h); v = c.vtype()
                if v: s.cnt("s:V" + v[2][1]); s.cnt("s:leaf"); return v
                r = None
                if c.root():
                    r = [kill3(c, j) for j in range(3)]
                    if all(r): s.cnt("s:" + "".join(k[1][0] for k in r)); s.cnt("s:leaf"); return ("br", c.vC, r)
                    if EX and r[1] and r[2]:
                        z_ = rz_cert(c, x, y, h)
                        if z_: s.cnt("s:Z" + "".join(k[1][0] for k in r[1:])); s.cnt("s:leaf"); return ("rz", c.vC, z_, r[1:])
                sp, why = s.pick(c, c.v0 if r else c.rho, r)
                if c.n0["LS"] == 0: sp = "S"
        return s.split(s.run, box, z, h, db, ds, sp, why, "s:", s.maxs)
    def runw(s, box, z, h, db=0, ds=0):
        x, y = z; m = max(abs(x) - h, abs(y) - h, 0); why = "size"; sp = "S"
        if h <= T // 4 or h * 4 <= m:
            q = s.bx.getW(box, s.sw); s.cnt("w:tried")
            if q is None: sp = "B"; why = "base"
            else:
                c = CellW(Kd, q[0], (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h)
                if c.lo2(c.k3R) > T * T: s.cnt("w:out"); return ("out",)
                if c.up(c.k3R) * T * T <= s.R1 ** 3: s.cnt("w:inn"); return ("inn",)
                r = None
                if c.root():
                    c.common(); r = [kill3(c, j) for j in range(3)]
                    if all(r): s.cnt("w:" + "".join(k[1][0] for k in r)); s.cnt("w:leaf"); return ("br", c.vC, r)
                sp, why = s.pick(c, c.r0 if r else c.R, r)
        return s.split(s.runw, box, z, h, db, ds, sp, why, "w:", s.maxs + 4)

def end_leaf(b, R0):
    t = T; c = CellS(Kd, b, (0, 0, 0, 0), R0)
    if not c.root(): return None, "cbrt"
    N = type("N", (), dict(c.nums(0), uo2=c.up(c.o2), LA3=c.lo(b["A3"]))); ball = TK.tk_toCB(P, c.D, c.v0); rl = max(0, ball[0] - ball[1] - ball[4]); im = abs(ball[2] - ball[3]) + ball[4]; q = {}; bad = []; be = TK.tk_toCB(P, c.D, c.e); leZ, geZ = be[0] + be[4] <= be[1], be[1] + be[4] <= be[0]
    def need(ok, what):
        if not ok: bad.append(what)
    l12, l13 = N.L12, N.L13
    if min(l12, l13, rl) <= 0: return None, "l12 l13 rl"
    U2, U3 = cub(t, l12), cub(t, l13); cv_ = (3 * rl * rl - im * im) // t; need(cv_ > 0, "cv"); need(N.uA2 * R0 ** 2 + im ** 2 * t <= rl ** 2 * t, "re")
    if bad: return None, bad
    Vp = cdiv(3 * R0 ** 2, cv_); VV = cdiv(N.uv * Vp, t); P2 = cdiv(3 * U2 * N.uo2 * (N.uA2 * R0 + VV * t), l12 * t * t); P3 = cdiv(3 * U3 * (t + N.uA3) * VV, l13 * t)
    Bu = cdiv(N.ua3 * R0 * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t, t ** 3); Bp = cdiv(N.ua3 * (U2 * N.uq1 * t ** 2 + R0 * P2 * N.uq1 * t + R0 * U2 * 2 * (N.uA22 * R0 + VV * t)) + N.ua2 * (P3 * N.uq2 + 2 * U3 * VV) * t ** 2, t ** 4)
    ku = isq(cdiv(N.u23 ** 3, t)) + 1; tu = isq(N.u23 * t) + 1; Kp = cdiv(3 * tu * N.ue * N.uA2 * R0, t ** 3); lA3, lA2 = N.LA3, N.LA2; need(geZ or N.uA2 * R0 ** 2 <= lA3 * t * t, "hr"); L_ = Vp * Bu * ku + N.uv * Bp * ku + N.uv * Bu * Kp + 3 * N.uA22 * R0 ** 2; need(geZ or L_ < lA3 ** 2 * t, "E4 %.3g" % (L_ / (lA3 ** 2 * t)))
    lw2, uw1, uw3 = c.lo(b["w2"]), c.up(b["w1"]), c.up(b["w3"]); lv = N.Lv; z = 0 if leZ else (cdiv((uw1 * t * t + uw3 * N.uv ** 2) * R0 ** 2, lw2 * lv * lv * t) if lw2 * lv > 0 else 9 * t); sg = cdiv(R0 ** 3 * t, lv ** 3); et = cdiv(N.uA2 * R0 ** 2, lA3 * t); need(leZ or (t + z) ** 3 < 2 * t ** 3, "z")
    if bad: return None, bad
    if leZ: dl = d1 = X = 0
    else:
        num = (t + z) ** 3 * t ** 2 + (t + sg) ** 2 * (t + et) ** 3 - 2 * t ** 5; dl = cdiv(num, t * (2 * t ** 3 - (t + z) ** 3)); d1 = cdiv((t + et) ** 3 - t ** 3, t * t); need(2 * dl <= t and 2 * d1 <= t, "dl")
        Y3, Y2 = N.uA2 * (t + N.uA3) * N.ua3 ** 3, N.uA3 * N.uo2 * N.ua2 ** 3; X = cdiv((dl + d1) * (Y3 * U3 + Y2 * U2) + (Y3 * P3 + Y2 * P2) * R0, t ** 6); a_, b_ = N.ue * N.un ** 3 * X ** 2 * t * t, lA2 ** 3 * lA3 ** 3 * (t - dl) ** 2; need(a_ < b_, "E3 %.3g" % (a_ / b_))
    ep = [U2, l12, U3, l13, cv_, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3, lw2, lv, z, sg, et, dl, d1, X]; rs = []
    for j in (1, 2):
        M = type("M", (), dict(c.nums(j), uo2=N.uo2)); v = c.o.mul(G.tk_omg() if j == 1 else G.tk_omg2(), c.v0); b3 = TK.tk_toCB(P, c.D, c.o.cu(C.sub(c.o.sq(v), b["A3"]))); l12, lv, lm = M.L12, M.Lv, M.Lm
        if min(l12, lv, lm) <= 0: return None, "rot l"
        U2 = cub(t, l12); sg = cdiv(R0 ** 3 * t, lv ** 3); da = cdiv(M.ue * M.uA2 * R0 ** 2 * M.uq2, lv ** 2 * lm * t); y1 = cdiv(M.ue * M.uA32 * M.uq1 * t, lv ** 2 * lm); bb = cdiv(M.ua2 * U2 * R0 ** 3 * (M.uA3 * M.uo2 + y1 * t), t ** 6); T3 = cdiv((t + M.uA3) * (M.uA3 * t + M.uv ** 2), t * t)
        xl = isq(lA3 ** 3 * t * t // T3 ** 3); need(xl > 0 and sg < t, "xl")
        if bad: return None, bad
        ta = cdiv((da + sg) * xl * t + bb * t * t, xl * (t - sg)); need(4 * ta <= t, "ta"); rp, rq, ip, iq, rr = b3; off = rp + rr <= rq or 2 * ta * C.cb_up(b3) < max(0, abs(ip - iq) - rr) * t
        if END2 and not off: v2 = c.o.sq(v); bz = TK.tk_toCB(P, c.D, c.o.mul(c.o.mul(b["A3"], v2), C.sub(v2, b["A3"]))); off = 2 * ta * C.cb_up(b3) * t ** 4 + 2 * M.uv ** 3 * R0 ** 3 < 3 * max(0, abs(bz[2] - bz[3]) - bz[4]) * t ** 5
        need(off, "E1 j%d %.3g vs %.3g" % (j, 2 * ta / t, max(0, abs(ip - iq) - rr) / max(1, C.cb_up(b3)))); rs.append([U2, l12, lv, lm, lA3, sg, da, y1, bb, T3, xl, ta])
    return (None, bad) if bad else ((c.vC, ep, rs), None)
def zone_leaf(b, R2):
    t = T; c = _disc(Kd, b, R2)
    if not c.root(): return "cbrt"
    be = TK.tk_toCB(P, c.D, c.e)
    if not be[0] + be[4] <= be[1]: return "sign"
    r, why = end_leaf_p(c, b, R2); return True if r else why
def end_leaf_p(c, b, R0):
    t = T; N = type("N", (), dict(c.nums(0), uo2=c.up(c.o2), LA3=c.lo(b["A3"]))); ball = TK.tk_toCB(P, c.D, c.v0); rl = max(0, ball[0] - ball[1] - ball[4]); im = abs(ball[2] - ball[3]) + ball[4]; l12, l13 = N.L12, N.L13
    if min(l12, l13, rl) <= 0 or im > rl: return None, "l12 l13 rl im"
    U2, U3 = cub(t, l12), cub(t, l13); cv_ = (3 * rl * rl - im * im) // t
    if cv_ <= 0 or N.uA2 * R0 ** 2 + im ** 2 * t > rl ** 2 * t: return None, "cv / re"
    Vp = cdiv(3 * R0 ** 2, cv_); VV = cdiv(N.uv * Vp, t); P2 = cdiv(3 * U2 * N.uo2 * (N.uA2 * R0 + VV * t), l12 * t * t); P3 = cdiv(3 * U3 * (t + N.uA3) * VV, l13 * t)
    Bu = cdiv(N.ua3 * R0 * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t, t ** 3); Bp = cdiv(N.ua3 * (U2 * N.uq1 * t ** 2 + R0 * P2 * N.uq1 * t + R0 * U2 * 2 * (N.uA22 * R0 + VV * t)) + N.ua2 * (P3 * N.uq2 + 2 * U3 * VV) * t ** 2, t ** 4)
    ku = isq(cdiv(N.u23 ** 3, t)) + 1; tu = isq(N.u23 * t) + 1; Kp = cdiv(3 * tu * N.ue * N.uA2 * R0, t ** 3); lA3, lA2 = N.LA3, N.LA2
    if N.uA2 * R0 ** 2 > lA3 * t * t: return None, "hr"
    L_ = Vp * Bu * ku + N.uv * Bp * ku + N.uv * Bu * Kp + 3 * N.uA22 * R0 ** 2
    if L_ >= lA3 ** 2 * t: return None, "E4 %.3g" % (L_ / (lA3 ** 2 * t))
    return [U2, l12, U3, l13, cv_, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3] + [0] * 8, None
def rz_cert(c, x, y, h):
    t = T; b = c.b; be = TK.tk_toCB(P, c.D, c.e)
    if not be[0] + be[4] <= be[1]: return None
    N = type("N", (), dict(c.nums(0), uo2=c.up(c.o2), LA3=c.lo(b["A3"]))); ball = TK.tk_toCB(P, c.D, c.v0); rl = max(0, ball[0] - ball[1] - ball[4]); im = abs(ball[2] - ball[3]) + ball[4]; l12, l13 = N.L12, N.L13; R0 = N.uS
    if min(l12, l13, rl) <= 0: return None
    U2, U3 = cub(t, l12), cub(t, l13); cv_ = (3 * rl * rl - im * im) // t
    if cv_ <= 0 or N.uA2 * R0 ** 2 + im ** 2 * t > rl ** 2 * t: return None
    Vp = cdiv(3 * R0 ** 2, cv_); VV = cdiv(N.uv * Vp, t); P2 = cdiv(3 * U2 * N.uo2 * (N.uA2 * R0 + VV * t), l12 * t * t); P3 = cdiv(3 * U3 * (t + N.uA3) * VV, l13 * t)
    Bu = cdiv(N.ua3 * R0 * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t, t ** 3); Bp = cdiv(N.ua3 * (U2 * N.uq1 * t ** 2 + R0 * P2 * N.uq1 * t + R0 * U2 * 2 * (N.uA22 * R0 + VV * t)) + N.ua2 * (P3 * N.uq2 + 2 * U3 * VV) * t ** 2, t ** 4)
    ku = isq(cdiv(N.u23 ** 3, t)) + 1; tu = isq(N.u23 * t) + 1; Kp = cdiv(3 * tu * N.ue * N.uA2 * R0, t ** 3); lA3, lA2 = N.LA3, N.LA2
    if N.uA2 * R0 ** 2 > lA3 * t * t: return None
    L_ = Vp * Bu * ku + N.uv * Bp * ku + N.uv * Bu * Kp
    X2u, X2l, Y2u = (abs(x) + h) ** 2, max(0, abs(x) - h) ** 2, (abs(y) + h) ** 2
    lam1 = lA3 ** 2 * t - 3 * N.uA22 * X2u; lam2 = lA2 ** 2 * (3 * X2l - Y2u) // t - N.uA32 * t * t if 3 * X2l > Y2u else -1
    if L_ < lam1: return [U2, l12, U3, l13, cv_, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3, 1]
    if L_ < lam2: return [U2, l12, U3, l13, cv_, Vp, VV, P2, P3, Bu, Bp, ku, tu, Kp, lA2, lA3, 2]
    return None
def end_tree(bx, box, sw, R0, db, maxb):
    q = bx.getD(box, sw); r, why = end_leaf(q[0], R0) if q is not None else (None, "base")
    if r: return ("leaf",) + r
    if db >= maxb: return ("FAIL", box, sw, why)
    h = F(1, 2 ** (box[2] + 1)); bs = [(box[0] + a * h, box[1] + c_ * h, box[2] + 1) for a in (-1, 1) for c_ in (-1, 1)]; return ("B", bs, [end_tree(bx, b, sw, R0, db + 1, maxb) for b in bs])
def has_fail(t): return t[0] == "FAIL" or (t[0] in ("B", "S") and any(has_fail(x) for x in t[-1]))
def leaves(t): return sum(leaves(x) for x in t[-1]) if t[0] in ("B", "S") else (1 if t[0] in ("br", "V", "leaf") else 0)
