"""base6.py: two charts: s for R0 <= |s| <= R1, and w = v / a3 with s = kap r, kap = a3 / a2, r^3 = 1 - g (1 + w^3), g = (a3^3 - a2^3) / (1 + a3^3) for R1 <= |s| <= 1."""
from plain import size
import sys, os, math, time
from fractions import Fraction as F
import base5 as D5, base2 as D2
from base5 import kill, Cell as CellS
G = TK = mp = C = None
def setup(P=64, K=6):
    global G, TK, mp, C
    G = D5.setup(P, K); TK, mp, C = D5.TK, D5.mp, D5.C; return G
def T(): return 1 << G.P
def baseW(b, K):
    """adds kap, kap^3, g to a base (orientation already chosen)"""
    D = b["D"]; o = C.Ops(K, D); mul, sq, cu = o.mul, o.sq, o.cu; one = C.cst(1)
    def inv(f): c = G.make_inv_cand(K, D, f); return c, G.cert_inv(K, D, f, c)
    a33, a23 = cu(b["a3"]), cu(b["a2"]); cX, iX = inv(b["a2"]); cG, iG = inv(C.add(one, a33))
    if iX is None or iG is None: return None
    b = dict(b); b.update(kap=mul(b["a3"], iX), g=mul(C.sub(a33, a23), iG), cX=cX, cG=cG); b["k3"] = cu(b["kap"]); return b
class CellW:
    def __init__(s, K, b, z, h):
        s.K, s.b = K, b; P = G.P; s.D = (b["D"][0], b["D"][1], [((1449 * h) >> 10) + 1]); s.o = C.Ops(K, s.D); mul, sq, cu = s.o.mul, s.o.sq, s.o.cu; s.w = C.add(TK.tk_ofPt(z), ([], [(1 << P, 0, 0, 0)], 0)); s.one = C.cst(1); s.w2 = sq(s.w)
        s.R = C.sub(s.one, mul(b["g"], C.add(s.one, mul(s.w, s.w2)))); s.k3R = mul(b["k3"], s.R); s.r0 = None
        s.up = lambda f: C.cb_up(TK.tk_toCB(P, s.D, f)); s.lo2 = lambda f: C.cb_lo2(TK.tk_toCB(P, s.D, f)); s.lo = lambda f: D2.isq(s.lo2(f))
    def out(s): return s.lo2(s.k3R) > T() ** 2
    def inn(s, R1): return s.up(s.k3R) * T() ** 2 <= R1 ** 3
    def root(s):
        c = C.ptv(TK.cen(s.R))
        if c == 0: return False
        s.vC = G.make_cbrt_cand(s.K, s.R, mp.cbrt(c)); s.r0 = G.cert_cbrt(s.K, s.D, s.R, s.vC); return s.r0 is not None
    def common(s):
        b = s.b; mul, sq, cu, up, lo = s.o.mul, s.o.sq, s.o.cu, s.up, s.lo; s.o2, s.o3 = C.sub(s.one, b["A2"]), C.sub(s.one, b["A3"]); s.e = C.sub(b["A2"], b["A3"]); a33 = cu(b["a3"]); aR = mul(a33, s.R); w2o, w3o = mul(b["w2"], s.o2), mul(b["w3"], s.o3); s.v2 = C.neg(mul(b["A3"], s.w2)); v = mul(b["a3"], s.w); q2 = mul(b["A3"], C.add(b["A3"], s.w2)); s.k2 = sq(b["kap"])
        s.A33 = sq(b["A3"])
        s.n0 = dict(uv=up(v), Lv=lo(v), uc3=up(C.sub(s.k3R, s.one)), uA22=up(sq(b["A2"])), uA32=up(s.A33), ua2=up(b["a2"]), ua3=up(b["a3"]), uA2=up(b["A2"]), uA3=up(b["A3"]), fa=up(mul(w2o, aR)), fb=up(mul(w3o, a33)), w2p=up(w2o), w3p=up(w3o), m2p=up(mul(b["mu2"], s.o2)), m3p=up(mul(b["mu3"], s.o3)), ue=up(s.e),
            L13=lo(mul(mul(s.o3, b["A3"]), C.add(s.one, s.w2))), uq2=up(q2), Lq2=lo(q2), g2=up(mul(mul(s.o2, b["A3"]), aR)), g3=up(mul(mul(b["A2"], s.o3), a33)), LP=lo(mul(a33, aR)), Lw1=lo(b["w1"]), La2=lo(b["a2"]), La3=lo(b["a3"]), LA2=lo(b["A2"]))
    def nums(s, k):
        b = s.b; mul, sq, up, lo = s.o.mul, s.o.sq, s.up, s.lo; r = s.r0 if k == 0 else mul(G.tk_omg() if k == 1 else G.tk_omg2(), s.r0); r2 = sq(r); ss = mul(b["kap"], r); s2 = mul(s.k2, r2); mm = mul(b["A3"], C.sub(b["A3"], mul(b["A2"], r2))); nn = mul(b["A3"], C.sub(s.one, r2)); q1 = mul(b["A3"], C.add(mul(b["A2"], r2), s.w2))
        DN = mul(s.A33, C.add(mul(s.e, r2), mul(s.w2, C.sub(s.o3, mul(s.o2, r2))))); C1 = C.add(C.add(mul(b["w1"], s2), mul(b["w2"], s.v2)), mul(b["w3"], mul(s2, s.v2)))
        return dict(s.n0, uS=up(ss), LS=lo(ss), um=up(mm), Lm=lo(mm), un=up(nn), u23=up(mul(s.e, nn)), uq1=up(q1), Lq1=lo(q1), L12=lo(mul(mul(s.o2, b["A3"]), C.add(r2, s.w2))), LD=lo(DN), uC1=up(C1))
class Search:
    """one orientation; box = (x, y, hexp); R1 = |kap| fac (at most 1)"""
    def __init__(s, K, Kd, s1, maxb, maxs, sw, fac): s.K, s.Kd, s.s1, s.maxb, s.maxs, s.sw, s.fac = K, Kd, int(s1 * T()), maxb, maxs, sw, fac; s.st = {}; s.fail = []; s.bases = {}
    def cnt(s, k): s.st[k] = s.st.get(k, 0) + 1
    def getbase(s, x, y, hx):
        if (x, y, hx) not in s.bases:
            b = D2.base(mp.mpf(x.numerator) / x.denominator, mp.mpf(y.numerator) / y.denominator, mp.mpf(2) ** -hx, s.K)
            if b is not None: b = baseW(D2.swap(b) if s.sw else b, s.K)
            s.bases[(x, y, hx)] = None if b is None else D2.drop(b, s.Kd)
        return s.bases[(x, y, hx)]
    def start(s, box):
        a2, a3 = (box[1], box[0]) if s.sw else (box[0], box[1]); s.R1 = min(T(), int(abs(a3 / a2) * s.fac * T())); lo3 = float(min(abs(box[0]), abs(box[1]))) - 2.0 ** -box[2]; s.Wr = 1
        while s.Wr * lo3 < 1.0: s.Wr *= 2
        t = T(); H = t // 2; trees = [("s", z, H, s.run(box, z, H)) for z in ((-H, H), (H, H))]
        if s.R1 < t: H = s.Wr * t // 2; trees += [("w", z, H, s.runw(box, z, H)) for z in ((-H, H), (H, H))]
        return trees
    def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
        if split == "B" and db >= s.maxb: split = "S"
        if split == "S" and ds >= maxs: split = "B"
        x, y = z; t = T()
        if split == "B" and db >= s.maxb: s.cnt(tag + "FAIL"); s.fail.append((tag, tuple(map(str, box)), x / t, y / t, h / t, why)); return ("FAIL",)
        if split == "B": s.cnt(tag + "splitB"); q = F(1, 2 ** (box[2] + 1)); return ("B", [run((box[0] + a * q, box[1] + c_ * q, box[2] + 1), z, h, db + 1, ds) for a in (-1, 1) for c_ in (-1, 1)])
        s.cnt(tag + "splitS"); h2 = h // 2; return ("S", [run(box, (x + a * h2, y + c_ * h2), h2, db, ds + 1) for a in (-1, 1) for c_ in (-1, 1)])
    def pick(s, c, f, r):
        why = "; ".join("%d:%s" % (j, q[1]) for j, q in enumerate(r) if not q[0]) if r else "cbrt"; blind = any(not q[0] and "C" not in q[1] for q in r) if r else True
        lin = sum(size(complex(C.ptv(a))) for a in f[0][1]) * c.D[0] if len(f[0]) > 1 else 0; slot = size(complex(C.ptv(f[1][0]))) * c.D[2][0] if f[1] else 0; return ("B" if blind and lin > 1.5 * slot else "S"), why
    def run(s, box, z, h, db=0, ds=0):
        t = T(); x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0)
        if ax * ax + ay * ay >= (s.R1 + 1) ** 2: s.cnt("s:out"); return ("out",)
        if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= s.s1 ** 2: s.cnt("s:skip"); return ("skip",)
        why = "size"; sp = "S"
        if h <= t // 8:
            b = s.getbase(*box); s.cnt("s:tried")
            if b is None: sp = "B"; why = "base"
            else:
                c = CellS(s.Kd, b, (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h); k, _ = kill(c.nums_v())
                if k: s.cnt("s:V" + k[0]); s.cnt("s:leaf"); return ("V", c, k)
                r = None
                if c.root():
                    r = [kill(c.nums(j)) for j in range(3)]
                    if all(q[0] for q in r): s.cnt("s:" + "".join(q[0][0] for q in r)); s.cnt("s:leaf"); return ("br", c, [q[0] for q in r])
                sp, why = s.pick(c, c.v0 if r else c.rho, r)
                if c.n0["LS"] == 0: sp = "S"
        return s.split(s.run, box, z, h, db, ds, sp, why, "s:", s.maxs)
    def runw(s, box, z, h, db=0, ds=0):
        t = T(); x, y = z; m = max(abs(x) - h, abs(y) - h, 0); why = "size"; sp = "S"
        if h <= t // 4 or h * 4 <= m:
            b = s.getbase(*box); s.cnt("w:tried")
            if b is None: sp = "B"; why = "base"
            else:
                c = CellW(s.Kd, b, (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h)
                if c.out(): s.cnt("w:out"); return ("out",)
                if c.inn(s.R1): s.cnt("w:inn"); return ("inn",)
                r = None
                if c.root():
                    c.common(); r = [kill(c.nums(j)) for j in range(3)]
                    if all(q[0] for q in r): s.cnt("w:" + "".join(q[0][0] for q in r)); s.cnt("w:leaf"); return ("br", c, [q[0] for q in r])
                sp, why = s.pick(c, c.r0 if r else c.R, r)
        return s.split(s.runw, box, z, h, db, ds, sp, why, "w:", s.maxs + 4)
