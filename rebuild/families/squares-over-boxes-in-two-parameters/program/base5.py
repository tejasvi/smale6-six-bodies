"""base5.py: all numbers of one square over one box, and the tests by size; one tree over box and square: a node cuts the square or the box."""
from plain import size
import sys, os, math, time
import base2 as D2
from base2 import setup as _setup, base, swap, drop, cdiv, root4up, isq
G = TK = mp = C = None
def setup(P=64, K=6):
    global G, TK, mp, C
    G = _setup(P, K); TK, mp, C = D2.TK, D2.mp, D2.C; return G
def T(): return 1 << G.P
def icbrt_up(n):
    r = int(round(n ** (1 / 3))) if n < 1 << 1000 else 1 << (n.bit_length() // 3 + 1)
    while r ** 3 < n: r += max(1, r >> 40)
    return r
class Cell:
    """all numbers of one square over one box"""
    def __init__(s, K, b, z, h):
        s.K, s.b = K, b; P = G.P; s.D = (b["D"][0], b["D"][1], [((1449 * h) >> 10) + 1]); s.o = C.Ops(K, s.D); mul, sq, cu = s.o.mul, s.o.sq, s.o.cu; s.s = C.add(TK.tk_ofPt(z), ([], [(1 << P, 0, 0, 0)], 0)); s.one = C.cst(1); s.s2 = sq(s.s); s.A22, s.A32 = sq(b["A2"]), sq(b["A3"]); s.s3 = mul(s.s, s.s2)
        s.rho = C.neg(C.add(mul(mul(b["mu2"], b["A2"]), s.s3), mul(b["mu3"], b["A3"]))); s.v0 = None
        s.up = lambda f: C.cb_up(TK.tk_toCB(P, s.D, f)); s.lo2 = lambda f: C.cb_lo2(TK.tk_toCB(P, s.D, f)); s.lo = lambda f: isq(s.lo2(f))
        s.m = C.sub(s.A32, mul(s.A22, s.s2)); s.e = C.sub(b["A2"], b["A3"]); s.n = C.sub(b["A3"], mul(b["A2"], s.s2)); s.t23 = mul(s.e, s.n); s.c3 = C.sub(s.s3, s.one); s.o2, s.o3 = C.sub(s.one, b["A2"]), C.sub(s.one, b["A3"]); s.as3 = mul(cu(b["a2"]), s.s3); s.a33 = cu(b["a3"])
        up, lo = s.up, s.lo; s.n0 = dict(uS=up(s.s), um=up(s.m), uc3=up(s.c3), u23=up(s.t23), uA22=up(s.A22), uA32=up(s.A32), ua2=up(b["a2"]), ua3=up(b["a3"]), uA2=up(b["A2"]), uA3=up(b["A3"]), fa=up(mul(mul(b["w2"], s.o2), s.as3)), fb=up(mul(mul(b["w3"], s.o3), s.a33)), w2p=up(mul(b["w2"], s.o2)), w3p=up(mul(b["w3"], s.o3)),
            m2p=up(mul(b["mu2"], s.o2)), m3p=up(mul(b["mu3"], s.o3)), ue=up(s.e), un=up(s.n), g2=up(mul(mul(s.o2, b["A3"]), s.as3)), g3=up(mul(mul(b["A2"], s.o3), s.a33)), LS=lo(s.s), Lm=lo(s.m), Lw1=lo(b["w1"]), La2=lo(b["a2"]), La3=lo(b["a3"]), LA2=lo(b["A2"]), LP=lo(mul(s.as3, s.a33)))
    def root(s):
        w = C.ptv(TK.cen(s.rho))
        if w == 0: return False
        s.vC = G.make_cbrt_cand(s.K, s.rho, mp.cbrt(w)); s.v0 = G.cert_cbrt(s.K, s.D, s.rho, s.vC); return s.v0 is not None
    def nums(s, k):
        b = s.b; mul, sq, up, lo = s.o.mul, s.o.sq, s.up, s.lo; v = s.v0 if k == 0 else mul(G.tk_omg() if k == 1 else G.tk_omg2(), s.v0); v2 = sq(v); q1 = C.sub(mul(s.A22, s.s2), v2); q2 = C.sub(s.A32, v2); t12 = mul(s.o2, C.sub(mul(b["A2"], s.s2), v2)); t13 = mul(s.o3, C.sub(b["A3"], v2)); s2v2 = mul(s.s2, v2)
        DN = C.sub(C.add(mul(mul(mul(b["A2"], b["A3"]), s.e), s.s2), mul(mul(b["A2"], s.o2), s2v2)), mul(mul(b["A3"], s.o3), v2)); C1 = C.add(C.add(mul(b["w1"], s.s2), mul(b["w2"], v2)), mul(b["w3"], s2v2))
        return dict(s.n0, uv=up(v), uq1=up(q1), uq2=up(q2), uC1=up(C1), L12=lo(t12), L13=lo(t13), Lv=lo(v), LD=lo(DN), Lq1=lo(q1), Lq2=lo(q2))
    def nums_v(s):
        """every branch: |v| <= uv"""
        t = T(); b = s.b; mul, up, lo = s.o.mul, s.up, s.lo; uv = icbrt_up(up(s.rho) * t * t); uv2 = cdiv(uv * uv, t); l12 = lo(mul(s.o2, mul(b["A2"], s.s2))) - cdiv(up(s.o2) * uv2, t); l13 = lo(mul(s.o3, b["A3"])) - cdiv(up(s.o3) * uv2, t); S2 = up(s.s2)
        return dict(s.n0, uv=uv, uq1=up(mul(s.A22, s.s2)) + uv2, uq2=s.n0["uA32"] + uv2, uC1=up(mul(b["w1"], s.s2)) + cdiv(up(b["w2"]) * uv2, t) + cdiv(cdiv(up(b["w3"]) * S2, t) * uv2, t), L12=max(l12, 0), L13=max(l13, 0), Lv=0, LD=0, Lq1=0, Lq2=0)
def cub(t, l): return isq(cdiv(t ** 5, l ** 3)) + 1 if l > 0 else None       # |u|^3 <= U from |T| >= l
def fin(t, a, bb, Cb, d0): return d0 > 0 and (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2 < 13824 * d0 ** 6 * t * t
def kill(n):
    """certificate numbers of the first type that works, or (None, margins)"""
    t = T(); N = type("N", (), n); U2, U3 = cub(t, N.L12), cub(t, N.L13); zL = isq(t ** 5 // N.u23 ** 3) if N.u23 > 0 else None; why = []
    if U2 and U3 and N.LS > 0:
        su = N.uv * (N.ua3 * N.uS * U2 * N.uq1 + N.ua2 * U3 * N.uq2 * t)
        if zL and N.Lm > 0:
            if su < N.LS * zL * N.Lm * t * t: return ("C", dict(U2=U2, l12=N.L12, U3=U3, l13=N.L13, zL=zL, sl=N.LS, ml=N.Lm)), None
            why.append("C%.1g" % (N.LS * zL * N.Lm * t * t / su))
        SB = cdiv(su, t ** 4); k1 = isq(cdiv(SB ** 2 * N.ue ** 3 * N.un, N.LS ** 2 * t * t)) + 1
        if k1 < N.LA2:
            cn = cdiv(N.uA3 * t, N.LA2 - k1); zc = isq(t ** 5 // cn ** 3); M = N.uv ** 3 * (N.g2 * U2 + N.g3 * U3); R = N.LP * zc * t ** 5
            if N.ue ** 2 * M < R:
                d0 = N.Lw1 * (R - N.ue ** 2 * M) // (N.uA2 * N.uA3 * N.uc3 * N.ue ** 2 * t * t + 1); a = cdiv(N.fa * U2 + N.fb * U3, t); Cb = cdiv(N.uC1 * t * t, N.LS ** 2)
                if fin(t, a, t, Cb, d0): return ("N", dict(U2=U2, l12=N.L12, U3=U3, l13=N.L13, SB=SB, k1=k1, cn=cn, zc=zc, a=a, Cb=Cb, d0=d0, sl=N.LS, w1l=N.Lw1, A2l=N.LA2, Pl=N.LP)), None
                why.append("N%.1g" % (13824 * d0 ** 6 * t * t / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + t * d0) ** 2)))
    if zL and N.LD > 0 and N.Lv > 0 and N.LS > 0:
        r = cdiv(N.um * t, N.LD); Cb = cdiv(N.uC1 * t * t, N.LS ** 2)
        if U2 and N.Lq2 > 0:
            bb = t + cdiv(N.m3p * r * N.uc3, N.Lv * t); M = N.um * N.uv ** 2 + N.uA32 * N.uq1 * t; a = cdiv(U2 * (N.fa * N.La2 * N.Lq2 * t * t + N.w3p * N.uS * M), N.La2 * N.Lq2 * t ** 3); Bk = N.La3 ** 3 * zL - N.uv ** 3 * U2
            if Bk > 0:
                d0 = N.Lw1 * N.LS * N.LD * Bk // max(1, N.ua2 * N.uq2 * N.uc3 * t ** 3)
                if fin(t, a, bb, Cb, d0): return ("A", dict(U2=U2, l12=N.L12, zL=zL, r=r, a=a, b=bb, Cb=Cb, d0=d0, sl=N.LS, vl=N.Lv, dl=N.LD, q2l=N.Lq2, w1l=N.Lw1, a2l=N.La2, a3l=N.La3)), None
                why.append("A%.1g" % (13824 * d0 ** 6 * t * t / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2)))
        if U3 and N.Lq1 > 0:
            bb = t + cdiv(N.m2p * r * N.uc3, N.Lv * t); M = N.uA22 * N.uq2 * N.uS ** 2 + N.um * N.uv ** 2 * t; a = cdiv(U3 * (N.fb * N.La3 * N.Lq1 * t * t + N.w2p * M), N.La3 * N.Lq1 * t ** 3); Bk = N.LS ** 3 * N.La2 ** 3 * zL - N.uv ** 3 * U3 * t ** 3
            if Bk > 0:
                d0 = N.Lw1 * N.LD * Bk // max(1, N.ua3 * N.uq1 * N.uc3 * t ** 5)
                if fin(t, a, bb, Cb, d0): return ("B", dict(U3=U3, l13=N.L13, zL=zL, r=r, a=a, b=bb, Cb=Cb, d0=d0, sl=N.LS, vl=N.Lv, dl=N.LD, q1l=N.Lq1, w1l=N.Lw1, a2l=N.La2, a3l=N.La3)), None
                why.append("B%.1g" % (13824 * d0 ** 6 * t * t / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2)))
    return None, " ".join(why) or "u"
class Search:
    def __init__(s, K, Kd, s1, maxb, maxs, sw): s.K, s.Kd, s.s1, s.maxb, s.maxs, s.sw = K, Kd, int(s1 * T()), maxb, maxs, sw; s.st = {}; s.fail = []; s.bases = {}
    def cnt(s, k): s.st[k] = s.st.get(k, 0) + 1
    def getbase(s, x, y, hx):
        if (x, y, hx) not in s.bases: b = base(mp.mpf(x.numerator) / x.denominator, mp.mpf(y.numerator) / y.denominator, mp.mpf(2) ** -hx, s.K); b = None if b is None else drop(b, s.Kd); s.bases[(x, y, hx)] = None if b is None else (swap(b) if s.sw else b)
        return s.bases[(x, y, hx)]
    def run(s, box, z, h, db=0, ds=0):
        """returns the tree"""
        t = T(); x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0)
        if ax * ax + ay * ay >= (t + 1) ** 2: s.cnt("out"); return ("out",)
        if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= s.s1 ** 2: s.cnt("skip"); return ("skip",)
        why = "size"; split = "S"
        if h <= t // 8:
            b = s.getbase(*box); s.cnt("tried")
            if b is None: split = "B"; why = "base"
            else:
                c = Cell(s.Kd, b, (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h); k, w = kill(c.nums_v())
                if k: s.cnt("V" + k[0]); s.cnt("leaf"); return ("V", c, k)
                if c.root():
                    r = [kill(c.nums(j)) for j in range(3)]
                    if all(q[0] for q in r): s.cnt("".join(q[0][0] for q in r)); s.cnt("leaf"); return ("br", c, [q[0] for q in r])
                    why = "; ".join("%d:%s" % (j, q[1]) for j, q in enumerate(r) if not q[0]); f = c.v0; blind = any(not q[0] and "C" not in q[1] for q in r)
                else: why = "cbrt " + str(w); f = c.rho; blind = "C" not in str(w)
                lin = sum(size(complex(C.ptv(a))) for a in f[0][1]) * c.D[0] if len(f[0]) > 1 else 0; slot = size(complex(C.ptv(f[1][0]))) * c.D[2][0] if f[1] else 0; split = "B" if blind and c.n0["LS"] > 0 and lin > 1.5 * slot else "S"
        if split == "B" and db >= s.maxb: split = "S"
        if split == "S" and ds >= s.maxs: split = "B"
        if split == "B" and db >= s.maxb: s.cnt("FAIL"); s.fail.append((tuple(map(str, box)), x / t, y / t, h / t, why)); return ("FAIL",)
        if split == "B":
            s.cnt("splitB"); from fractions import Fraction as F; q = F(1, 2 ** (box[2] + 1)); return ("B", [s.run((box[0] + a * q, box[1] + c_ * q, box[2] + 1), z, h, db + 1, ds) for a in (-1, 1) for c_ in (-1, 1)])
        s.cnt("splitS"); h2 = h // 2; return ("S", [s.run(box, (x + a * h2, y + c_ * h2), h2, db, ds + 1) for a in (-1, 1) for c_ in (-1, 1)])
def roots(): t = T(); return [((-t // 2, t // 2), t // 2), ((t // 2, t // 2), t // 2)]
