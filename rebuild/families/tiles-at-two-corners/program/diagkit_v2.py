import sys, os, math, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c2kit_v4 as C
KIT = os.environ.get("XYD_KIT", os.path.dirname(os.path.abspath(__file__))); G = TK = mp = None
def setup(P=64, K=6):
    global G, TK, mp
    G = C.setup(KIT, P, K); TK = C.TK; mp = C.mp; return G
def T(): return 1 << G.P
def pt(x): return G.ptc(mp.mpf(x))
def base(x0, y0, h, K):
    D = (int(h * T()), int(h * T()), []); o = C.Ops(K, D); mul, sq, cu = o.mul, o.sq, o.cu; one = C.cst(1); x = C.add(TK.tk_ofPt(pt(x0)), G.tk_varX()); y = C.add(TK.tk_ofPt(pt(y0)), G.tk_varY())
    def inv(f):
        c = G.make_inv_cand(K, D, f); r = G.cert_inv(K, D, f, c); return c, r
    y3, x3 = cu(y), cu(x); cd, iD = inv(C.sub(y3, x3))
    if iD is None: return None
    m2 = mul(mul(C.neg(x), C.add(one, y3)), iD); m3 = mul(mul(y, C.add(one, x3)), iD); cS, iS = inv(C.add(C.add(one, m2), m3))
    if iS is None: return None
    return dict(D=D, a2=x, a3=y, A2=C.neg(sq(x)), A3=C.neg(sq(y)), w1=iS, w2=mul(m2, iS), w3=mul(m3, iS), mu2=m2, mu3=m3, cd=cd, cS=cS)
def swap(b): c = dict(b); c.update(a2=b["a3"], a3=b["a2"], A2=b["A3"], A3=b["A2"], w2=b["w3"], w3=b["w2"], mu2=b["mu3"], mu3=b["mu2"]); return c
def drop(b, Kd): return {k: (G.drop_order(Kd, b["D"], v) if isinstance(v, tuple) and k != "D" else v) for k, v in b.items()}
isq = math.isqrt
def cdiv(a, b): return -((-a) // b)
def root4up(n, d):
    q = cdiv(n, d); r = isq(isq(q)); 
    while r ** 4 < q: r += 1
    return r
class Cell:
    def __init__(s, K, b, z, h):
        s.K, s.b = K, b; P = G.P; s.D = (b["D"][0], b["D"][1], [((1449 * h) >> 10) + 1]); s.o = C.Ops(K, s.D); mul, sq, cu = s.o.mul, s.o.sq, s.o.cu; s.s = C.add(TK.tk_ofPt(z), ([], [(1 << P, 0, 0, 0)], 0)); s.one = C.cst(1); s.s2 = sq(s.s); s.A22, s.A32 = sq(b["A2"]), sq(b["A3"]); s.s3 = mul(s.s, s.s2)
        s.rho = C.neg(C.add(mul(mul(b["mu2"], b["A2"]), s.s3), mul(b["mu3"], b["A3"]))); w = C.ptv(TK.cen(s.rho)); s.v0 = None
        if w != 0: s.vC = G.make_cbrt_cand(K, s.rho, mp.cbrt(w)); s.v0 = G.cert_cbrt(K, s.D, s.rho, s.vC)
        s.m = C.sub(s.A32, mul(s.A22, s.s2)); s.e = C.sub(b["A2"], b["A3"]); s.n = C.sub(b["A3"], mul(b["A2"], s.s2)); s.t23 = mul(s.e, s.n); s.c3 = C.sub(s.s3, s.one); s.o2, s.o3 = C.sub(s.one, b["A2"]), C.sub(s.one, b["A3"])
        s.up = lambda f: C.cb_up(TK.tk_toCB(P, s.D, f)); s.lo2 = lambda f: C.cb_lo2(TK.tk_toCB(P, s.D, f)); s.lo = lambda f: isq(s.lo2(f))
        s.par = {k: (s.up(b[k]), s.lo(b[k])) for k in ("a2", "a3", "A2", "A3", "w1", "w2", "w3", "mu2", "mu3")}
        s.a23s3 = mul(cu(b["a2"]), s.s3); s.uS, s.lS = s.up(s.s), s.lo(s.s); s.fa = s.up(mul(mul(b["w2"], s.o2), s.a23s3)); s.w3p = s.up(mul(b["w3"], s.o3)); s.w2p = s.up(mul(b["w2"], s.o2)); s.mu3p = s.up(mul(b["mu3"], s.o3)); s.mu2p = s.up(mul(b["mu2"], s.o2)); s.fb = s.up(mul(mul(b["w3"], s.o3), cu(b["a3"])))
        s.u_m, s.l_m, s.u_c3 = s.up(s.m), s.lo(s.m), s.up(s.c3); s.u_A32, s.u_A22 = s.up(s.A32), s.up(s.A22); s.u23 = s.up(s.t23)
    def branch(s, k):
        P = G.P; t = T(); b = s.b; mul, sq = s.o.mul, s.o.sq; v = s.v0 if k == 0 else mul(G.tk_omg() if k == 1 else G.tk_omg2(), s.v0); v2 = sq(v); q1 = C.sub(mul(s.A22, s.s2), v2); q2 = C.sub(s.A32, v2); t12 = mul(s.o2, C.sub(mul(b["A2"], s.s2), v2)); t13 = mul(s.o3, C.sub(b["A3"], v2)); s2v2 = mul(s.s2, v2)
        DN = C.sub(C.add(mul(mul(mul(b["A2"], b["A3"]), s.e), s.s2), mul(mul(b["A2"], s.o2), s2v2)), mul(mul(b["A3"], s.o3), v2)); C1 = C.add(C.add(mul(b["w1"], s.s2), mul(b["w2"], v2)), mul(b["w3"], s2v2))
        uv, lv, uq1, uq2, lq1, lq2, lDN, uC1 = s.up(v), s.lo(v), s.up(q1), s.up(q2), s.lo(q1), s.lo(q2), s.lo(DN), s.up(C1); L12, L13 = s.lo2(t12), s.lo2(t13); par = s.par; ua2, la2 = par["a2"]; ua3, la3 = par["a3"]; lw1 = par["w1"][1]; why = []
        U2 = root4up(t ** 10, L12 ** 3) if L12 > 0 else None; U3 = root4up(t ** 10, L13 ** 3) if L13 > 0 else None; zL = isq(t ** 5 // s.u23 ** 3) if s.u23 > 0 else None

        if U2 and U3 and zL and s.l_m > 0 and uv * (ua3 * s.uS * U2 * uq1 + ua2 * U3 * uq2 * t) < s.lS * zL * s.l_m * t * t: return ("C", dict(U2=U2, U3=U3, zL=zL, sl=s.lS, ml=s.l_m)), None
        if lv == 0 or s.lS == 0: return None, "v or s"
        Cb = cdiv(uC1 * t * t, s.lS ** 2)
        def fin(a, bb, d0): return d0 > 0 and (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2 < 13824 * d0 ** 6 * t * t
        def aA(U2): M = s.u_m * uv ** 2 + s.u_A32 * uq1 * t; return cdiv(U2 * (s.fa * la2 * lq2 * t * t + s.w3p * s.uS * M), la2 * lq2 * t ** 3)

        if U2 and zL and lDN > 0 and lq2 > 0:
            r = cdiv(s.u_m * t, lDN); bb = t + cdiv(s.mu3p * r * s.u_c3, lv * t); a = aA(U2); Bk = la3 ** 3 * zL - uv ** 3 * U2
            if Bk > 0:
                d0 = lw1 * s.lS * lDN * Bk // max(1, ua2 * uq2 * s.u_c3 * t ** 3)
                if fin(a, bb, d0): return ("A", dict(U2=U2, zL=zL, r=r, a=a, b=bb, Cb=Cb, d0=d0)), None
                why.append("A%.0e" % ((13824 * d0 ** 6 * t * t) / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2)))
            else: why.append("A:B")
        if U3 and zL and lDN > 0 and lq1 > 0:
            r = cdiv(s.u_m * t, lDN); bb = t + cdiv(s.mu2p * r * s.u_c3, lv * t); M = s.u_A22 * uq2 * s.uS ** 2 + s.u_m * uv ** 2 * t; a = cdiv(U3 * (s.fb * la3 * lq1 * t * t + s.w2p * M), la3 * lq1 * t ** 3); Bk = s.lS ** 3 * la2 ** 3 * zL - uv ** 3 * U3 * t ** 3
            if Bk > 0:
                d0 = lw1 * lDN * Bk // max(1, ua3 * uq1 * s.u_c3 * t ** 5)
                if fin(a, bb, d0): return ("B", dict(U3=U3, zL=zL, r=r, a=a, b=bb, Cb=Cb, d0=d0)), None
                why.append("B%.0e" % ((13824 * d0 ** 6 * t * t) / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2)))
            else: why.append("B:B")
        if U2 and U3 and lq2 > 0:
            eb, Nb = s.up(s.e), s.up(s.n); lA2 = par["A2"][1]; uA2, uA3 = par["A2"][0], par["A3"][0]; lA3 = par["A3"][1]; SB = cdiv(uv * (ua3 * s.uS * U2 * uq1 + ua2 * U3 * uq2 * t), t ** 4); k1 = isq(cdiv(SB ** 2 * eb ** 3 * Nb, s.lS ** 2 * t * t)) + 1
            if k1 < lA2:
                cn = cdiv(uA3 * t, lA2 - k1); g = C.sub(mul(b["A2"], b["A3"]), v2); lg = s.lo(g); dl = (lA3 * lg * t ** 3 - uA2 * uA3 * cn * eb * t - s.up(s.o2) * uv ** 2 * k1 * cn) // t ** 4
                if dl > 0:
                    zc = isq(t ** 5 // cn ** 3); r = cdiv(k1 * cn * uA2, dl * t); Bk = la3 ** 3 * zc * t ** 3 - uv ** 3 * U2 * eb ** 3
                    if Bk > 0:
                        d0 = lw1 * s.lS * dl * Bk // max(1, ua2 * uq2 * s.u_c3 * uA2 * eb ** 2 * t ** 3); bb = t + cdiv(s.mu3p * r * s.u_c3, lv * t); a = aA(U2)
                        if fin(a, bb, d0): return ("N", dict(U2=U2, U3=U3, SB=SB, k1=k1, cn=cn, dl=dl, zc=zc, r=r, a=a, b=bb, Cb=Cb, d0=d0)), None
                        why.append("N%.0e" % ((13824 * d0 ** 6 * t * t) / max(1, (t + 9 * d0) * Cb ** 3 * (a * t + bb * d0) ** 2)))
                    else: why.append("N:B")
                else: why.append("N:dl")
            else: why.append("N:k1")
        return None, " ".join(why) or "u"
    def small_v(s):
        t = T(); b = s.b; mul, sq = s.o.mul, s.o.sq; ur = s.up(s.rho); uv = int(round((ur * t * t) ** (1 / 3))) + 1
        while uv ** 3 < ur * t * t: uv += 1 + uv // 1000
        g12 = s.lo(mul(s.o2, mul(b["A2"], s.s2))) * t - s.up(s.o2) * cdiv(uv * uv, 1); g13 = s.lo(mul(s.o3, b["A3"])) * t - s.up(s.o3) * uv * uv // t * 1 if False else s.lo(mul(s.o3, b["A3"])) * t - cdiv(s.up(s.o3) * uv * uv, t); g12 = s.lo(mul(s.o2, mul(b["A2"], s.s2))) * t - cdiv(s.up(s.o2) * uv * uv, t)
        l12, l13 = g12 // t, g13 // t
        if l12 <= 0 or l13 <= 0 or s.l_m <= 0 or s.u23 <= 0: return None
        U2, U3 = root4up(t ** 10, l12 ** 6), root4up(t ** 10, l13 ** 6); zL = isq(t ** 5 // s.u23 ** 3); uq1 = s.up(mul(s.A22, s.s2)) + cdiv(uv * uv, t); uq2 = s.u_A32 + cdiv(uv * uv, t); par = s.par
        if uv * (par["a3"][0] * s.uS * U2 * uq1 + par["a2"][0] * U3 * uq2 * t) < s.lS * zL * s.l_m * t * t: return ("V", dict(uv=uv, l12=l12, l13=l13, U2=U2, U3=U3, zL=zL, sl=s.lS, ml=s.l_m))
        return None
def roots(): t = T(); return [((-t // 2, t // 2), t // 2), ((t // 2, t // 2), t // 2)]
def cover(K, b, s1, maxd, stat, fails, z=(0, 0), h=None, depth=0, box=1):
    if h is None: h = T()
    x, y = z; ax, ay = max(abs(x) - h, 0), max(abs(y) - h, 0); r2 = ax * ax + ay * ay
    if r2 > T() ** 2: stat["out"] = stat.get("out", 0) + 1; return
    if (abs(x) + h) ** 2 + (abs(y) + h) ** 2 <= int(s1 * T()) ** 2: stat["end"] = stat.get("end", 0) + 1; return
    why = "size"
    if h <= T() // 8:
        c = Cell(K, b, (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0)), h); stat["tried"] = stat.get("tried", 0) + 1
        w = c.small_v()
        if w: stat["ok"] = stat.get("ok", 0) + 1; stat["V"] = stat.get("V", 0) + 1; return
        if c.v0 is not None:
            r = [c.branch(k) for k in range(3)]
            if all(q[0] for q in r):
                stat["ok"] = stat.get("ok", 0) + 1; k = "".join(q[0][0] for q in r); stat[k] = stat.get(k, 0) + 1; stat["d%d" % depth] = stat.get("d%d" % depth, 0) + 1; return
            why = "; ".join("%d:%s" % (i, q[1]) for i, q in enumerate(r) if not q[0])
        else: why = "cbrt"
    if depth >= maxd: fails.append((x / T(), y / T(), h / T(), why)); return
    for sx in (-1, 1):
        for sy in (-1, 1): cover(K, b, s1, maxd, stat, fails, (x + sx * h // 2, y + sy * h // 2), h // 2, depth + 1)
