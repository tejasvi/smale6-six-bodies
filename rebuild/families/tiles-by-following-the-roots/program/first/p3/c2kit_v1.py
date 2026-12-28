#!/usr/bin/env python3
"""program text"""
import sys, os, math, time
G = TK = mp = None
from fractions import Fraction


def setup(kit, P=256, K=6):
    global G, TK, mp, cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg
    for d in (os.path.join(kit, "rt", "struct_src"), os.path.join(kit, "struct", "pylib")): sys.path.insert(0, d)
    import mpmath as mp_; import gen_c41_canary as G_
    mp = mp_; G = G_; TK = G.TK
    from tra1_mirror import cb_up as a, cb_lo2 as b, cb_nz as c, cb_imNz as d, cb_reNeg as e
    cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg = a, b, c, d, e
    mp.mp.dps = int(P * 0.30103) + 35
    G.P = P; G.ONE = 1 << P; G.TWO_P = mp.mpf(2) ** P; G.W1C = mp.exp(2j * mp.pi / 3); G.SQRT3_HALF = math.isqrt(3 << (2 * (P - 1)))
    if K != G.K or True:
        G.K = K; G.M.KC = K; G.NGRID = K + 3; G.CHEB = [mp.cos((2 * i + 1) * mp.pi / (2 * G.NGRID)) for i in range(G.NGRID)]
        if G.NGRID % 2 == 1: G.CHEB[G.NGRID // 2] = mp.mpf(0)
        G.GRID = sorted([(u, v) for u in G.CHEB for v in G.CHEB], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1]))
        G.MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
        A = mp.matrix([[u ** a * v ** b for a, b in G.MONO] for u, v in G.GRID]); G._A = A; G.PINV = (A.T * A) ** -1 * A.T
    return G


D00 = (0, 0, [])
noE = lambda f: (f[0], f[1], 0)
def bm0(bm): return {k: (noE(v) if isinstance(v, tuple) else v) for k, v in bm.items()}
def ptv(a): return mp.mpc(a[0] - a[1], a[2] - a[3]) / G.TWO_P


def poly_val(f, X, Y):
    r = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row):
            if a != (0, 0, 0, 0): r += ptv(a) * X ** (d - j) * Y ** j
    return r


class PolyTab:
    """values of polynomials at the grid points (powers of X, Y computed once)"""
    def __init__(s, h, K):
        s.pw = []
        for gu, gv in G.GRID:
            X, Y = gu * h, gv * h; s.pw.append([[X ** (d - j) * Y ** j for j in range(d + 1)] for d in range(K + 1)])
    def at(s, f, gi):
        r = mp.mpc(0); pw = s.pw[gi]
        for d, row in enumerate(f[0]):
            for j, a in enumerate(row): r += ptv(a) * pw[d][j]
        return r


def series_root(b, rt, K):
    """b = bm0(base model); Newton in truncated series, order 1, 3, 7, ... up to K; returns polynomials s, v, u12, u13, u23"""
    s0, v0, a0, b0, c0 = rt; s = TK.tk_ofPt(G.ptc(s0)); ords = [K]
    while ords[0] > 1: ords.insert(0, ords[0] // 2)
    def parts(Kv, s):
        rho = G.eval_rhoS(Kv, D00, b, s); v = noE(G.make_cbrt_cand(Kv, noE(rho), v0))
        u = [noE(G.make_rsqrt_cand(Kv, noE(T), x)) for T, x in ((G.eval_T12(Kv, D00, b, s, v), a0), (G.eval_T13(Kv, D00, b, v), b0), (G.eval_T23(Kv, D00, b, s), c0))]
        return v, u
    for Kv in ords:
        v, u = parts(Kv, s); ew = noE(G.eval_EwClean(Kv, D00, b, s, v, *u)); dw = G.eval_EwSlope(Kv, D00, b, s, v, *u)
        if dw is None: return None
        inv = G.make_inv_cand(Kv, D00, noE(dw)); s = noE(TK.tk_sub(s, TK.tk_mul(G.P, Kv, D00, inv, ew)))
    v, u = parts(K, s); return (s, v, *u)


def newton_num(bn, q, it=2):
    s, v, a, b, c = q
    for _ in range(it):
        u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])); v = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - v))
        ew, dw, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], a, b, c); s = s - ew / dw
    u_ = mp.cbrt(-(bn["mu2"] * bn["A2"] * s ** 3 + bn["mu3"] * bn["A3"])); v = min([u_ * G.W1C ** k for k in range(3)], key=lambda z: abs(z - v))
    _, _, a, b, c = G.eval_num(s, v, bn["mu2"], bn["mu3"], bn["a2"], bn["a3"], bn["A2"], bn["A3"], bn["sg3"], a, b, c)
    return (s, v, a, b, c), abs(ew / dw)


def grid_root(ser, BN, tab, dps=70):
    """root values at all grid points; BN = base numbers there"""
    out = []; worst = mp.mpf(0)
    with mp.workdps(dps):
        for gi in range(len(G.GRID)):
            q, st = newton_num(BN[gi], tuple(tab.at(f, gi) for f in ser)); out.append(q); worst = max(worst, st)
    return out, worst


# ---------------------------------------------------------------- mirrors of the Lean checkers
class Ops:
    def __init__(s, Kv, D): s.K, s.D = Kv, D
    def mul(s, a, b): return TK.tk_mul(G.P, s.K, s.D, a, b)
    def sq(s, a): return TK.tk_mul(G.P, s.K, s.D, a, a)
    def cu(s, a): return TK.tk_mul(G.P, s.K, s.D, a, TK.tk_mul(G.P, s.K, s.D, a, a))
add = lambda a, b: TK.tk_add(a, b)
sub = lambda a, b: TK.tk_sub(a, b)
neg = lambda a: TK.tk_neg(a)
cst = lambda n: TK.tk_cst(G.P, False, n)
tkc = lambda z: TK.tk_ofPt(G.ptc(z))


def eval_main2(Kv, D, bm, ka, s, v):
    o = Ops(Kv, D); mul, sq, cu = o.mul, o.sq, o.cu; one = cst(1); A2, A3, m2, m3 = bm["A2"], bm["A3"], bm["mu2"], bm["mu3"]
    s2 = sq(s); v2 = sq(v); A22 = sq(A2); A32 = sq(A3); o3 = sub(one, A3); A2s2 = mul(A2, s2); A22s2 = mul(A22, s2)
    k1 = mul(cu(mul(ka, sub(A2s2, v2))), mul(mul(cu(A3), sq(m3)), cu(sub(one, A2))))
    k2 = mul(cu(mul(ka, sub(A3, v2))), mul(mul(cu(A2), sq(m2)), o3))
    k3 = mul(cu(mul(ka, sub(A3, A2s2))), sub(A2, A3))
    e1 = mul(mul(o3, m2), sub(A32, A22s2))
    e2 = sub(add(neg(mul(mul(mul(o3, m2), A22), v2)), mul(mul(mul(A3, A2), add(add(one, m2), m3)), sub(v2, A32))), mul(mul(mul(A3, o3), A2), add(A3, mul(m3, v2))))
    e3 = mul(mul(mul(mul(m2, m3), A3), mul(sub(A2, A3), sub(A3, one))), sub(A22s2, v2))
    B = mul(mul(k1, k3), sq(mul(mul(m2, A2), e2))); A = mul(mul(k1, k2), sq(e1)); C = mul(mul(k2, k3), sq(mul(A3, e3))); vC = mul(v2, C)
    return add(sub(sq(mul(v2, B)), mul(mul(cst(2), mul(s2, v2)), mul(B, add(A, vC)))), sq(mul(s2, sub(A, vC))))


def main_num(bn, ka, s, v):
    A2, A3, m2, m3 = bn["A2"], bn["A3"], bn["mu2"], bn["mu3"]; s2 = s * s; v2 = v * v
    k1 = (ka * (A2 * s2 - v2)) ** 3 * (A3 ** 3 * m3 ** 2 * (1 - A2) ** 3); k2 = (ka * (A3 - v2)) ** 3 * (A2 ** 3 * m2 ** 2 * (1 - A3)); k3 = (ka * (A3 - A2 * s2)) ** 3 * (A2 - A3)
    e1 = (1 - A3) * m2 * (A3 ** 2 - A2 ** 2 * s2); e2 = -(1 - A3) * m2 * A2 ** 2 * v2 + A3 * A2 * (1 + m2 + m3) * (v2 - A3 ** 2) - A3 * (1 - A3) * A2 * (A3 + m3 * v2)
    e3 = m2 * m3 * A3 * (A2 - A3) * (A3 - 1) * (A2 ** 2 * s2 - v2); B = k1 * k3 * (m2 * A2 * e2) ** 2; A = k1 * k2 * e1 ** 2; C = k2 * k3 * (A3 * e3) ** 2
    return (v2 * B) ** 2 - 2 * s2 * v2 * B * (A + v2 * C) + (s2 * (A - v2 * C)) ** 2


def _mpxy(d, k, m):
    while k > 0: m = G.cdivP(G.P, m * d); k -= 1
    return m
def _hrad(dx, dy, d, A):
    if not A: return 0
    a = A[0]; u = cb_up((a[0], a[1], a[2], a[3], 0))
    if d == 0: return u
    return _mpxy(dx, d, u) + G.cdivP(G.P, _hrad(dx, dy, d - 1, A[1:]) * dy)
def to_xy(D, f):
    c = TK.cen(f)
    if f[1]: r = TK.cbRad(G.P, D, f)
    else: r = sum(_hrad(D[0], D[1], 1 + i, A) for i, A in enumerate(f[0][1:] if f[0] else [])) + f[2]
    return (c[0], c[1], c[2], c[3], r)
up = lambda D, f: cb_up(to_xy(D, f))
lo2 = lambda D, f: cb_lo2(to_xy(D, f))
tcb = lambda D, f: TK.tk_toCB(G.P, D, f)


def node_val(K, D, bm, z, vCand, nT):
    """nodeNX2"""
    o = Ops(K, D); mul = o.mul; n0, n1, n2, ka, kb, kc = nT; v = G.cert_cbrt(K, D, G.eval_rhoS(K, D, bm, z), vCand)
    if v is None: return None
    return mul(mul(mul(n0, eval_main2(K, D, bm, ka, z, v)), mul(n1, eval_main2(K, D, bm, kb, z, mul(G.tk_omg(), v)))), mul(n2, eval_main2(K, D, bm, kb, z, mul(G.tk_omg2(), v))))


def node_prod(K, D, sg3, bm, z, zs, nus, kc):
    """start12 and nodeProd2"""
    o = Ops(K, D); mul = o.mul
    if sg3: acc = kc
    else: acc = o.sq(o.sq(o.cu(mul(kc, sub(z, bm["a3OverA2"])))))
    for a, nu in zip(zs, nus):
        acc = mul(acc, sub(z, a))
        if nu is not None: acc = mul(acc, nu)
    return acc


def node_W(K, D, z, facs, aT):
    o = Ops(K, D); acc = aT
    for f in facs: acc = o.mul(acc, sub(o.sq(sub(z, f["c"])), f["d"]) if f["two"] else sub(z, f["c"]))
    return acc


def node_row(K, D, sg3, bm, n, zs, nus, nT, aT, facs):
    """smallest dl that checkNode2 accepts, and relative size of the row error"""
    N = node_val(K, D, bm, n["z"], n["vCand"], nT)
    if N is None: return None, "node cube root"
    o = Ops(K, D); PP = o.mul(node_prod(K, D, sg3, bm, n["z"], zs, nus, nT[5]), n["inv"]); W = node_W(K, D, n["z"], facs, aT)
    U = up(D, sub(o.mul(N, n["inv"]), o.mul(PP, W))); L = lo2(D, PP)
    if not L > 0: return None, "node product"
    q = ((U << G.P) ** 2 + L - 1) // L; dl = math.isqrt(q); dl += (dl * dl < q)
    return dl, dl / max(1, math.isqrt(lo2(D, W)))


def loc_cert(K, D, facs, nodes, dls, aT):
    """mirror of checkCLLoc: lss, radii, amin; returns (ok, lss, radii, amin, worst quotient lhs / rhs)"""
    P = G.P; m = len(nodes); amin = math.isqrt(lo2(D, aT)); dn = {}
    def d2(a, b, ka, kb):
        if (ka, kb) not in dn: f = sub(a, b); c = to_xy(D, f); dn[(ka, kb)] = (cb_up(c), math.isqrt(cb_lo2(c)))
        return dn[(ka, kb)]
    zz = [[d2(nodes[j], nodes[i], ("n", j), ("n", i))[1] if i != j else 0 for i in range(m)] for j in range(m)]
    gz = [[d2(f["g"], nodes[i], ("g", t), ("n", i))[0] for i in range(m)] for t, f in enumerate(facs)]
    gg = [[math.isqrt(lo2(D, sub(c["g"], f["g"]))) for f in facs] for c in facs]; lss = [[zz[j][i] for i in range(m) if i != j] for j in range(m)]
    if any(0 in l for l in lss): return False, None, None, 0, "nodes meet"
    radii = []; worst = 0
    for ci, c in enumerate(facs):
        Rv = [max(f["R"], gg[ci][t] // 2) for t, f in enumerate(facs)]; rhs = G.ONE; flat = []
        for t, (f, R) in enumerate(zip(facs, Rv)):
            mu = up(D, sub(f["c"], f["g"]))
            if not mu < R: return False, None, None, 0, "centre"
            if f["two"]:
                d = up(D, f["d"]) << P
                if not d < (R - mu) ** 2: return False, None, None, 0, "pair larger than its disc"
                rhs = rhs * ((R - mu) ** 2 - d) // (R * R); flat += [(t, R), (t, R)]
            else: rhs = rhs * (R - mu) // R; flat.append((t, R))
        lhs = 0
        for j in range(m):
            lam = G.ONE
            for (t, R), i in zip(flat, [i for i in range(m) if i != j]): lam = ((lam * (R + gz[t][i])) << P) // (R * zz[j][i]) + 1
            lhs += ((dls[j] * lam) >> P) + 1
        q = lhs / max(1, (amin * rhs) >> P); worst = max(worst, q); radii.append(Rv)
        if not lhs < (amin * rhs) >> P: return False, None, None, 0, "location %d: %.2e" % (ci, q)
    return True, lss, radii, amin, worst


def cell_dev(D0, h): return (D0[0], D0[1], [((1449 * h) >> 10) + 1])


def cell_try(Kv, D0, bmC, org, z, h, vguess):
    """mirror of checkCell2; returns certificate or reason"""
    P = G.P; D = cell_dev(D0, h); o = Ops(Kv, D); mul, sq, cu = o.mul, o.sq, o.cu; s = add(org, TK.tk_ofPt(z)); s = add(s, ([], [(1 << P, 0, 0, 0)], 0)); val = lambda f: ptv(TK.cen(f))
    def rs(T):
        w = val(T)
        if w == 0: return None, None
        c = G.make_rsqrt_cand(Kv, T, 1 / mp.sqrt(w)); return c, G.cert_rsqrt(Kv, D, T, c)
    rho = G.eval_rhoS(Kv, D, bmC, s); w = val(rho)
    if w == 0: return None, "v0"
    c0 = mp.cbrt(w); c0 = min([c0 * G.W1C ** k for k in range(3)], key=lambda x: abs(x - vguess)); vC = G.make_cbrt_cand(Kv, rho, c0); v0 = G.cert_cbrt(Kv, D, rho, vC)
    if v0 is None: return None, "v"
    A2, A3, a2, a3 = bmC["A2"], bmC["A3"], bmC["a2"], bmC["a3"]; A22 = sq(A2); A32 = sq(A3); s2 = sq(s); T23 = G.eval_T23(Kv, D, bmC, s); c23, u23 = rs(T23)
    if u23 is None: c23 = None
    e0A = mul(s, sub(A32, mul(A22, s2))); A = mul(e0A, cu(u23)) if u23 is not None else None; brs = []; st = []
    def big(a, b, p, T):
        ss = cb_up(tcb(D, a)) + cb_up(tcb(D, b)); t = cb_up(tcb(D, T)); return ss * ss * (t * (t * t)) < cb_lo2(tcb(D, p)) << (3 * P)
    for m, om in enumerate((None, G.tk_omg(), G.tk_omg2())):
        v = v0 if om is None else mul(om, v0); v2 = sq(v); T12 = G.eval_T12(Kv, D, bmC, s, v); T13 = G.eval_T13(Kv, D, bmC, v); (c12, u12), (c13, u13) = rs(T12), rs(T13)
        e0B = mul(mul(a3, mul(v, s)), sub(mul(A22, s2), v2)); e0C = mul(mul(a2, v), sub(A32, v2))
        B = mul(e0B, cu(u12)) if u12 is not None else None; C = mul(e0C, cu(u13)) if u13 is not None else None
        if u23 is not None and u12 is not None and u13 is not None:
            den = mul(mul(a2, sub(A32, v2)), G.eval_N3h(Kv, D, bmC, s, v)); w3 = val(den); c3 = ([[(0, 0, 0, 0)]], [], 0); i3 = None
            if w3 != 0: c3 = G.make_inv_cand(Kv, D, den); i3 = G.cert_inv(Kv, D, den, c3)
            fac = mul(mul(s, mul(A2, A3)), G.eval_DeltaNh(Kv, D, bmC, s, v)); v3 = cu(v); xc = mul(cu(a3), cu(u23)); ks = []
            for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                e = add(A, B) if t12 > 0 else sub(A, B); e = sub(e, C) if t13 > 0 else add(e, C)
                if cb_nz(tcb(D, e)): ks.append("ew"); continue
                if i3 is not None and cb_imNz(tcb(D, mul(mul(fac, sub(mul(v3, cu(u12 if t12 > 0 else neg(u12))), xc)), i3))): ks.append("im"); continue
                ks = None; break
            if ks is not None: brs.append(("pats", c12, c13, c3, ks)); st.append("".join(k[0] for k in ks)); continue
        if u12 is not None and u13 is not None and big(B, C, e0A, T23): brs.append(("big23", c12, c13)); st.append("b23"); continue
        if u23 is not None and u13 is not None and big(A, C, e0B, T12): brs.append(("big12", c13)); st.append("b12"); continue
        if u23 is not None and u12 is not None and big(A, B, e0C, T13): brs.append(("big13", c12)); st.append("b13"); continue
        return None, "branch %d u %s" % (m, "".join("01"[x is not None] for x in (u12, u13, u23)))
    return dict(vC=vC, c23=c23, br=brs, st=st), None


def cell_tree(Kv, D0, bmC, org, R, z, h, vguess, depth, maxd):
    dx, dy = z[0] - z[1], z[2] - z[3]; ax, ay = max(abs(dx) - h, 0), max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    c, why = cell_try(Kv, D0, bmC, org, z, h, vguess)
    if c is not None: return ("kill", c)
    if depth >= maxd or h % 2: return ("FAIL", why)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re, im = dx + sx * h2, dy + sy * h2; t = cell_tree(Kv, D0, bmC, org, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, vguess, depth + 1, maxd)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)


# ---------------------------------------------------------------- certificate of one leaf
def pair_up(cen):
    n = len(cen); D = [[abs(a - b) for b in cen] for a in cen]; left = set(range(n)); out = []
    for d, i, j in sorted((D[i][j], i, j) for i in range(n) for j in range(i)):
        if i in left and j in left:
            third = min([min(D[i][k], D[j][k]) for k in range(n) if k not in (i, j)] or [mp.mpf(1)])
            if d < third / 3: out.append((i, j)); left -= {i, j}
    return out + [(i,) for i in sorted(left)]


def cluster_leaf(E, uc, vc, hc, sg3, use_tv, u0p, v0p, D, bcc, bm, ancs, vals, BN, tab, Kc=4, log=print, maxd=3, blk=8):
    """vals[i][gi] = (s, v, u12, u13, u23) of the deferred roots at the grid points; ancs = the emitter's list (u0, v0, sC, radS, cb)"""
    t0 = time.time(); K = G.K; P = G.P; n = 120 if sg3 else 108
    if len(ancs) + len(vals) != n: return None, "count %d + %d" % (len(ancs), len(vals))
    ng = len(G.GRID); prs = pair_up([v[0][0] for v in vals]); fit = lambda f: G.fit_tk([f(g) for g in range(ng)], hc); facs = []
    for p in prs:
        if len(p) == 2:
            i, j = p; c = fit(lambda g: (vals[i][g][0] + vals[j][g][0]) / 2); d = fit(lambda g: ((vals[i][g][0] - vals[j][g][0]) / 2) ** 2)
            hd = max(abs(vals[i][g][0] - vals[j][g][0]) / 2 for g in range(ng)); facs.append(dict(two=True, c=c, d=d, g=c, hd=hd, idx=p, v=(vals[i][0][1] + vals[j][0][1]) / 2, c0=(vals[i][0][0] + vals[j][0][0]) / 2))
        else: i = p[0]; c = fit(lambda g: vals[i][g][0]); facs.append(dict(two=False, c=c, d=TK.TK0, g=c, hd=mp.mpf(0), idx=p, v=vals[i][0][1], c0=vals[i][0][0]))
    bn0 = BN[0]
    for f in facs:
        nb = min([abs(f["c0"] - g["c0"]) for g in facs if g is not f] + [mp.mpf("0.1")])
        T = [bn0["A2"] * f["c0"] ** 2 - f["v"] ** 2, bn0["A3"] - f["v"] ** 2, bn0["A3"] - bn0["A2"] * f["c0"] ** 2]; dv = abs(bn0["mu2"] * bn0["A2"] * f["c0"] ** 2 / f["v"] ** 2)
        dT = [abs(2 * bn0["A2"] * f["c0"]) + 2 * abs(f["v"]) * dv, 2 * abs(f["v"]) * dv, abs(2 * bn0["A2"] * f["c0"])]; sg = min(abs(a) / b for a, b in zip(T, dT))   # distance to T = 0 to first order
        f["nb"] = nb; f["sing"] = sg; f["Rf"] = min(max(3 * f["hd"], min(nb, sg) / 40), min(nb, sg) / 5); f["R"] = (int(f["Rf"] * G.TWO_P) >> 6) << 6
        if f["two"] and f["Rf"] < 1.3 * f["hd"]: return None, "pair %s too wide: half distance %s, neighbour %s, singular %s" % (f["idx"], mp.nstr(f["hd"], 3), mp.nstr(nb, 3), mp.nstr(sg, 3))
    # nodes: two next to every pair, one next to every single root, one more at the last factor
    nodes = []
    for k, f in enumerate(facs):
        m = (2 if f["two"] else 1) + (1 if k == len(facs) - 1 else 0)
        for i in range(m): nodes.append(dict(f=f, off=2 * f["Rf"] * mp.exp(2j * mp.pi * (mp.mpf(i) / m + mp.mpf("0.11"))), v0=f["v"]))
    for nd in nodes: nd["z"] = add(nd["f"]["c"], tkc(nd["off"]))
    # ancestors at this box
    zs = []
    for (au0, av0, aC, aR, _) in ancs:
        sh = E.shift_poly_lean(K, D, aC, E.pt_sub(u0p, au0), E.pt_sub(v0p, av0)); zs.append(G.drop_order(K, D, (sh[0], [], aR + sh[2])))
    # normalisers from the centre
    r0 = bn0["a3"] / bn0["a2"]; zc = facs[0]["c0"]; wv = G.W1C; z0 = facs[0]["c0"] + nodes[0]["off"]; T23 = abs(bn0["A3"] - bn0["A2"] * zc ** 2)
    kan = 1 / T23; kbn = 1 / abs(bn0["A3"])
    def vnum(bn, z, vg): c = mp.cbrt(-(bn["mu2"] * bn["A2"] * z ** 3 + bn["mu3"] * bn["A3"])); return min([c * wv ** k for k in range(3)], key=lambda x: abs(x - vg))
    v0 = vnum(bn0, z0, facs[0]["v"]); n0n, n1n, n2n = 1 / abs(main_num(bn0, kan, z0, v0)), 1 / abs(main_num(bn0, kbn, z0, wv * v0)), 1 / abs(main_num(bn0, kbn, z0, wv ** 2 * v0)); kcn = 1 / abs(zc - r0) if not sg3 else mp.mpf(1)
    nT = [tkc(x) for x in (n0n, n1n, n2n, kan, kbn, kcn)]; nTv = [ptv(TK.cen(x)) for x in nT]
    zg = [[tab.at(z, g) for z in zs] for g in range(ng)]; nus = [None] * len(zs); nuv = []
    for l in range(0, len(zs), blk):
        hi = min(len(zs), l + blk); q = mp.mpf(1)
        for i in range(l, hi): q *= abs(zc - zg[0][i])
        nus[hi - 1] = tkc(1 / q); nuv.append(ptv(TK.cen(nus[hi - 1])))
    nup = mp.mpf(1)
    for x in nuv: nup *= x
    if not zs: nup = mp.mpf(1)
    cN = nTv[0] * nTv[1] * nTv[2] * nTv[3] ** 12 * nTv[4] ** 24
    def PPn(g, z):
        q = (nTv[5] * (z - BN[g]["a3"] / BN[g]["a2"])) ** 12 if not sg3 else nTv[5]
        for a in zg[g]: q *= z - a
        return q * nup
    def Nn(g, z, vg): v = vnum(BN[g], z, vg); return nTv[0] * nTv[1] * nTv[2] * main_num(BN[g], nTv[3], z, v) * main_num(BN[g], nTv[4], z, wv * v) * main_num(BN[g], nTv[4], z, wv ** 2 * v)
    fg = [[(tab.at(f["c"], g), tab.at(f["d"], g)) for f in facs] for g in range(ng)]
    def Wn(g, z):
        q = mp.mpf(1)
        for f, (c, d) in zip(facs, fg[g]): q *= ((z - c) ** 2 - d) if f["two"] else (z - c)
        return q
    pre = [[None] * ng for _ in nodes]
    for a, nd in enumerate(nodes):
        fi = facs.index(nd["f"])
        for g in range(ng): z = fg[g][fi][0] + nd["off"]; pre[a][g] = (z, PPn(g, z))
        nd["inv"] = fit(lambda g: 1 / pre[a][g][1])
    vfg = [[vals[f["idx"][0]][g][1] for f in facs] for g in range(ng)]
    def aval(g):
        a = 0; f = facs[0]; z, pp = pre[0][g]; return Nn(g, z, vfg[g][0]) / (pp * Wn(g, z))
    aT = fit(aval)
    for nd in nodes: nd["vCand"] = G.make_cbrt_cand(K, G.eval_rhoS(K, D, bm, nd["z"]), vnum(bn0, nd["f"]["c0"] + nd["off"], nd["f"]["v"]))
    dls = []; rel = []
    for nd in nodes:
        dl, r = node_row(K, D, sg3, bm, nd, zs, nus, nT, aT, facs)
        if dl is None: return None, r
        nd["dl"] = dl; dls.append(dl); rel.append(r)
    ok, lss, radii, amin, q = loc_cert(K, D, facs, [nd["z"] for nd in nodes], dls, aT); t1 = time.time()
    log("    [C2] %d ancs, %d pairs + %d single, row errors %s, location %s, %.1fs" % (len(ancs), sum(f["two"] for f in facs), sum(not f["two"] for f in facs), " ".join("%.0e" % r for r in rel), ("%.1e" % q) if ok else q, t1 - t0))
    if not ok: return None, "location"
    bmC = {k: (G.drop_order(Kc, D, x) if isinstance(x, tuple) else x) for k, x in bm.items()}; trees = []
    for f in facs:
        t = cell_tree(Kc, D, bmC, G.drop_order(Kc, D, f["g"]), f["R"], (0, 0, 0, 0), f["R"], f["v"], 0, maxd)
        if t[0] == "FAIL": return None, "cell %s: %s" % (f["idx"], t[1])
        trees.append(t)
    log("    [C2] cells %s, %.1fs" % (" ".join((t[1]["st"][0] + "/" + t[1]["st"][1] + "/" + t[1]["st"][2]) if t[0] == "kill" else t[0] for t in trees), time.time() - t1))
    return dict(kind="cluster2", u0=u0p, v0=v0p, dx=D[0], dy=D[1], bc=bcc, Kc=Kc, K=K, facs=facs, nodes=nodes, nT=nT, nus=nus, aT=aT, amin=amin, lss=lss, radii=radii, trees=trees, sg3=sg3, use_tv=use_tv), None


# ---------------------------------------------------------------- Lean text
def fpt(a):
    rp, rq, ip, iq = a
    if rq == 0 and iq == 0: return "(p00 %d %d)" % (rp, ip)
    if rq == 0 and ip == 0: return "(p01 %d %d)" % (rp, iq)
    if rp == 0 and iq == 0: return "(p10 %d %d)" % (rq, ip)
    if rp == 0 and ip == 0: return "(p11 %d %d)" % (rq, iq)
    return "(Pt.mk %d %d %d %d)" % (rp, rq, ip, iq)
def ftk(f):
    co = "[" + ",".join("[" + ",".join(fpt(a) for a in r) + "]" for r in f[0]) + "]"
    if not f[1] and f[2] == 0: return "(tk0 %s)" % co
    return "(TK.mk %s [%s] %d)" % (co, ",".join(fpt(a) for a in f[1]), f[2])
def flist(xs, f): return "[" + ",".join(f(x) for x in xs) + "]"
def fnl(xs): return "[" + ",".join(str(x) for x in xs) + "]"
def fbr(b):
    if b[0] == "pats": return "(BrCert.pats %s %s %s %s)" % (ftk(b[1]), ftk(b[2]), ftk(b[3]), " ".join("PatKill." + k for k in b[4]))
    if b[0] == "big23": return "(BrCert.big23 %s %s)" % (ftk(b[1]), ftk(b[2]))
    return "(BrCert.%s %s)" % (b[0], ftk(b[1]))
def fcell(c): return "(CellCert.mk %s %s %s)" % (ftk(c["vC"]), "none" if c["c23"] is None else "(some %s)" % ftk(c["c23"]), " ".join(fbr(b) for b in c["br"]))
def ftree(t):
    if t[0] == "out": return "CellTree.out"
    if t[0] == "kill": return "(CellTree.kill %s)" % fcell(t[1])
    return "(CellTree.split %s)" % " ".join(ftree(x) for x in t[1])


def leaf_defs(L, nid, tag=""):
    """definitions of one leaf: u0, v0, dx, dy, bc are written by the caller as u0_<nid> ...; here facs, nodes, cl, trees"""
    o = []; b2 = lambda x: "true" if x else "false"
    for i, f in enumerate(L["facs"]): o.append("def f_%s_%d : PairFac := PairFac.mk %s %s %s %s %d" % (nid, i, b2(f["two"]), ftk(f["g"]), ftk(f["c"]), ftk(f["d"]), f["R"]))
    for i, n in enumerate(L["nodes"]): o.append("def n_%s_%d : NodeCert := NodeCert.mk %s %s %s %d" % (nid, i, ftk(n["z"]), ftk(n["vCand"]), ftk(n["inv"]), n["dl"]))
    o.append("def nus_%s : List (Option TK) := %s" % (nid, flist(L["nus"], lambda x: "none" if x is None else "some " + ftk(x))))
    o.append("def cl_%s : ClusterCert := ClusterCert.mk [] nus_%s %s %s %d [%s] [%s] %s %s" % (nid, nid, ftk(L["aT"]), flist(L["nT"], ftk), L["amin"],
        ",".join("f_%s_%d" % (nid, i) for i in range(len(L["facs"]))), ",".join("n_%s_%d" % (nid, i) for i in range(len(L["nodes"]))), flist(L["lss"], fnl), flist(L["radii"], fnl)))
    for i, t in enumerate(L["trees"]): o.append("def t_%s_%d : CellTree := %s" % (nid, i, ftree(t)))
    return o
