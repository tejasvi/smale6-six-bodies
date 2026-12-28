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


def attach(G_):
    """use inside the emitter's process: takes its number kit (gen_c41_canary) as it is (P, order and all globals stay); no setup call"""
    global G, TK, mp, cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg
    import mpmath as mp_
    from tra1_mirror import cb_up as a, cb_lo2 as b, cb_nz as c, cb_imNz as d, cb_reNeg as e
    G = G_; TK = G_.TK; mp = mp_; cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg = a, b, c, d, e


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
            q, st = newton_num(BN[gi], tuple(tab.at(f, gi) for f in ser), 3); out.append(q); worst = max(worst, st / abs(q[0]))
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


def node_prod3(K, D, sg3, bm, z, zs, nus, kc):
    """start12 and nodeProd3: every block is normalised on its own before it meets the accumulator"""
    o = Ops(K, D); mul = o.mul; b = None
    acc = kc if sg3 else o.sq(o.sq(o.cu(mul(kc, sub(z, bm["a3OverA2"])))))
    for a, nu in zip(zs, nus):
        b = sub(z, a) if b is None else mul(b, sub(z, a))
        if nu is not None: acc = mul(acc, mul(b, nu)); b = None
    return acc if b is None else mul(acc, b)


class order:
    """with order(K): the globals of the number kit are those of Taylor order K; restored at the end (the emitter keeps its own order)"""
    NM = ("K", "NGRID", "CHEB", "GRID", "MONO", "_A", "PINV"); keep = {}
    def __init__(s, K): s.K = K
    def __enter__(s):
        s.old = {n: getattr(G, n) for n in order.NM if hasattr(G, n)}; s.kc = G.M.KC; K = s.K
        if K not in order.keep:
            n = K + 3; ch = [mp.cos((2 * i + 1) * mp.pi / (2 * n)) for i in range(n)]
            if n % 2 == 1: ch[n // 2] = mp.mpf(0)
            gr = sorted([(u, v) for u in ch for v in ch], key=lambda q: (q[0] ** 2 + q[1] ** 2, q[0], q[1])); mo = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
            A = mp.matrix([[u ** a * v ** b for a, b in mo] for u, v in gr]); order.keep[K] = dict(K=K, NGRID=n, CHEB=ch, GRID=gr, MONO=mo, _A=A, PINV=(A.T * A) ** -1 * A.T)
        for n, v in order.keep[K].items(): setattr(G, n, v)
        G.M.KC = K; return s
    def __exit__(s, *a):
        for n, v in s.old.items(): setattr(G, n, v)
        G.M.KC = s.kc


def node_W(K, D, z, facs, aT):
    o = Ops(K, D); acc = aT
    for f in facs: acc = o.mul(acc, sub(o.sq(sub(z, f["c"])), f["d"]) if f["two"] else sub(z, f["c"]))
    return acc


def node_row(K, D, sg3, bm, n, zs, nus, nT, aT, facs):
    """smallest dl that checkNode2 accepts, and relative size of the row error"""
    N = node_val(K, D, bm, n["z"], n["vCand"], nT)
    if N is None: return None, "node cube root"
    o = Ops(K, D); PP = o.mul(node_prod3(K, D, sg3, bm, n["z"], zs, nus, nT[5]), n["inv"]); W = node_W(K, D, n["z"], facs, aT)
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


def cluster_leaf(E, uc, vc, hc, sg3, use_tv, u0p, v0p, D, bcc, bm, ancs, vals, BN, tab, Kc=4, log=print, maxd=3, blk=8, Ks=None):
    """vals[i][gi] = (s, v, u12, u13, u23) of the deferred roots at the grid points; ancs = the emitter's list (u0, v0, sC, radS, cb). v2: all normalisers are polynomials in (X, Y)"""
    t0 = time.time(); K = G.K; P = G.P; n = 120 if sg3 else 108
    if len(ancs) + len(vals) != n: return None, "count %d + %d" % (len(ancs), len(vals))
    ng = len(G.GRID); RG = range(ng); prs = pair_up([v[0][0] for v in vals]); fit = lambda f: G.fit_tk([f(g) for g in RG], hc); on = lambda f: [tab.at(f, g) for g in RG]; facs = []
    for p in prs:
        if len(p) == 2:
            i, j = p; c = fit(lambda g: (vals[i][g][0] + vals[j][g][0]) / 2); d = fit(lambda g: ((vals[i][g][0] - vals[j][g][0]) / 2) ** 2)
            hd = max(abs(vals[i][g][0] - vals[j][g][0]) / 2 for g in RG); facs.append(dict(two=True, c=c, d=d, g=c, hd=hd, idx=p, v=(vals[i][0][1] + vals[j][0][1]) / 2, c0=(vals[i][0][0] + vals[j][0][0]) / 2))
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
        for i in range(m): nodes.append(dict(f=f, off=ptv(G.ptc(2 * f["Rf"] * mp.exp(2j * mp.pi * (mp.mpf(i) / m + mp.mpf("0.11"))))), v0=f["v"]))
    for nd in nodes: nd["z"] = add(nd["f"]["c"], tkc(nd["off"]))
    # ancestors at this box
    zs = []
    for (au0, av0, aC, aR, _) in ancs:
        sh = E.shift_poly_lean(Ks or K, D, aC, E.pt_sub(u0p, au0), E.pt_sub(v0p, av0)); zs.append(G.drop_order(K, D, (sh[0], [], aR + sh[2])))
    # normalisers: polynomials fitted over the box; from here on only the values of the fitted polynomials are used
    wv = G.W1C; one = mp.mpf(1); zg = [[tab.at(z, g) for z in zs] for g in RG]; fg = [[(tab.at(f["c"], g), tab.at(f["d"], g)) for f in facs] for g in RG]; zc = [fg[g][0][0] for g in RG]; r0 = [BN[g]["a3"] / BN[g]["a2"] for g in RG]
    def vnum(bn, z, vg): c = mp.cbrt(-(bn["mu2"] * bn["A2"] * z ** 3 + bn["mu3"] * bn["A3"])); return min([c * wv ** k for k in range(3)], key=lambda x: abs(x - vg))
    kap = fit(lambda g: 1 / (BN[g]["A3"] - BN[g]["A2"] * zc[g] ** 2)); kbp = fit(lambda g: 1 / BN[g]["A3"]); kcp = tkc(one) if sg3 else fit(lambda g: 1 / (zc[g] - r0[g])); kag, kbg, kcg = on(kap), on(kbp), on(kcp)
    z0 = [zc[g] + nodes[0]["off"] for g in RG]; vfg = [[vals[f["idx"][0]][g][1] for f in facs] for g in RG]; v0 = [vnum(BN[g], z0[g], vfg[g][0]) for g in RG]
    n0p, n1p, n2p = fit(lambda g: 1 / main_num(BN[g], kag[g], z0[g], v0[g])), fit(lambda g: 1 / main_num(BN[g], kbg[g], z0[g], wv * v0[g])), fit(lambda g: 1 / main_num(BN[g], kbg[g], z0[g], wv ** 2 * v0[g]))
    nT = [n0p, n1p, n2p, kap, kbp, kcp]; n0g, n1g, n2g = on(n0p), on(n1p), on(n2p); nus = [None] * len(zs); nup = [one] * ng
    for l in range(0, len(zs), blk):
        hi = min(len(zs), l + blk); q = [one] * ng
        for i in range(l, hi): q = [a * (zc[g] - zg[g][i]) for g, a in enumerate(q)]
        nus[hi - 1] = fit(lambda g: 1 / q[g]); w = on(nus[hi - 1]); nup = [a * b for a, b in zip(nup, w)]
    def PPn(g, z):
        q = (kcg[g] * (z - r0[g])) ** 12 if not sg3 else kcg[g]
        for a in zg[g]: q *= z - a
        return q * nup[g]
    def Nn(g, z, vg): v = vnum(BN[g], z, vg); return n0g[g] * n1g[g] * n2g[g] * main_num(BN[g], kag[g], z, v) * main_num(BN[g], kbg[g], z, wv * v) * main_num(BN[g], kbg[g], z, wv ** 2 * v)
    def Wn(g, z):
        q = one
        for f, (c, d) in zip(facs, fg[g]): q *= ((z - c) ** 2 - d) if f["two"] else (z - c)
        return q
    for nd in nodes:
        fi = facs.index(nd["f"]); nd["pp"] = [PPn(g, fg[g][fi][0] + nd["off"]) for g in RG]; nd["inv"] = fit(lambda g: 1 / nd["pp"][g])
    aT = fit(lambda g: Nn(g, z0[g], vfg[g][0]) / (nodes[0]["pp"][g] * Wn(g, z0[g])))
    for nd in nodes: nd["vCand"] = G.make_cbrt_cand(K, G.eval_rhoS(K, D, bm, nd["z"]), vnum(bn0, nd["f"]["c0"] + nd["off"], nd["f"]["v"]))
    dls = []; rel = []
    for nd in nodes:
        dl, r = node_row(K, D, sg3, bm, nd, zs, nus, nT, aT, facs)
        if dl is None: return None, r
        nd["dl"] = dl; dls.append(dl); rel.append(r)
    ok, lss, radii, amin, q = loc_cert(K, D, facs, [nd["z"] for nd in nodes], dls, aT); t1 = time.time()
    log("    [C2] %d ancs, %d pairs + %d single, radius / neighbour %s, row errors %s, location %s, %.1fs" % (len(ancs), sum(f["two"] for f in facs), sum(not f["two"] for f in facs), " ".join("%.0e/%.0e" % (f["Rf"], f["nb"]) for f in facs), " ".join("%.0e" % r for r in rel), ("%.1e" % q) if ok else q, t1 - t0))
    if not ok: return None, "location"
    trees = []; kcs = []; Kcs = (Kc,) if isinstance(Kc, int) else tuple(Kc); bmCs = {}
    for f in facs:
        for kc in Kcs:
            if kc not in bmCs: bmCs[kc] = {k: (G.drop_order(kc, D, x) if isinstance(x, tuple) else x) for k, x in bm.items()}
            t = cell_tree(kc, D, bmCs[kc], G.drop_order(kc, D, f["g"]), f["R"], (0, 0, 0, 0), f["R"], f["v"], 0, maxd)
            if t[0] != "FAIL": break
        if t[0] == "FAIL": return None, "cell %s: %s" % (f["idx"], t[1])
        trees.append(t); kcs.append(kc)
    cnt = lambda t: 1 if t[0] == "kill" else (0 if t[0] == "out" else sum(cnt(x) for x in t[1]))
    log("    [C2] cells %s, order %s, %.1fs" % (" ".join((t[1]["st"][0] + "/" + t[1]["st"][1] + "/" + t[1]["st"][2]) if t[0] == "kill" else "%d squares" % cnt(t) for t in trees), kcs, time.time() - t1))
    return dict(kind="cluster2", u0=u0p, v0=v0p, dx=D[0], dy=D[1], bc=bcc, Kc=kcs, K=K, Ks=Ks or K, facs=facs, nodes=nodes, nT=nT, nus=nus, aT=aT, amin=amin, lss=lss, radii=radii, trees=trees, sg3=sg3, use_tv=use_tv, loc=q, rel=rel), None


def make_leaf(E, node, trial=((3, 4, 4), (4, 8, 6), (6, 8, 6)), Kcs=(2, 3, 4), maxd=4, log=print):
    """node: uc, vc (mp numbers or strings), hexp, sg3, use_tv, ancs = [(u0, v0, sC, radS)] in the order of the Lean list, roots = [(s, v, u12, u13, u23)] at the centre.
    trial = (order of the rows, block length, order of the shift); the first that certifies is taken. Returns (leaf, None) or (None, reasons)"""
    uc, vc = mp.mpf(node["uc"]), mp.mpf(node["vc"]); hc = mp.mpf(2) ** -int(node["hexp"]); sg3, tv = node["sg3"], node["use_tv"]; ancs = [(a[0], a[1], a[2], a[3], None) for a in node["ancs"]]; why = []
    bn = E.base_mode_num(uc, vc, sg3, tv); rts = []
    for r in node["roots"]:
        q, st = newton_num(bn, r, 4); rts.append(q)
        if not abs(st) < abs(q[0]) * mp.mpf(10) ** -25: return None, ["root at %s does not converge" % mp.nstr(r[0], 8)]
    for K, blk, Ks in trial:
        t0 = time.time()
        with order(K):
            u0p, v0p, dx, dy, D, bcc, bm = (G.build_base_tv if tv else G.build_base_uv)(uc, vc, hc, sg3)
            for k, x in (("u0", u0p), ("v0", v0p), ("dx", dx), ("dy", dy)):
                if k in node and node[k] is not None and (tuple(node[k]) != tuple(x) if isinstance(x, (tuple, list)) else int(node[k]) != x): return None, ["box data differ: %s" % k]
            b = bm0(bm); tab = PolyTab(hc, K); BN = [E.base_mode_num(uc + gu * hc, vc + gv * hc, sg3, tv) for gu, gv in G.GRID]; vals = []; bad = None
            for q in rts:
                ser = series_root(b, q, K)
                if ser is None: bad = "slope"; break
                v, w = grid_root(ser, BN, tab); vals.append(v)
                if not w < mp.mpf(10) ** -20: bad = "follower step %s" % mp.nstr(w, 3); break
            if bad is None: L, bad = cluster_leaf(E, uc, vc, hc, sg3, tv, u0p, v0p, D, bcc, bm, ancs, vals, BN, tab, Kc=Kcs, log=log, maxd=maxd, blk=blk, Ks=Ks)
            if bad is None: L["seconds"] = time.time() - t0; return L, None
            why.append("order %d: %s (%.1fs)" % (K, bad, time.time() - t0)); log("    [C2] " + why[-1])
    return None, why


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
    if b[0] == "pats": return "(TTRFar1.CL2.BrCert.pats %s %s %s %s)" % (ftk(b[1]), ftk(b[2]), ftk(b[3]), " ".join("TTRFar1.CL2.PatKill." + k for k in b[4]))
    if b[0] == "big23": return "(TTRFar1.CL2.BrCert.big23 %s %s)" % (ftk(b[1]), ftk(b[2]))
    return "(TTRFar1.CL2.BrCert.%s %s)" % (b[0], ftk(b[1]))
def fcell(c): return "(TTRFar1.CL2.CellCert.mk %s %s %s)" % (ftk(c["vC"]), "none" if c["c23"] is None else "(some %s)" % ftk(c["c23"]), " ".join(fbr(b) for b in c["br"]))
def ftree(t):
    if t[0] == "out": return "TTRFar1.CL2.CellTree.out"
    if t[0] == "kill": return "(TTRFar1.CL2.CellTree.kill %s)" % fcell(t[1])
    return "(TTRFar1.CL2.CellTree.split %s)" % " ".join(ftree(x) for x in t[1])


def leaf_defs(L, nid, tag=""):
    """definitions of one leaf: u0, v0, dx, dy, bc are written by the caller as u0_<nid> ...; here facs, nodes, cl, trees"""
    o = []; b2 = lambda x: "true" if x else "false"
    for i, f in enumerate(L["facs"]): o.append("def f_%s_%d : TTRFar1.CL3.PairFac := TTRFar1.CL3.PairFac.mk %s %s %s %s %d" % (nid, i, b2(f["two"]), ftk(f["g"]), ftk(f["c"]), ftk(f["d"]), f["R"]))
    for i, n in enumerate(L["nodes"]): o.append("def n_%s_%d : TTRFar1.CL3.NodeCert := TTRFar1.CL3.NodeCert.mk %s %s %s %d" % (nid, i, ftk(n["z"]), ftk(n["vCand"]), ftk(n["inv"]), n["dl"]))
    o.append("def nus_%s : List (Option TK) := %s" % (nid, flist(L["nus"], lambda x: "none" if x is None else "some " + ftk(x))))
    o.append("def cl_%s : TTRFar1.CL3.ClusterCert := TTRFar1.CL3.ClusterCert.mk [] nus_%s %s %s %d [%s] [%s] %s %s" % (nid, nid, ftk(L["aT"]), flist(L["nT"], ftk), L["amin"],
        ",".join("f_%s_%d" % (nid, i) for i in range(len(L["facs"]))), ",".join("n_%s_%d" % (nid, i) for i in range(len(L["nodes"]))), flist(L["lss"], fnl), flist(L["radii"], fnl)))
    for i, t in enumerate(L["trees"]): o.append("def t_%s_%d : TTRFar1.CL2.CellTree := %s" % (nid, i, ftree(t)))
    return o


def fbase(bc): return "(BaseCert.mk %s)" % " ".join(ftk(bc[k]) for k in ("cbrtCand", "invSum", "invN1", "invN3", "invDenA3", "invA2"))


OPENS = "open TTR41CX.T1 Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps"


def leaf_lean(L, nid, nm, rows=5):
    """Lean text of one leaf. nm: names of the caller's terms: P, tv, sg3, s3h, u0, v0, dx, dy, ancs (text). Returns dict(defs = lines, checks = [(name, statement, proof)], term = proof term of
    BoxCovered P tv sg3 u0 v0 dx dy _ _ ancs). Definitions and checks need only TTRRow5.C2.OpsV3 (core Lean), the term needs TTRRow5.C2.LeafV3; all names carry the prefix c2x_<nid>"""
    x = "c2x_%s" % nid; b2 = lambda v: "true" if v else "false"; nf, nn = len(L["facs"]), len(L["nodes"]); o = []; ck = []; B = "%s %s %s %s %s %s" % (nm["tv"], nm["sg3"], nm["s3h"], nm["u0"], nm["v0"], "%s %s" % (nm["dx"], nm["dy"]))
    o.append("def %s_bc : BaseCert := %s" % (x, fbase(L["bc"])))
    for i, f in enumerate(L["facs"]): o.append("def %s_f%d : TTRFar1.CL3.PairFac := TTRFar1.CL3.PairFac.mk %s %s %s %s %d" % (x, i, b2(f["two"]), ftk(f["g"]), ftk(f["c"]), ftk(f["d"]), f["R"]))
    for i, n in enumerate(L["nodes"]): o.append("def %s_n%d : TTRFar1.CL3.NodeCert := TTRFar1.CL3.NodeCert.mk %s %s %s %d" % (x, i, ftk(n["z"]), ftk(n["vCand"]), ftk(n["inv"]), n["dl"]))
    o.append("def %s_nus : List (Option TK) := %s" % (x, flist(L["nus"], lambda v: "none" if v is None else "some " + ftk(v))))
    o.append("def %s_cl : TTRFar1.CL3.ClusterCert := TTRFar1.CL3.ClusterCert.mk [] %s_nus %s %s %d [%s] [%s] %s %s" % (x, x, ftk(L["aT"]), flist(L["nT"], ftk), L["amin"], ",".join("%s_f%d" % (x, i) for i in range(nf)), ",".join("%s_n%d" % (x, i) for i in range(nn)), flist(L["lss"], fnl), flist(L["radii"], fnl)))
    for i, t in enumerate(L["trees"]): o.append("def %s_t%d : TTRFar1.CL2.CellTree := %s" % (x, i, ftree(t)))
    dk = "by decide +kernel"
    ck.append((x + "_st", "TTRRow5.C2.checkC2Struct %s %s %s %s %s (%s) %s_cl = true" % (nm["P"], nm["sg3"], nm["s3h"], nm["u0"], nm["v0"], nm["ancs"], x), dk))
    ck.append((x + "_lo", "TTRFar1.CL3.checkCLLoc %s %s %s %s_cl = true" % (nm["P"], nm["dx"], nm["dy"], x), dk)); parts = [list(range(i, min(nn, i + rows))) for i in range(0, nn, rows)]
    for k, p in enumerate(parts): ck.append(("%s_r%d" % (x, k), "TTRRow5.C2.checkC2Nodes3 %s %d %d %s %s_bc (%s) %s_cl [%s] = true" % (nm["P"], L["K"], L["Ks"], B, x, nm["ancs"], x, ",".join("%s_n%d" % (x, i) for i in p)), dk))
    for i in range(nf): ck.append(("%s_d%d" % (x, i), "TTRRow5.C2.checkC2Tree %s %d %d %s %s_bc %s_cl %s_f%d.g %s_f%d.R TTRFar1.CL3.pt0 %d %s_t%d = true" % (nm["P"], L["K"], L["Kc"][i], B, x, x, x, i, x, i, L["facs"][i]["R"], x, i), dk))
    nl = ["[%s]" % ",".join("%s_n%d" % (x, i) for i in p) for p in parts]; r = "%s_r%d" % (x, len(parts) - 1); ap = nl[-1]
    for k in range(len(parts) - 2, -1, -1): r = "(TTRRow5.C2.nodes3_append %s_r%d %s)" % (x, k, r); ap = "(%s ++ %s)" % (nl[k], ap)
    r = "(by rw [show %s_cl.nodes = %s from rfl]; exact %s)" % (x, ap, r)      # the unifier must not meet cl.nodes = a ++ b
    ds = ["(TTRRow5.C2.disc_of2 (by decide) (by decide +kernel) (by decide +kernel) %s_d%d)" % (x, i) for i in range(nf)]; dt = ds[-1]
    for d in reversed(ds[:-1]): dt = "(And.intro %s %s)" % (d, dt)
    term = "TTRRow5.C2.boxCovered_cluster3 (P := %s) (K := %d) (Ks := %d) (s3h := %s) (bc := %s_bc) (cl := %s_cl) %s_st rfl %s_lo %s (TTRRow5.C2.forall_mem_of2 _ %s)" % (nm["P"], L["K"], L["Ks"], nm["s3h"], x, x, x, x, r, dt)
    return dict(defs=o, checks=ck, term=term)


#
def _split_eq(a, b): return "(show %s = %s from rfl)" % (a, b)


def make_cl2(node):
    """interface of c41_emit_cl2_v1.py: node = the emitter's data at a node with deferred roots; None or dict(defs, checks, leaf, imports, opens, final_imports, final_opens, w)"""
    E = sys.modules["emit_c41_tile_v1"]
    if G is None: attach(E.G)
    sg3 = bool(node["sg3"]); ancs = [(a[0], a[1], a[2], a[3]) for a in node["new_ancs"]]; rts = list(node["deferred"]); n = 120 if sg3 else 108
    if len(ancs) + len(rts) != n or len(rts) < 2: return None
    t0 = time.time(); hx = int(mp.nint(-mp.log(node["hc"], 2))); nid = node["nid"]; tr = tuple(tuple(int(x) for x in t.split(",")) for t in os.environ.get("C41_CL2_TRIAL", "4,8,6;6,8,6").split(";"))
    nd = dict(uc=node["uc"], vc=node["vc"], hexp=hx, sg3=sg3, use_tv=bool(node["use_tv"]), u0=node["u0"], v0=node["v0"], dx=node["dx"], dy=node["dy"], ancs=ancs, roots=rts)
    L, why = make_leaf(E, nd, trial=tr, log=lambda s: print(s, flush=True))
    if L is None: print("  [C2] nid=%d depth=%s h=2^-%d no leaf: %s (%.1fs)" % (nid, node.get("depth"), hx, "; ".join(why)[:300], time.time() - t0), flush=True); return None
    x = "c2x_%s" % nid; b2 = lambda v: "true" if v else "false"
    nm = dict(P="tP", tv=b2(nd["use_tv"]), sg3=b2(sg3), s3h="tS3h", u0=x + "_u0", v0=x + "_v0", dx=x + "_dx", dy=x + "_dy", ancs=" ++ ".join("anc_%d" % i for i in node["new_anc_ids"])); rows = int(os.environ.get("C41_CL2_ROWS", "7")); T = leaf_lean(L, nid, nm, rows=rows)
    defs = ["def %s_u0 : Pt := %s" % (x, fpt(L["u0"])), "def %s_v0 : Pt := %s" % (x, fpt(L["v0"])), "def %s_dx : Nat := %d" % (x, L["dx"]), "def %s_dy : Nat := %d" % (x, L["dy"])] + T["defs"]
    small = [c for c in T["checks"] if c[0].split("_")[-1][0] != "r"]; big = [c for c in T["checks"] if c[0].split("_")[-1][0] == "r"]   # the short checks go into one part: their theorems are joined in the text of the first
    joined = (small[0][0], small[0][1], small[0][2] + "".join("\ntheorem %s : %s := %s" % c for c in small[1:]))
    print("  [C2] nid=%d depth=%s h=2^-%d LEAF order %d, location %.2f, %.1fs" % (nid, node.get("depth"), hx, L["K"], L["loc"], time.time() - t0), flush=True)
    return dict(defs=defs, checks=[joined] + big, leaf=T["term"], imports=["TTRRow5.C2.OpsV3"], opens="", final_imports=["TTRRow5.C2.LeafV3"], final_opens="", w=60)


class Follower:
    """series follower for the emitter: class centres sC (build_class_cert_prod) and the roots at the children (refine_roots_cont).
    The emitter's own follower starts every grid point from its neighbour and jumps between close roots; here every root has its own Taylor series, so no jump is possible while the series converges."""
    def __init__(s, E, radtol):
        s.E, s.tol = E, radtol; s.nodes = {}; s.bcp, s.ref = E.build_class_cert_prod, E.refine_roots_cont; s.n = dict(follow=0, back=0, rad=0, child=0, child_back=0); s.sec = 0.0
    def node(s, b0, hc, bmc=None, polish=None):
        key = (mp.nstr(b0.get("t", b0.get("u")), 30), mp.nstr(b0["v"], 30))
        if key not in s.nodes:
            if bmc is None: return None
            for k in [k for k, v in s.nodes.items() if v["hc"] <= hc]: del s.nodes[k]      # depth first: nodes of this level or below are finished
            s.nodes[key] = dict(hc=hc, b=bm0(bmc), BN=None, polish=polish, tab=PolyTab(hc, G.K), ser={})
        return s.nodes[key]
    def series(s, nd, rt):
        k = mp.nstr(rt[0], 25) + mp.nstr(rt[1], 12)
        if k not in nd["ser"]:
            try: nd["ser"][k] = series_root(nd["b"], tuple(mp.mpc(x) for x in rt), G.K)
            except Exception: nd["ser"][k] = None
        return nd["ser"][k]
    def build(s, Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=None, cap_rad=True, sC_override=None):
        if sC_override is not None or polish_bn_fn is None: return s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC_override)
        t0 = time.time(); nd = s.node(b0, hc, bmc, polish_bn_fn); ser = s.series(nd, rt); sC = None
        if ser is not None:
            if nd["BN"] is None: nd["BN"] = [polish_bn_fn(gu, gv) for gu, gv in G.GRID]
            try:
                v, w = grid_root(ser, nd["BN"], nd["tab"])
                if w < mp.mpf(10) ** -16: sC = G.fit_tk([q[0] for q in v], hc)
            except Exception: sC = None
        s.sec += time.time() - t0
        if sC is None: s.n["back"] += 1; return s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad)
        s.n["follow"] += 1; cc, why = s.bcp(Dc, bmc, bmDc, hc, rt, GB_f, b0, polish_bn_fn=polish_bn_fn, cap_rad=cap_rad, sC_override=sC)
        if cc is not None and s.tol and not b0["sg3"]:      # type PP: an ancestor with a large radius blocks the cluster leaf at a3 / a2 at every depth below
            d = abs(rt[0] - b0["a3"] / b0["a2"])
            if mp.mpf(cc["radS"]) / G.TWO_P > s.tol * d: s.n["rad"] += 1; return None, "rad"
        return cc, why
    def children(s, u_from, v_from, u_to, v_to, sg3, use_tv, prev):
        E = s.E; b_from = E.base_mode_num(u_from, v_from, sg3, use_tv); nd = s.node(b_from, None); out = []; bad = nd is None; X, Y = mp.mpf(u_to) - mp.mpf(u_from), mp.mpf(v_to) - mp.mpf(v_from); bn = E.base_mode_num(u_to, v_to, sg3, use_tv)
        if not bad:
            for rt in prev:
                ser = s.series(nd, rt)
                if ser is None: bad = True; break
                try: q, st = newton_num(bn, tuple(poly_val(f, X, Y) for f in ser), 5)
                except Exception: bad = True; break
                if not st < abs(q[0]) * mp.mpf(10) ** -40: bad = True; break
                out.append(q)
        if not bad: bad = any(abs(out[i][0] - out[j][0]) < abs(out[i][0]) * mp.mpf(10) ** -20 and abs(out[i][1] - out[j][1]) < abs(out[i][1]) * mp.mpf(10) ** -20 for i in range(len(out)) for j in range(i))
        if bad: s.n["child_back"] += 1; return s.ref(u_from, v_from, u_to, v_to, sg3, use_tv, prev)
        s.n["child"] += 1; return out


def install_follower(E, radtol=0.0):
    """replaces the two functions of the loaded emitter module (its file is not changed)"""
    if G is None: attach(E.G)
    f = Follower(E, radtol); E.build_class_cert_prod = f.build; E.refine_roots_cont = f.children; E._C2_FOLLOWER = f
    import atexit; atexit.register(lambda: print("[C2] follower: %s, %.0fs" % (f.n, f.sec), flush=True)); print("[C2] series follower installed (order %d, radius rule %s)" % (G.K, radtol), flush=True); return f


if os.environ.get("C41_C2_FOLLOW") == "1" and "emit_c41_tile_v1" in sys.modules: install_follower(sys.modules["emit_c41_tile_v1"], float(os.environ.get("C41_C2_RADTOL", "3e-6")))
