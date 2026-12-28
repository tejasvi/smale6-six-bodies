"""group3.py: the checks TTRFar1.CL2.OpsV2: factors of degree 2 (pair, two=True) and 1 (single root), squares with one dominant term (big12, big13, big23)."""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__))
from group2 import *
import group1 as V1
import group2 as V2
from boxes import abs, sum


def nodeW(k, D, z, aT, facs):
    mul, add, sub, sq, cu, neg = k.ops(k.K, D); zT = k.TK.tk_ofPt(z); acc = aT
    for f in facs: acc = mul(acc, sub(sq(sub(zT, f["c"])), f["d"]) if f["two"] else sub(zT, f["c"]))
    return acc


def mulAll(k, D, l, acc):
    for f in l: acc = k.TK.tk_mul(k.P, k.K, D, acc, f)
    return acc


def nodeRow(k, D, bm, z, vCand, cls, wts, aT, nT, facs, PP=None, N=None, inv=None):
    """both sides of N = P Q are multiplied by inv (approximate inverse of P at the node, no claim)"""
    N = nodeN(k, D, bm, z, vCand) if N is None else N
    if N is None: return None
    PP = nodeP(k, D, z, cls, wts) if PP is None else PP; mul, add, sub, *_ = k.ops(k.K, D)
    if inv is None: inv = k.G.make_inv_cand(k.K, D, PP)
    PI = mul(PP, inv); W = nodeW(k, D, z, aT, facs); NN = mulAll(k, D, nT, N); U = k.up(D, sub(mul(NN, inv), mul(PI, W))); L = k.lo2(D, PI)
    if not L > 0: return None
    q = ((U << k.P) ** 2 + L - 1) // L; dl = math.isqrt(q); dl += (dl * dl < q)
    return dl, U, L, N, PP, inv


def locOK(k, D, nodes, dls, aT, facs, Rv):
    amin = math.isqrt(k.lo2(D, aT)); P = k.P; rhs = k.ONE; flat = []
    for f, R in zip(facs, Rv):
        mu = k.up(D, k.TK.tk_sub(f["c"], k.TK.tk_ofPt(f["g"])))
        if not mu < R: return False, None, None
        if f["two"]:
            d = k.up(D, f["d"])
            if not (d << P) < (R - mu) ** 2: return False, None, None
            rhs = rhs * ((R - mu) ** 2 - (d << P)) // (R * R); flat += [(f, R), (f, R)]
        else: rhs = rhs * (R - mu) // R; flat += [(f, R)]
    rhs = (amin * rhs) >> P; lhs = 0
    for j, z in enumerate(nodes):
        lam = k.ONE
        for (f, R), w in zip(flat, nodes[:j] + nodes[j + 1:]):
            g, _ = pt_dist(k, f["g"], w); _, l = pt_dist(k, z, w); lam = ((lam * (R + g)) << P) // (R * l) + 1
        lhs += ((dls[j] * lam) >> P) + 1
    return lhs < rhs, lhs, rhs


def bigOK(k, D, a, b, p, T):
    from tra1_mirror import cb_up, cb_lo2
    s = cb_up(tcb(k, D, a)) + cb_up(tcb(k, D, b)); t = cb_up(tcb(k, D, T)); return s * s * (t * (t * t)) < (cb_lo2(tcb(k, D, p)) << (3 * k.P))


def cell_try(k, Kv, D0, bmD, z, h, k3=False):
    """as group2.cell_try, with big12 / big13 / big23 where a reciprocal square root has no certificate. br: negSV | pats | big12 c13 | big13 c12 | big23 c12 c13; c23 = None if T23 has none"""
    G = k.G; TK = k.TK; mp = k.mp; D = cellDev(D0, h); mul, add, sub, sq, cu, neg = k.ops(Kv, D); g = k.g; T = mp.mpf(2) ** k.P; one = k.one
    val = lambda f: (lambda c: mp.mpc(c[0] - c[1], c[2] - c[3]) / T)(TK.cen(f)); s = ([[z]], [(1 << k.P, 0, 0, 0)], 0)
    def rs(TT):
        v = val(TT)
        if v == 0: return None, None
        c = G.make_rsqrt_cand(Kv, TT, 1 / mp.sqrt(v)); return c, G.cert_rsqrt(Kv, D, TT, c)
    rho = g["eval_rho_xt"](Kv, D, bmD, s)
    if val(rho) == 0: return None, "v"
    vC = G.make_cbrt_cand(Kv, rho, mp.cbrt(val(rho))); v0 = G.cert_cbrt(Kv, D, rho, vC)
    if v0 is None: return None, "v"
    T23 = g["eval_T23_xt"](Kv, D, bmD, s); c23, u23 = rs(T23)
    if u23 is None: c23 = None
    A = V1.er_parts(k, Kv, D, bmD, s, u23) if u23 is not None else None; brs = []; stat = []; x4 = None
    def x4f():
        nonlocal x4
        if x4 is None: x4 = G.tk_pow4(Kv, D, bmD["x"])
        return x4
    for m, om in enumerate((None, k.omg, k.omg2)):
        v = v0 if om is None else mul(om, v0); ivc = G.make_inv_cand(Kv, D, v); iv = G.cert_inv(Kv, D, v, ivc)
        if iv is not None and g["cb_im_neg"](tcb(k, D, mul(s, iv))): brs.append(("negSV", ivc)); stat.append("n"); continue
        T12 = g["eval_T12_xt"](Kv, D, bmD, s, v); T13 = g["eval_T13_xt"](Kv, D, bmD, v); (c12, u12), (c13, u13) = rs(T12), rs(T13)
        if u23 is None or u12 is None or u13 is None:
            if [u23, u12, u13].count(None) > 1: return None, "two_m%d" % m
            if u23 is None:
                a0 = mul(mul(s, bmD["t3"]), sub(one, mul(mul(x4f(), bmD["t4"]), sq(s))))
                if not bigOK(k, D, V1.er_b(k, Kv, D, bmD, s, v, u12), V1.er_c(k, Kv, D, bmD, v, u13), a0, T23): return None, "big23_m%d" % m
                brs.append(("big23", c12, c13))
            elif u12 is None:
                b0 = mul(mul(v, s), sub(mul(x4f(), sq(s)), sq(v)))
                if not bigOK(k, D, A, V1.er_c(k, Kv, D, bmD, v, u13), b0, T12): return None, "big12_m%d" % m
                brs.append(("big12", c13))
            else:
                c0 = mul(mul(v, mul(bmD["x"], bmD["t3"])), sub(one, mul(bmD["t4"], sq(v))))
                if not bigOK(k, D, A, V1.er_b(k, Kv, D, bmD, s, v, u12), c0, T13): return None, "big13_m%d" % m
                brs.append(("big13", c12))
            stat.append("B"); continue
        B = V1.er_b(k, Kv, D, bmD, s, v, u12); C = V1.er_c(k, Kv, D, bmD, v, u13); ks = []; inv3 = None; i3 = None
        for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            e = add(A, B if t12 > 0 else neg(B)); e = sub(e, C) if t13 > 0 else add(e, C)
            if G.cb_nz(tcb(k, D, e)): ks.append(("ew",)); stat.append("e"); continue
            a, b = (u12 if t12 > 0 else neg(u12)), (u13 if t13 > 0 else neg(u13))
            if inv3 is None:
                n3 = g["eval_N3_xt"](Kv, D, bmD, s, v)
                if val(n3) == 0: inv3 = ([[(0, 0, 0, 0)]], [], 0)
                else: inv3 = G.make_inv_cand(Kv, D, n3); i3 = G.cert_inv(Kv, D, n3, inv3)
            q = None
            if i3 is not None:
                q = mul(g["eval_N5_xt"](Kv, D, bmD, s, v, a, b, u23), i3)
                if G.cb_imNz(tcb(k, D, q)): ks.append(("im",)); stat.append("i"); continue
            kk = []; D1 = (D0[0], D0[1], []); sd = drop0(k, D, s); vd = drop0(k, D, v)
            for sg in (1, -1):
                r = None
                if q is not None and G.cb_reNeg(tcb(k, D, q if sg > 0 else neg(q))): r = ("reNeg",)
                else:
                    aa, bb, cc = [drop0(k, D, f if sg > 0 else neg(f)) for f in (a, b, u23)]; cbx = lambda f: g["to_cb_xy"](k.P, D1, f)
                    if G.cb_notNonnegReal(cbx(g["eval_E3dRed_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc))): r = ("k2_e3dRed",)
                    elif G.cb_reNeg(cbx(g["eval_PolyHolder_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc))): r = ("k4_holder",)
                    elif k3:
                        M = g["eval_J5Mat_xt"](Kv, D1, bmD, sd, vd, aa, bb, cc); Q = g["make_poly_Q_from_M"](Kv, D1, M) if M is not None else None
                        r = ("k3_j5xt", Q) if Q is not None else None
                if r is None: return None, "pat m%d (%d,%d) sg%d" % (m, t12, t13, sg)
                kk.append(r)
            ks.append(("sg", kk[0], kk[1])); stat.append("s:" + kk[0][0][:5] + "/" + kk[1][0][:5])
        brs.append(("pats", c12, c13, inv3, ks))
    return dict(vC=vC, c23=c23, br=brs, stat=stat), None


def epsBound(k, z0, rad, cl):
    """Lean epsGo: upper bound (2^-P) of the interpolation error on the square (z0, rad)"""
    tot = 0; nodes = cl["nodes"]
    for j, z in enumerate(nodes):
        lam = k.ONE
        for w, l in zip(nodes[:j] + nodes[j + 1:], cl["lss"][j]): lam = lam * (pt_dist(k, z0, w)[0] + rad) // l + 1
        tot += ((cl["dls"][j] * lam) >> k.P) + 1
    return tot


def outQ(k, Kv, D0, cl, z, h):
    from tra1_mirror import cb_lo2
    D = cellDev(D0, h); mul, add, sub, sq, *_ = k.ops(Kv, D); s = ([[z]], [(1 << k.P, 0, 0, 0)], 0); dr = lambda f: k.G.drop_order(Kv, D, f); acc = dr(cl["aT"])
    for f in cl["facs"]: e = sub(s, dr(f["c"])); acc = mul(acc, sub(sq(e), dr(f["d"])) if f["two"] else e)
    e = epsBound(k, z, cellRad(h), cl); return e * e < cb_lo2(tcb(k, D, acc))


def cell_tree(k, Kv, D, bmD, g0, R, z, h, depth, maxdep, k3from=99, budget=None, cl=None):
    dx = (z[0] - z[1]) - (g0[0] - g0[1]); dy = (z[2] - z[3]) - (g0[2] - g0[3]); ax = max(abs(dx) - h, 0); ay = max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    if cl is not None and outQ(k, Kv, D, cl, z, h): return ("outQ",)
    if budget is not None:
        budget[0] -= 1
        if budget[0] < 0: return ("FAIL", "budget", z, h)
    c, why = cell_try(k, Kv, D, bmD, z, h, k3=depth >= k3from)
    if c is not None: return ("kill", c)
    if depth >= maxdep: return ("FAIL", why, z, h)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re = z[0] - z[1] + sx * h2; im = z[2] - z[3] + sy * h2
            t = cell_tree(k, Kv, D, bmD, g0, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, depth + 1, maxdep, k3from, budget, cl)
            if t[0] == "FAIL": return t
            ch.append(t)
    return ("split", ch)


def tree_stat(t, st=None):
    return V1.tree_stat(t, st)


def fit_facs(k, c1, c2, r1, r2, cls, wts, near, rad=None):
    """factors from Q = NX / prod w_i (X - s_i) on the Chebyshev grid. near = [(two, centre)]; returns [(c, d)] as exact polynomial data, the values of the leading coefficient a on the grid, and the fit function"""
    mp = k.mp; G = k.G; GR = G.GRID; nk = sum(2 if t else 1 for t, _ in near); per = []; w = mp.exp(2j * mp.pi / 3); rad = mp.mpf("0.3") if rad is None else rad; nod = []
    for n, (t, c) in enumerate(near): nod += [c + rad * w ** i for i in range((2 if t else 1) + (1 if n == 0 else 0))]
    wv = [mp.mpc(a[0] - a[1], a[2] - a[3]) / mp.mpf(2) ** k.P for a in wts]
    for u, vv in GR:
        X, Y = r1 * u, r2 * vv; x, t = c1 + X, c2 + Y; ss = [poly_at(k, c["sC"], X, Y) for c in cls]; q = []
        for z in nod:
            p = mp.mpf(1)
            for s, wi in zip(ss, wv): p *= wi * (z - s)
            q.append(nx_num(k, x, t, z) / p)
        A = mp.matrix([[z ** (nk - i) for i in range(nk + 1)] for z in nod]); co = mp.lu_solve(A, mp.matrix(q)); a = co[0]
        left = list(mp.polyroots([co[i] / a for i in range(nk + 1)], maxsteps=400, extraprec=120)) if nk > 1 else [-co[1] / a]; row = []
        for two, c in near:
            left.sort(key=lambda z: abs(z - c)); p = left[:2 if two else 1]; left = left[len(p):]
            row.append(((p[0] + p[1]) / 2, ((p[0] - p[1]) / 2) ** 2) if two else (p[0], mp.mpf(0)))
        per.append((a, row))
    def fit(vals):
        c = G.PINV * mp.matrix(vals); rows = []; n = 0
        for d in range(k.K + 1):
            row = []
            for j in range(d + 1): row.append(G.ptc(c[n] / (r1 ** (d - j) * r2 ** j))); n += 1
            rows.append(row)
        return (rows, [], 0)
    return [(fit([p[1][i][0] for p in per]), fit([p[1][i][1] for p in per])) for i in range(len(near))], [p[0] for p in per], fit


def choose_nodes(k, facs, cls, rad):
    """deg + 1 nodes: on circles of radius rad round the centres, away from the certified roots and from each other (no claim)"""
    mp = k.mp; T = mp.mpf(2) ** k.P; val = lambda p: complex(mp.mpc(p[0] - p[1], p[2] - p[3]) / T); ss = [val(k.TK.cen(c["sC"])) for c in cls]; cc = [val(f["g"]) for f in facs]; out = []; rad = float(rad)
    import cmath
    for n, f in enumerate(facs):
        need = (2 if f["two"] else 1) + (1 if n == 0 else 0); cand = []
        for r in (rad, 0.7 * rad, 1.4 * rad):
            for j in range(24):
                z = cc[n] + r * cmath.exp(2j * cmath.pi * j / 24); d = min([abs(z - s) for s in ss] + [2.0] + [abs(z - c) for i, c in enumerate(cc) if i != n]); cand.append((min(d, 1.0), z))
        got = []; sep = 1.2
        while len(got) < need and sep > 0.2:
            got = []
            for d, z in sorted(cand, key=lambda q: -q[0]):
                if all(abs(z - w) > sep * rad for w in got) and all(abs(z - w) > 0.3 * rad for w in out): got.append(z)
                if len(got) == need: break
            sep *= 0.8
        out += got
    return [k.G.ptc(mp.mpc(z.real, z.imag)) for z in out]


def scale_consts(k, a0):
    """constants with product about 1 / |a0|: exact powers 2^-100 and one rest factor; returns (list of Taylor models, exact product as mp)"""
    mp = k.mp; T = mp.mpf(2) ** k.P; l = []; v = mp.mpf(1); a = abs(a0)
    while a * v > mp.mpf(2) ** 100: l.append(k.TK.tk_ofPt((1 << (k.P - 100), 0, 0, 0))); v *= mp.mpf(2) ** -100
    r = k.G.fx(1 / (a * v)); l.append(k.TK.tk_ofPt((r, 0, 0, 0))); return l, v * mp.mpf(r) / T
