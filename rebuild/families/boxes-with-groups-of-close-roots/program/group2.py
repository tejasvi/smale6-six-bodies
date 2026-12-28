"""group2.py: group1 with squares of the s-plane s = z + (slot 0), linear in s, N5 / N3 as a ratio, and the data of a pair (mean, D, a) read off Q = NX / prod (X - s_i)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
from group1 import *          # Kit, mainXT, nodeN, nodeP, nodeW, nodeRow, pt_dist, locOK, tree_stat, F
import group1 as V1


def cellRad(h): return (1449 * h) // 1024 + 1


def cellDev(D, h): return (D[0], D[1], [cellRad(h)])


def tcb(k, D, f): return k.TK.tk_toCB(k.P, D, f)      # Lean TK.toCB (slots allowed)


def drop0(k, D, f): return k.TK.tk_dropTo(k.P, D, f, 0)   # slot part into the remainder: membership for S = []


def cell_try(k, Kv, D0, bmD, z, h, k3=False):
    """build + check one square; (certificate, None) or (None, reason). Certificate: vC, c23, per cube root ("negSV", inv) or ("pats", c12, c13, inv3, [4 kinds])"""
    G = k.G; TK = k.TK; mp = k.mp; D = cellDev(D0, h); mul, add, sub, sq, cu, neg = k.ops(Kv, D); g = k.g; T = mp.mpf(2) ** k.P; one = k.one
    val = lambda f: (lambda c: mp.mpc(c[0] - c[1], c[2] - c[3]) / T)(TK.cen(f)); s = ([[z]], [(1 << k.P, 0, 0, 0)], 0)
    rho = g["eval_rho_xt"](Kv, D, bmD, s); vC = G.make_cbrt_cand(Kv, rho, mp.cbrt(val(rho))); v0 = G.cert_cbrt(Kv, D, rho, vC)
    if v0 is None: return None, "v"
    T23 = g["eval_T23_xt"](Kv, D, bmD, s); c23 = G.make_rsqrt_cand(Kv, T23, 1 / mp.sqrt(val(T23))); u23 = G.cert_rsqrt(Kv, D, T23, c23)
    if u23 is None: return None, "u23"
    A = V1.er_parts(k, Kv, D, bmD, s, u23); brs = []; stat = []
    for m, om in enumerate((None, k.omg, k.omg2)):
        v = v0 if om is None else mul(om, v0); ivc = G.make_inv_cand(Kv, D, v); iv = G.cert_inv(Kv, D, v, ivc)
        if iv is not None and g["cb_im_neg"](tcb(k, D, mul(s, iv))): brs.append(("negSV", ivc)); stat.append("n"); continue
        T12 = g["eval_T12_xt"](Kv, D, bmD, s, v); T13 = g["eval_T13_xt"](Kv, D, bmD, v)
        c12 = G.make_rsqrt_cand(Kv, T12, 1 / mp.sqrt(val(T12))); c13 = G.make_rsqrt_cand(Kv, T13, 1 / mp.sqrt(val(T13)))
        u12 = G.cert_rsqrt(Kv, D, T12, c12); u13 = G.cert_rsqrt(Kv, D, T13, c13)
        if u12 is None or u13 is None: return None, "u_m%d" % m
        B = V1.er_b(k, Kv, D, bmD, s, v, u12); C = V1.er_c(k, Kv, D, bmD, v, u13); ks = []; inv3 = None; i3 = None
        for t12, t13 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            e = add(A, B if t12 > 0 else neg(B)); e = sub(e, C) if t13 > 0 else add(e, C)
            if G.cb_nz(tcb(k, D, e)): ks.append(("ew",)); stat.append("e"); continue
            a, b = (u12 if t12 > 0 else neg(u12)), (u13 if t13 > 0 else neg(u13))
            if inv3 is None:
                n3 = g["eval_N3_xt"](Kv, D, bmD, s, v); inv3 = G.make_inv_cand(Kv, D, n3); i3 = G.cert_inv(Kv, D, n3, inv3)
            q = None
            if i3 is not None:
                q = mul(g["eval_N5_xt"](Kv, D, bmD, s, v, a, b, u23), i3); cq = tcb(k, D, q)
                if G.cb_imNz(cq): ks.append(("im",)); stat.append("i"); continue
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


def cell_tree(k, Kv, D, bmD, g0, R, z, h, depth, maxdep, k3from=99):
    dx = (z[0] - z[1]) - (g0[0] - g0[1]); dy = (z[2] - z[3]) - (g0[2] - g0[3]); ax = max(abs(dx) - h, 0); ay = max(abs(dy) - h, 0)
    if ax * ax + ay * ay >= R * R: return ("out",)
    c, why = cell_try(k, Kv, D, bmD, z, h, k3=depth >= k3from)
    if c is not None: return ("kill", c)
    if depth >= maxdep: return ("FAIL", why, z, h)
    h2 = h // 2; ch = []
    for sx in (-1, 1):
        for sy in (-1, 1):
            re = z[0] - z[1] + sx * h2; im = z[2] - z[3] + sy * h2
            ch.append(cell_tree(k, Kv, D, bmD, g0, R, (max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)), h2, depth + 1, maxdep, k3from))
    return ("split", ch)


# ------------------------------------------------------------------ numeric data (no claim)
def poly_at(k, f, X, Y):
    """value of the polynomial part of a Taylor model at real (X, Y), mp"""
    mp = k.mp; T = mp.mpf(2) ** k.P; s = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row[:d + 1]): s += mp.mpc(a[0] - a[1], a[2] - a[3]) / T * X ** (d - j) * Y ** j
    return s


def nx_num(k, x, t, z):
    """t^168 NX(z) numerically"""
    mp = k.mp; mu2 = -x * (1 + t ** 3) / (1 - x ** 3 * t ** 3); mu3h = (1 + x ** 3) / (1 - x ** 3 * t ** 3); A2 = -x * x
    v = mp.cbrt(mu3h - mu2 * A2 * z ** 3); w = mp.exp(2j * mp.pi / 3); r = mp.mpf(1)
    for vm in (v, w * v, w * w * v): r *= k.E.main_homog_val(A2, -1 / (t * t), mu2, t * t * mu3h, z, vm) * t ** 56
    return r


def fit_pairs(k, c1, c2, r1, r2, cls, wts, near):
    """pairs of missing roots from Q = NX / prod w_i (X - s_i) on the Chebyshev grid. near = list of (centre, [2 numeric roots at the box centre]).
    Returns [(c, D)] and a as Taylor models (28 coefficients, exact data, no remainder)"""
    mp = k.mp; G = k.G; GR = G.GRID; nk = 2 * len(near); per = []; w = mp.exp(2j * mp.pi / 3)
    rad = mp.mpf("0.3"); nod = []
    for n, (c, _) in enumerate(near): nod += [c + rad * w ** i for i in range(3 if n == 0 else 2)]
    wv = [mp.mpc(a[0] - a[1], a[2] - a[3]) / mp.mpf(2) ** k.P for a in wts]; prev = [c for c, _ in near]
    for u, vv in GR:
        X, Y = r1 * u, r2 * vv; x, t = c1 + X, c2 + Y; ss = [poly_at(k, c["sC"], X, Y) for c in cls]; q = []
        for z in nod:
            p = mp.mpf(1)
            for s, wi in zip(ss, wv): p *= wi * (z - s)
            q.append(nx_num(k, x, t, z) / p)
        A = mp.matrix([[z ** (nk - i) for i in range(nk + 1)] for z in nod]); co = mp.lu_solve(A, mp.matrix(q)); a = co[0]
        rr = mp.polyroots([co[i] / a for i in range(nk + 1)], maxsteps=400, extraprec=120); left = list(rr); row = []
        for c in prev:
            left.sort(key=lambda z: abs(z - c)); p = left[:2]; left = left[2:]; row.append(((p[0] + p[1]) / 2, ((p[0] - p[1]) / 2) ** 2))
        per.append((a, row))
    def fit(vals):
        c = G.PINV * mp.matrix(vals); rows = []; n = 0
        for d in range(k.K + 1):
            row = []
            for j in range(d + 1): row.append(G.ptc(c[n] / (r1 ** (d - j) * r2 ** j))); n += 1
            rows.append(row)
        return (rows, [], 0)
    return [(fit([p[1][i][0] for p in per]), fit([p[1][i][1] for p in per])) for i in range(len(near))], fit([p[0] for p in per])
