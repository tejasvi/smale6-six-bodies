"""boxes_text.py: the polynomial whose roots are looked for, rounding to 128 binary digits, and Lean terms for points and Taylor models."""
import argparse, cmath, fractions, json, math, os, sys, time
from collections import Counter
import mpmath as mp

import boxes_base as G
TK = G.TK

# Default production parameters: P = 128, K = 6, Kd = 3
G.Kd = 3
W1_F = complex(-0.5, math.sqrt(3.0) / 2.0)

# ---------------------------------------------------------------------------
# 1. Exact Universal Root Finder (BOTH PP 108 and PM 120!)
# ---------------------------------------------------------------------------
def main_homog_val(A2, A3, mu2, mu3, s, v):
    """Exact homogenized `main_s` valid for BOTH PP (`A2=a2^2, A3=a3^2`) and PM (`A2=a2^2, A3=-a3^2`)!"""
    s2 = s * s; v2 = v * v
    k1s = (A2 * s2 - v2) ** 3 * (A3 ** 3 * mu3 ** 2 * (1 - A2) ** 3)
    k2s = (A3 - v2) ** 3 * (A2 ** 3 * mu2 ** 2 * (1 - A3))
    k3s = (A3 - A2 * s2) ** 3 * (A2 - A3)
    E1s = ((1 - A3) * mu2) * (A3 * A3 - A2 * A2 * s2)
    E2s = ((-(1 - A3) * mu2 * A2 * A2) * v2 +
           (A3 * A2 * (1 + mu2 + mu3)) * (v2 - A3 * A3)) - \
          (A3 * (1 - A3) * A2) * (A3 + mu3 * v2)
    E3s = (mu2 * mu3 * A3 * (A2 - A3) * (A3 - 1)) * (A2 * A2 * s2 - v2)
    Tb = (k1s * k3s) * ((mu2 * A2) ** 2 * (E2s * E2s))
    Ta = (k1s * k2s) * (E1s * E1s)
    Tc = (A3 * A3) * ((k2s * k3s) * (E3s * E3s))
    return (v2 * v2) * (Tb * Tb) - (2 * (s2 * v2)) * (Tb * (Ta + v2 * Tc)) + (s2 * s2) * ((Ta - v2 * Tc) ** 2)


def pt_of_mpc(z):
    re = G.fx(mp.re(z)); im = G.fx(mp.im(z))
    return (re if re >= 0 else 0, -re if re < 0 else 0, im if im >= 0 else 0, -im if im < 0 else 0)


def pt_of_mpf(x):
    fx = G.fx(x)
    return (fx, 0, 0, 0) if fx >= 0 else (0, -fx, 0, 0)


def pt_sub(a, b):
    rp = a[0] + b[1]; rq = a[1] + b[0]
    ip = a[2] + b[3]; iq = a[3] + b[2]
    return (max(0, rp - rq), max(0, rq - rp), max(0, ip - iq), max(0, iq - ip))


def make_poly_Q_compact(K_ord, D, bm, sBox, vB, u12B, u13B, u23B):
    """Try compact degree-3 `Q` first (2.8x smaller & faster!), fall back to full degree `K`."""
    M_tk = G.eval_J5MatDF(K_ord, D, bm, sBox, vB, u12B, u13B, u23B)
    if M_tk is None:
        return None, 999.0
    # Compute full-degree Q via boxes_base helper, then try truncating Q to deg 2, 3, 4, K!
    Q_full, nrm_full = G.make_poly_Q_and_check_K3(K_ord, D, bm, sBox, vB, u12B, u13B, u23B)
    if Q_full is None:
        return None, nrm_full
    for deg_try in (2, 3, 4):
        Q_tr = [[(Q_full[i][j][0][:deg_try + 1], [], 0) for j in range(5)] for i in range(5)]
        # the same test as in Lean on Q_tr
        ok = True; worst = 0.0
        one = TK.tk_cst(G.P, False, 1)
        for i in range(5):
            rsum = 0
            for j in range(5):
                acc = ([], [], 0)
                for k in range(5):
                    acc = TK.tk_add(acc, TK.tk_mul(G.P, K_ord, D, Q_tr[i][k], M_tk[k][j]))
                diff = TK.tk_sub(one, acc) if i == j else TK.tk_neg(acc)
                rsum += G.cb_up(TK.tk_toCB(G.P, D, diff))
            worst = max(worst, rsum / float(G.ONE))
            if not (rsum < G.ONE):
                ok = False; break
        if ok:
            return Q_tr, worst
    return Q_full, nrm_full


def pt_to_mpc(a):
    rp, rq, ip, iq = a
    return mp.mpc(mp.mpf(rp - rq) / G.ONE, mp.mpf(ip - iq) / G.ONE)


# ---------------------------------------------------------------------------
# 5. Compact Pure-7-Bit-ASCII Parallel Chunk Lean Emitter
# ---------------------------------------------------------------------------
def fmt_pt_c(a):
    rp, rq, ip, iq = a
    if rq == 0 and iq == 0: return f"(p00 {rp} {ip})"
    if rq == 0 and ip == 0: return f"(p01 {rp} {iq})"
    if rp == 0 and iq == 0: return f"(p10 {rq} {ip})"
    if rp == 0 and ip == 0: return f"(p11 {rq} {iq})"
    return f"(Pt.mk {rp} {rq} {ip} {iq})"


def fmt_tk_c(f):
    co_s = "[" + ",".join("[" + ",".join(fmt_pt_c(a) for a in row) + "]" for row in f[0]) + "]"
    if f[1] == [] and f[2] == 0:
        return f"(tk0 {co_s})"
    return f"(TK.mk {co_s} [] {f[2]})"


def fmt_d9_c(dc):
    p12s = "[" + ",".join(fmt_tk_c(x) for x in dc["p12"]) + "]"
    p13s = "[" + ",".join(fmt_tk_c(x) for x in dc["p13"]) + "]"
    p23s = "[" + ",".join(fmt_tk_c(x) for x in dc["p23"]) + "]"
    return f"(Degen9Cert.mk {p12s} {p13s} {p23s})"


def fmt_sk_c(sk):
    if sk[0] == "imNzN5N3": return "SignKill.imNzN5N3"
    if sk[0] == "reNegN5N3": return "SignKill.reNegN5N3"
    if sk[0] == "k2_e3d": return "SignKill.k2_e3d"
    if sk[0] == "k4_holder": return "SignKill.k4_holder"
    if sk[0] == "k3_j5df":
        Q = sk[1]
        qs = "[" + ",".join("[" + ",".join(fmt_tk_c(Q[i][j]) for j in range(5)) + "]" for i in range(5)) + "]"
        return f"(SignKill.k3_j5df {qs})"
    raise ValueError(sk)


