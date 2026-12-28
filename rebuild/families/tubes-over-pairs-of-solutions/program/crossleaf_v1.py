"""Cross leaves, first form: the test that closes a tile on which two solutions meet."""
#!/usr/bin/env python3
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import pair_tree_v7 as P7  # noqa: E402
V3, FD = P7.V3, P7.FD
LX, FT = FD.LX, FD.FT
SC = FD.SC
fl, ce = FD.fl, FD.ce
ZERO_TM2 = ([LX.C_ZERO] * 6, 0)


def tm2C(c):
    return LX.tm2_addC(ZERO_TM2, c)


def cross_terms(T, cvfull, r, C):
    """exact (eps_k, beta, DrUb, wub_k, qub_k) of crossOk; T needs x2c hw2 x3c hw3 zCub (tuple forms); cvfull = [x2T, x3T, cv2..cv6]."""
    x2T, x3T = LX.tm2_varU(T["x2c"], T["hw2"]), LX.tm2_varV(T["x3c"], T["hw3"])
    vb = [(cvfull[k][0], cvfull[k][1] + r) for k in range(2, 7)]
    Dr = V3.evalD2_TM2(vb, x2T, x3T)
    cks = [x2T, x3T] + [cvfull[k] for k in range(2, 7)]
    DD = LX.tm2_mul(Dr, Dr)
    eps = []
    for k in range(7):
        zk = LX.tm3_toTM2(T["zCub"][k], 0)
        A = LX.tm2_add(LX.tm2_add(LX.tm2_sub(zk, cks[k]), LX.tm2_mul(tm2C(C["w"][k]), Dr)), LX.tm2_mul(tm2C(C["q"][k]), DD))
        eps.append(LX.tm2_absUb(A))
    beta = 2 * Dr[1]
    DrUb = LX.tm2_absUb(Dr)
    wub = [LX.tm2_absUb(tm2C(C["w"][k])) for k in range(7)]
    qub = [LX.tm2_absUb(tm2C(C["q"][k])) for k in range(7)]
    return eps, beta, DrUb, wub, qub


def cross_req(eps, beta, wub, qub, r):
    """Z2 left-hand sides (the tube must have rt_k >= these)."""
    return [r + eps[k] + ce(wub[k] * beta, SC) + ce(qub[k] * ce(beta * beta, SC), SC) for k in range(7)]


def cross_ok(T, cvfull, r, C):
    """EXACT mirror of crossOk. T: tile with x2c hw2 x3c hw3 zCub rTube sc (tuple forms). Returns (ok, why)."""
    if C.get("j") not in (0, 1) or len(C["w"]) != 7 or len(C["q"]) != 7:
        return False, "shape"
    eps, beta, DrUb, wub, qub = cross_terms(T, cvfull, r, C)
    rt = [fl(T["rTube"] * T["sc"][k], SC) for k in range(7)]
    req = cross_req(eps, beta, wub, qub, r)
    for k in range(7):
        if not (req[k] <= rt[k]):
            return False, "z2_%d" % k
    j = C["j"]
    wj, qj, ej, rtj = (C["w"][0], C["q"][0], eps[0], rt[0]) if j == 0 else (C["w"][1], C["q"][1], eps[1], rt[1])
    den = LX.tm2_absLb(tm2C(wj)) - ce(LX.tm2_absUb(tm2C(qj)) * DrUb, SC)
    if not (0 < den):
        return False, "z1_den"
    betap = ce((rtj + ej) * SC, den)
    for k in range(2, 7):
        if not (rt[k] + eps[k] + ce(wub[k] * betap, SC) + ce(qub[k] * ce(betap * betap, SC), SC) < 2 * LX.tm2_absLb(cvfull[k])):
            return False, "z1_%d" % k
    return True, "cross"


def _d2(cv, x2, x3):
    F, _ = FD.fdef_point(cv, x2, x3)
    return F[6]


def cross_fit(zm, eps, x2c, hw2, x3c, hw3, use_q=True):
    """numeric (w, q, j) for a tile (floats in, C80 ints out). zm = the Fdef root at the tile centre (generator seed)."""
    cvc = V3.colval(eps, x2c, x3c)
    _, J = FD.fdef_point(cvc, x2c, x3c)
    e7 = np.zeros(7, dtype=np.complex128)
    e7[6] = 1.0
    try:
        w0 = np.linalg.solve(J, e7)
    except np.linalg.LinAlgError:
        return None
    w, q = w0, np.zeros(7, dtype=np.complex128)
    rows, rhs = [], []
    for u in np.linspace(-1, 1, 5):
        for v in np.linspace(-1, 1, 5):
            x2, x3 = x2c + hw2 * u, x3c + hw3 * v
            z = FD.newton_fdef(zm.copy(), x2, x3)
            if z is None or np.max(np.abs(z - zm)) > 0.5:
                continue
            cv = V3.colval(eps, x2, x3)
            d = _d2(cv, x2, x3)
            rows.append([d, d * d] if use_q else [d])
            rhs.append(-(z - cv))
    if len(rows) >= 6:
        A = np.array(rows, dtype=np.complex128)
        B = np.array(rhs, dtype=np.complex128)
        sv = np.linalg.svd(A, compute_uv=False)
        if sv[-1] > 1e-12 * max(sv[0], 1e-300):
            X, *_ = np.linalg.lstsq(A, B, rcond=None)
            w = X[0]
            q = X[1] if use_q else q
    j = 0 if abs(w[0]) >= abs(w[1]) else 1
    return dict(w=[FT.c128_to_c80(complex(c)) for c in w], q=[FT.c128_to_c80(complex(c)) for c in q], j=j)


def cross_json(C):
    return dict(w=[[int(a), int(b)] for (a, b) in C["w"]], q=[[int(a), int(b)] for (a, b) in C["q"]], j=int(C["j"]))


def cross_from_json(c):
    return dict(w=[(int(a), int(b)) for (a, b) in c["w"]], q=[(int(a), int(b)) for (a, b) in c["q"]], j=int(c["j"]))
