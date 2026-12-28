"""Cross leaves, second form: exact twin of the Lean test FJCROSS.PairCrossCheckV1."""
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


def crossDr(r, x2c, hw2, x3c, hw3, cvfull):
    vb = [(cvfull[k][0], cvfull[k][1] + r) for k in range(2, 7)]     # tm2SetErr cv_k (cv_k.e + r)
    return V3.evalD2_TM2(vb, LX.tm2_varU(x2c, hw2), LX.tm2_varV(x3c, hw3))


def crossA(Dr, z, c, w, q):
    return LX.tm2_add(LX.tm2_add(LX.tm2_sub(z, c), LX.tm2_mul(tm2C(w), Dr)), LX.tm2_mul(tm2C(q), LX.tm2_mul(Dr, Dr)))


def crossZ2(r, eps, rt, wub, qub, beta):
    return r + eps + ce(wub * beta, SC) + ce(qub * ce(beta * beta, SC), SC) <= rt


def crossZ1(rt, eps, wub, qub, betap, lb):
    return rt + eps + ce(wub * betap, SC) + ce(qub * ce(betap * betap, SC), SC) < 2 * lb


def _pieces(T, cvfull, r, C):
    Dr = crossDr(r, T["x2c"], T["hw2"], T["x3c"], T["hw3"], cvfull)
    x2, x3 = LX.tm2_varU(T["x2c"], T["hw2"]), LX.tm2_varV(T["x3c"], T["hw3"])
    cks = [x2, x3] + [cvfull[k] for k in range(2, 7)]
    eps = [LX.tm2_absUb(crossA(Dr, LX.tm3_toTM2(T["zCub"][k], 0), cks[k], C["w"][k], C["q"][k])) for k in range(7)]
    wub = [LX.tm2_absUb(tm2C(C["w"][k])) for k in range(7)]
    qub = [LX.tm2_absUb(tm2C(C["q"][k])) for k in range(7)]
    return Dr, eps, wub, qub


def cross_terms(T, cvfull, r, C):
    """(eps_k, beta, DrUb, wub_k, qub_k) of crossOk (T: x2c hw2 x3c hw3 zCub in tuple forms; cvfull = [x2T, x3T, cv2..cv6])."""
    Dr, eps, wub, qub = _pieces(T, cvfull, r, C)
    return eps, 2 * Dr[1], LX.tm2_absUb(Dr), wub, qub


def cross_req(eps, beta, wub, qub, r):
    """Z2 left-hand sides (the tube must have rt_k >= these)."""
    return [r + eps[k] + ce(wub[k] * beta, SC) + ce(qub[k] * ce(beta * beta, SC), SC) for k in range(7)]


def crossZ1Branch(rt, eps, wub, qub, DrUb, cvfull, wj, qj, ej, rtj):
    den = LX.tm2_absLb(tm2C(wj)) - ce(LX.tm2_absUb(tm2C(qj)) * DrUb, SC)
    if not (0 < den):
        return False
    betap = ce((rtj + ej) * SC, den)
    return all(crossZ1(rt[k], eps[k], wub[k], qub[k], betap, LX.tm2_absLb(cvfull[k])) for k in range(2, 7))


def cross_ok(T, cvfull, r, C):
    """1:1 mirror of crossOk r L C (spec v1.1). T: tile with x2c hw2 x3c hw3 zCub rTube sc (tuple forms). Returns (ok, why)."""
    if len(C["w"]) != 7 or len(C["q"]) != 7:
        return False, "shape"
    Dr, eps, wub, qub = _pieces(T, cvfull, r, C)
    if not (0 <= Dr[1]):
        return False, "dr_e"
    beta = 2 * Dr[1]
    rt = [fl(T["rTube"] * T["sc"][k], SC) for k in range(7)]
    for k in range(7):
        if not crossZ2(r, eps[k], rt[k], wub[k], qub[k], beta):
            return False, "z2_%d" % k
    DrUb = LX.tm2_absUb(Dr)
    if crossZ1Branch(rt, eps, wub, qub, DrUb, cvfull, C["w"][0], C["q"][0], eps[0], rt[0]):
        return True, "cross_w0"
    if crossZ1Branch(rt, eps, wub, qub, DrUb, cvfull, C["w"][1], C["q"][1], eps[1], rt[1]):
        return True, "cross_w1"
    return False, "z1"


def _d2(cv, x2, x3):
    F, _ = FD.fdef_point(cv, x2, x3)
    return F[6]


def cross_fit(zm, eps, x2c, hw2, x3c, hw3, use_q=True):
    """numeric (w, q) for a tile (floats in, C80 ints out). zm = the Fdef root at the tile centre (generator seed)."""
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
    if not (np.all(np.isfinite(w)) and np.all(np.isfinite(q))):
        return None
    return dict(w=[FT.c128_to_c80(complex(c)) for c in w], q=[FT.c128_to_c80(complex(c)) for c in q])


def cross_json(C):
    return dict(w=[[int(a), int(b)] for (a, b) in C["w"]], q=[[int(a), int(b)] for (a, b) in C["q"]])


def cross_from_json(c):
    """CrossData from the JSON tile key "cross" (spec v1.1: w, q; a stray v1 "j" is ignored, as the Lean record has no j)."""
    return dict(w=[(int(a), int(b)) for (a, b) in c["w"]], q=[(int(a), int(b)) for (a, b) in c["q"]])
