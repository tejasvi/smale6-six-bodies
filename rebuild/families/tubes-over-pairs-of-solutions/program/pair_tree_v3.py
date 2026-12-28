"""Tree of tiles for one pair of a solution and a collinear solution; each tile is marked near or far."""
#!/usr/bin/env python3
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import fdef_tile_v1 as FD  # noqa: E402
import same_numbers as SN  # noqa: E402

LX, T5, FT = FD.LX, FD.T5, FD.FT
SC, fl, ce = FD.SC, FD.fl, FD.ce
SQ3 = math.sqrt(3.0)
RTRIV = 1 << 20          # U_triv radius (scale 2^80): ~8.3e-19
HMAX = Fraction(1, 128)   # straddling tiles: split along the line until this size
C_2I = (0, 2 * SC)


def c80(z):
    return FT.c128_to_c80(complex(z))


def colval(eps, x2, x3):
    return np.array([x2, x3, eps[0] * 2j / (1j - x2), eps[1] * 2j / (-1j - x2), eps[2] * 2j / (1j - x3),
                     eps[3] * 2j / (-1j - x3), eps[4] * 2j / (x2 - x3)], dtype=np.complex128)


def tm2_const(c):
    return ([c80(c), LX.C_ZERO, LX.C_ZERO, LX.C_ZERO, LX.C_ZERO, LX.C_ZERO], 0)


def fit_tm2(f, x2c, hw2, x3c, hw3):
    """least-squares degree-2 fit of f(u, v) on a 5x5 grid -> 6 complex coefficients (a0, u, v, u^2, uv, v^2)."""
    pts = [(u, v) for u in np.linspace(-1, 1, 5) for v in np.linspace(-1, 1, 5)]
    A = np.array([[1, u, v, u * u, u * v, v * v] for (u, v) in pts], dtype=float)
    b = np.array([f(x2c + hw2 * u, x3c + hw3 * v) for (u, v) in pts], dtype=np.complex128)
    co, *_ = np.linalg.lstsq(A, b, rcond=None)
    return ([c80(c) for c in co], 0)


def cv_approx(eps, x2c_i, hw2_i, x3c_i, hw3_i):
    """TM2 approximants of the collinear coordinates with certified errors (exact)."""
    x2c, hw2, x3c, hw3 = x2c_i / SC, hw2_i / SC, x3c_i / SC, hw3_i / SC
    x2T, x3T = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    out = [x2T, x3T]
    Ls = [LX.tm2_subFromC(LX.C_I, x2T), LX.tm2_subFromC(LX.C_NEGI, x2T), LX.tm2_subFromC(LX.C_I, x3T),
          LX.tm2_subFromC(LX.C_NEGI, x3T), LX.tm2_sub(x2T, x3T)]
    delta = (x3c_i - hw3_i) - (x2c_i + hw2_i)   # min (x3 - x2) on the tile, scale 2^80
    if delta <= 0:
        return None
    for j in range(5):
        P = fit_tm2(lambda a, b, j=j: colval(eps, a, b)[2 + j], x2c, hw2, x3c, hw3)
        num = (eps[j] * C_2I[0], eps[j] * C_2I[1])
        G = LX.tm2_subFromC(num, LX.tm2_mul(P, Ls[j]))
        g = LX.tm2_absUb(G)
        e = g if j < 4 else ce(g * SC, delta)
        out.append((P[0], e + 2))
    return out


def evalD2_TM2(v, x2, x3):
    """D2 = Q R2 - P T2 in TM2 from TM2 inputs v = [v02, v12, v03, v13, v23]."""
    a, b, c, d, e = [LX.tm2_mul(LX.tm2_mul(w, w), w) for w in v]
    amc, bmd = LX.tm2_sub(a, c), LX.tm2_sub(b, d)
    s1, s2 = LX.tm2_sub(amc, bmd), LX.tm2_add(amc, bmd)
    P = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x3, s2)))
    Q = LX.tm2_add(s1, LX.tm2_muli(LX.tm2_mul(x2, s2)))
    S = LX.tm2_addC(LX.tm2_sub(LX.tm2_add(a, d), e), (-SC, 0))
    adme = LX.tm2_sub(LX.tm2_mul(a, d), e)
    amb, apb = LX.tm2_sub(a, b), LX.tm2_add(a, b)
    G3 = LX.tm2_add(amb, LX.tm2_muli(LX.tm2_mul(x3, apb)))
    G2 = LX.tm2_add(amb, LX.tm2_muli(LX.tm2_mul(x2, apb)))
    R2 = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x3, adme))), LX.tm2_mul(S, G3))
    T2 = LX.tm2_sub(LX.tm2_muli(LX.tm2_sc(2, LX.tm2_mul(x2, adme))), LX.tm2_mul(S, G2))
    return LX.tm2_sub(LX.tm2_mul(Q, R2), LX.tm2_mul(P, T2))


def near_far(z_cub_i, rTube_i, sc, cv, x2c_i, hw2_i, x3c_i, hw3_i):
    """returns 'NEAR', 'FAR' or None (exact)."""
    x2T, x3T = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    rt = [fl(rTube_i * sc[k], SC) for k in range(7)]
    # U_triv sign exclusion (needed in both cases): |vcol_k| > r_k
    for k in range(2, 7):
        if not (LX.tm2_absLb(cv[k]) > RTRIV):
            return None
    # NEAR
    near = True
    for k in range(7):
        diff = LX.tm2_sub(LX.tm3_toTM2(z_cub_i[k], 0), cv[k])
        if not (LX.tm2_absUb(diff) + RTRIV <= rt[k]):
            near = False; break
    if near:
        if all(rt[k] < LX.tm2_absLb(cv[k]) for k in range(2, 7)):
            return "NEAR"
    # FAR (i): W-box excludes W = Z
    w2 = LX.tm2_sub(LX.tm3_toTM2(z_cub_i[0], 0), x2T)
    w3 = LX.tm2_sub(LX.tm3_toTM2(z_cub_i[1], 0), x3T)
    if not (LX.tm2_absLb(w2) > rt[0] or LX.tm2_absLb(w3) > rt[1]):
        return None
    # FAR (ii): D2 != 0 on U_triv(tile)
    vb = [(cv[k][0], cv[k][1] + RTRIV) for k in range(2, 7)]
    D = evalD2_TM2(vb, x2T, x3T)
    if LX.tm2_absLb(D) > 0:
        return "FAR"
    return None


def near_req(z_cub_i, cv):
    """per-component required tube radius (scale 2^80) for NEAR: absUb(zCub_k - cv_k) + r."""
    req = []
    for k in range(7):
        diff = LX.tm2_sub(LX.tm3_toTM2(z_cub_i[k], 0), cv[k])
        req.append(LX.tm2_absUb(diff) + RTRIV)
    return req


def tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, req):
    """Krawczyk with the tube forced to contain the collinear tube: rTube * sc_k >= req_k, PF weights iterated."""
    x2_3, x3_3 = LX.tm3_varU(x2c_i, hw2_i), LX.tm3_varV(x3c_i, hw3_i)
    x2_2, x3_2 = LX.tm2_varU(x2c_i, hw2_i), LX.tm2_varV(x3c_i, hw3_i)
    fs = FD.evalFdef_Hyb(z_cub_i, x2_3, x3_3)
    yf = [T5.rowDotF_Hyb(Y_lin_i[i], *fs) for i in range(7)]
    v = np.array(base_sc, dtype=float)
    for _ in range(10):
        v = v / max(v)
        sc = [max(1, FT.f64_to_i80(float(s))) for s in v]
        r_tube_i = max(ce((req[k] + 2) * SC, sc[k]) + 2 for k in range(7))
        r_tube_i = max(r_tube_i, 1 << 28)
        uTube = [LX.tm3_toTM2(z_cub_i[i], fl(r_tube_i * sc[i], SC)) for i in range(7)]
        J = FD.evalJDef_TM2(uTube, x2_2, x3_2)
        M = np.zeros((7, 7)); rho = []
        for i in range(7):
            r = Y_lin_i[i]; rn = 0
            for c in range(7):
                ms = FD.COL_ROWS_DEF[c]
                acc = LX.tm2_mulLin(r[ms[0]], J[(ms[0], c)])
                for m in ms[1:]:
                    acc = LX.tm2_add(acc, LX.tm2_mulLin(r[m], J[(m, c)]))
                q = LX.tm2_subFromC(LX.C_ONE, acc) if c == i else acc
                u = LX.tm2_absUb(q); M[i, c] = u / SC + 1e-18
                rn += ce(u * sc[c], sc[i])
            rho.append(rn)
        if all(100 * rn < 60 * SC for rn in rho):
            r_cert_req = 1 << 22
            for i in range(7):
                rc_lo_need = ce((yf[i] + 2) * SC, SC - rho[i]) + 4
                r_cert_req = max(r_cert_req, ce((rc_lo_need + 2) * SC, sc[i]))
            r_cert_i = max(r_cert_req + r_cert_req // 20 + 64, 1 << 24)
            ok = all(10 < fl(r_tube_i * sc[i], SC) and 0 < fl(r_cert_i * sc[i], SC) and
                     100 * ce(r_cert_i * sc[i], SC) < 70 * fl(r_tube_i * sc[i], SC) and
                     100 * (yf[i] + ce(rho[i] * fl(r_tube_i * sc[i], SC), SC)) < 85 * fl(r_tube_i * sc[i], SC) and
                     yf[i] + ce(rho[i] * fl(r_cert_i * sc[i], SC), SC) < fl(r_cert_i * sc[i], SC) for i in range(7))
            if ok:
                uCert = [LX.tm3_toTM2(z_cub_i[i], ce(r_cert_i * sc[i], SC)) for i in range(7)]
                okc, why = FD.modeC_kill_exact(uCert, x2_2, x3_2)
                if okc:
                    return True, r_cert_i, r_tube_i, sc, "near_ok_%.3f" % (max(rho) / SC)
                return False, 0, 0, None, "modeC_fail"
        # PF update biased to the requirement: weights proportional to req and to the PF vector
        w = SN.mul(M, v)
        w = w / max(np.max(w), 1e-300)
        rq = np.array([max(req[k], 1) for k in range(7)], dtype=float)
        rq = rq / rq.max()
        v = np.clip(np.maximum(w, rq), 1e-9, None)
    return False, 0, 0, None, "near_rho"


def straddles(line, x2lo, x2hi, x3lo, x3hi):
    if line == "x2":
        return x2lo <= SQ3 <= x2hi
    if line == "x3":
        return x3lo <= SQ3 <= x3hi
    return False


def run(z_seed, eps, x2lo, x2hi, x3lo, x3hi, line, depth, maxdepth, st):
    x2c_i, hw2_i = int((x2lo + x2hi) / 2 * SC), int((x2hi - x2lo) / 2 * SC)
    x3c_i, hw3_i = int((x3lo + x3hi) / 2 * SC), int((x3hi - x3lo) / 2 * SC)
    w = FD.build_witness_fdef(z_seed, x2lo, x2hi, x3lo, x3hi)
    kind = None
    if w is not None:
        z_cub_i, Y_lin_i, zm, base_sc = w
        z_seed = zm
        cv = cv_approx(eps, x2c_i, hw2_i, x3c_i, hw3_i)
        res = FD.exact_fdef_tune(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc)
        if res[0] and cv is not None:
            kind = near_far(z_cub_i, res[2], res[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
            if kind is None:
                req = near_req(z_cub_i, cv)
                res2 = tune_near(x2c_i, hw2_i, x3c_i, hw3_i, z_cub_i, Y_lin_i, base_sc, req)
                if res2[0]:
                    k2 = near_far(z_cub_i, res2[2], res2[3], cv, x2c_i, hw2_i, x3c_i, hw3_i)
                    if k2 == "NEAR":
                        kind = "NEAR"
                    else:
                        st["bigfail"]["near_check_" + str(k2)] = st["bigfail"].get("near_check_" + str(k2), 0) + 1
                else:
                    st["bigfail"][res2[4]] = st["bigfail"].get(res2[4], 0) + 1
        elif not res[0]:
            st["fail"][res[4]] = st["fail"].get(res[4], 0) + 1
    if kind is not None:
        st[kind] += 1
        st["depth"][depth] = st["depth"].get(depth, 0) + 1
        return True
    if depth >= maxdepth:
        st["dead"].append([float(x2lo), float(x2hi), float(x3lo), float(x3hi)])
        return False
    if straddles(line, x2lo, x2hi, x3lo, x3hi):
        if line == "x2":
            splitx = not ((x3hi - x3lo) > HMAX)
        else:
            splitx = (x2hi - x2lo) > HMAX
    else:
        splitx = (x2hi - x2lo) >= (x3hi - x3lo)
    ok = True
    if splitx:
        xm = (x2lo + x2hi) / 2
        ok &= run(z_seed, eps, x2lo, xm, x3lo, x3hi, line, depth + 1, maxdepth, st)
        ok &= run(z_seed, eps, xm, x2hi, x3lo, x3hi, line, depth + 1, maxdepth, st)
    else:
        ym = (x3lo + x3hi) / 2
        ok &= run(z_seed, eps, x2lo, x2hi, x3lo, ym, line, depth + 1, maxdepth, st)
        ok &= run(z_seed, eps, x2lo, x2hi, ym, x3hi, line, depth + 1, maxdepth, st)
    return ok


def main():
    cid, kgen = int(sys.argv[1]), int(sys.argv[2])
    eps = [1 if ch == "+" else -1 for ch in sys.argv[3]]
    x2lo, x2hi, x3lo, x3hi = [Fraction(s) for s in sys.argv[4:8]]
    line, maxdepth, out = sys.argv[8], int(sys.argv[9]), sys.argv[10]
    meta = {m["cid"]: m for m in json.load(open(FD.PAR + "/hpure_giant354_bfs_meta_v1.json"))}
    b = [float(Fraction(s)) for s in meta[cid]["box"]]
    xc, yc = (b[0] + b[1]) / 2, (b[2] + b[3]) / 2
    Z = np.load(FD.PAR + "/hpure_giant354_bfs_seeds_v1.npz")[f"c{cid}"].astype(np.complex128)
    z = FD.newton_fdef(Z[kgen].copy(), xc, yc)
    tx, ty = float((x2lo + x2hi) / 2), float((x3lo + x3hi) / 2)
    for s in range(1, 41):
        t = s / 40
        z = FD.newton_fdef(z, (1 - t) * xc + t * tx, (1 - t) * yc + t * ty, iters=20)
    st = dict(NEAR=0, FAR=0, depth={}, fail={}, bigfail={}, dead=[])
    t0 = time.time()
    ok = run(z, eps, x2lo, x2hi, x3lo, x3hi, line, 0, maxdepth, st)
    st["ok"], st["wall_s"] = ok, round(time.time() - t0, 1)
    st["ndead"] = len(st["dead"]); st["dead"] = st["dead"][:12]
    print(json.dumps(dict(cid=cid, kgen=kgen, eps=sys.argv[3], **st)))
    json.dump(dict(cid=cid, kgen=kgen, **st), open(out, "w"))


if __name__ == "__main__":
    main()
