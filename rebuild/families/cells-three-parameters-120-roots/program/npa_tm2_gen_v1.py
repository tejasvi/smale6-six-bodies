#!/usr/bin/env python3
"""npa_tm2_gen_v1.py: records of order 2 around a root: Newton steps in double precision, slopes, approximate inverse, search of the radii,
and the same checks in exact integers as Lean makes them. Expression trees: ('cst', re, im) with integers over 2^80, ('var', i), ('add' | 'sub' | 'mul', a, b), ('neg' | 'conj', a)."""
import os, sys, json, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ext"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from fractions import Fraction
import gk_aa_v1 as GA          # frozen copy, imported first so gk_tm2_v1 reuses it
import gk_tm2_v1 as TM         # frozen copy
import npa_ce_v1 as C

SC = GA.SC


def parse_box(s):
    lo, hi = [], []
    for part in s.split(","):
        a, b = part.split(":")
        lo.append(Fraction(a)); hi.append(Fraction(b))
    return lo, hi


def realify(Mc):
    n = Mc.shape[0]
    R = np.zeros((2 * n, 2 * n))
    R[:n, :n] = Mc.real; R[:n, n:] = -Mc.imag; R[n:, :n] = Mc.imag; R[n:, n:] = Mc.real
    return R


class Kind:
    def __init__(self, spec, k, n, H):
        self.k, self.n = k, n
        self.F = [C.load(t, H) for t in spec["rows"]]
        assert len(self.F) == n
        self.kills = {kid: C.load(t, H) for kid, t in spec["kills"].items()}
        self.ex = C.load(spec["ex"], H)
        self.ey = C.load(spec["ey"], H)
        self.sg = spec.get("sg", [])
        N = k + n
        self.S = [[GA.slope3(self.F[i], k + j, N) for j in range(n)] for i in range(n)]

    def jac(self, p, z):
        k, n = self.k, self.n
        N = k + n
        env = C.ad_env(list(p) + list(z), N)
        memo = {}
        Fv = np.zeros(n, dtype=complex)
        J = np.zeros((n, N), dtype=complex)
        for i, f in enumerate(self.F):
            v, g = C.adeval(f, env, N, memo)
            Fv[i] = v
            if g is not None:
                J[i, :] = g
        return Fv, J[:, k:], J[:, :k]

    def newton(self, p, z, it=40):
        z = np.array(z, dtype=complex)
        last = None
        for _ in range(it):
            Fv, Jz, _ = self.jac(p, z)
            dz = np.linalg.solve(Jz, -Fv)
            z = z + dz
            if not np.all(np.isfinite(z)):
                return z, False
            sz = float(np.max(np.abs(dz)))
            if sz <= 1e-16 * max(1.0, float(np.max(np.abs(z)))):
                return z, True
            if last is not None and sz > 0.5 * last and sz < 1e-11 * max(1.0, float(np.max(np.abs(z)))):
                return z, True          # round-off stagnation
            last = sz
        return z, bool(last is not None and last < 1e-9)


def make_record(K, pc, h, z0, fd):
    """KDataT dict at the box centre pc (floats), half-widths h (floats)"""
    k, n = K.k, K.n
    _, Jz, Jp = K.jac(pc, z0)
    Yc = np.linalg.inv(Jz)
    V = -Yc @ Jp
    Y1 = []
    for t in range(k):
        d = fd * h[t] if h[t] > 0 else fd
        dp = np.zeros(k); dp[t] = d
        zp, okp = K.newton(pc + dp, z0 + V @ dp)
        zm, okm = K.newton(pc - dp, z0 - V @ dp)
        _, Jpp, _ = K.jac(pc + dp, zp)
        _, Jmm, _ = K.jac(pc - dp, zm)
        Y1.append((np.linalg.inv(Jpp) - np.linalg.inv(Jmm)) / (2 * d))
    D = dict(k=k, n=n, F=K.F)
    D["pc"] = [int(round(pc[t] * SC)) for t in range(k)]
    D["h"] = [int(round(h[t] * SC)) for t in range(k)]
    D["cR"] = [int(round(z0[j].real * SC)) for j in range(n)]
    D["cI"] = [int(round(z0[j].imag * SC)) for j in range(n)]
    Vr = [[0] * k for _ in range(2 * n)]
    for j in range(n):
        for t in range(k):
            Vr[j][t] = int(round(V[j, t].real * SC)); Vr[n + j][t] = int(round(V[j, t].imag * SC))
    D["V"] = Vr
    Yr = realify(Yc)
    D["Y"] = [[int(round(Yr[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)]
    D["Y1"] = []
    for t in range(k):
        Y1r = realify(Y1[t])
        D["Y1"].append([[int(round(Y1r[a, b] * SC)) for b in range(2 * n)] for a in range(2 * n)])
    return D, float(np.linalg.cond(Jz))


def tune(D, S, iters=30):
    """radius tuning on the exact mirror (start r = 2 |YF| + 1, iterate r <- 1.3 (YF + M r) / SC + 1)"""
    n = D["n"]; m2 = 2 * n
    D["rR"], D["rI"] = [1] * n, [1] * n
    YFm, Mm = TM.parts(D, S)
    r = [2 * YFm[a] + 1 for a in range(m2)]
    for it in range(iters):
        D["rR"], D["rI"] = r[:n], r[n:]
        YFm, Mm = TM.parts(D, S)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        if all(T[a] < r[a] * SC for a in range(m2)):
            ok, worst = TM.kcheck(D, S)
            return ok, worst, it + 1
        contr = max(sum(Mm[a][b] for b in range(m2)) for a in range(m2)) / SC
        if contr >= 1.0:
            return False, contr, it + 1
        r = [max(r[a], (13 * T[a]) // (10 * SC) + 1) for a in range(m2)]
    return False, None, iters


def tune_perron(D, S, iters=12, margin=1.3):
    """radius tuning with PERRON-weighted radii (the Lean check is componentwise: YF_a + sum_b |M_ab| r_b < r_a):
    r <- (I - |M|)^(-1) (margin YF + delta), |M| recomputed at each new r (slopes over the radius box); stops when the exact
    componentwise condition holds (then verified by TM.kcheck) or the Perron root of |M| reaches 1"""
    n = D["n"]; m2 = 2 * n
    D["rR"], D["rI"] = [1] * n, [1] * n
    YFm, Mm = TM.parts(D, S)
    r = [2 * YFm[a] + 1 for a in range(m2)]
    rho = None
    for it in range(iters):
        D["rR"], D["rI"] = r[:n], r[n:]
        YFm, Mm = TM.parts(D, S)
        T = [YFm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        if all(T[a] < r[a] * SC for a in range(m2)):
            ok, worst = TM.kcheck(D, S)
            return ok, worst, it + 1, rho
        Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
        ev = np.linalg.eigvals(Mf)
        rho = float(np.max(np.abs(ev)))
        if not np.isfinite(rho) or rho >= 0.999:
            return False, rho, it + 1, rho
        yf = np.array([YFm[a] / SC for a in range(m2)])
        try:
            rn = np.linalg.solve(np.eye(m2) - Mf, margin * yf + 1e-30)
        except np.linalg.LinAlgError:
            return False, rho, it + 1, rho
        if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
            return False, rho, it + 1, rho
        r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
    return False, None, iters, rho


def posT(D, e):
    """mirror of TM2GK.ChecksT.posT: real part TM of e over the box X(p): tdev < c"""
    k, n = D["k"], D["n"]; N = k + n
    X = TM.Ctx(k, D["h"]); P = X.P

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D["pc"][t], lin, {p: 0 for p in P}, 0), TM.tconst(0, k))

    def unk(j):
        return ((D["cR"][j], list(D["V"][j][:k]), {p: 0 for p in P}, D["rR"][j]),
                (D["cI"][j], list(D["V"][n + j][:k]), {p: 0 for p in P}, D["rI"][j]))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k)
        return (TM.tconst(0, k), TM.tconst(0, k))
    Tm = TM.ceval(e, envX, X, {})[0]
    dev = TM.linmag(Tm, X.h) + TM.quadmag(Tm, X.h) + Tm[3]
    return dev < Tm[0], (Tm[0] - dev) / max(abs(Tm[0]), 1)


def nzE(D, e):
    """mirror of HRA1.RA.nzE: the affine range of e over the box excludes 0 in the real or the imaginary part"""
    if not all(ht >= 0 for ht in D["h"]):
        return False
    z = GA.aeval_box(D, e)
    h = D["h"]
    re_ok = GA.arad(z[0], h) < abs(z[0][0])
    im_ok = GA.arad(z[1], h) < abs(z[1][0])
    return bool(re_ok or im_ok)


def kill_order(K, pc, z0):
    """kill ids ordered by the float value Re e / |e| at the centre (largest first)"""
    env = list(pc) + list(z0)
    sc = []
    for kid, e in K.kills.items():
        v = C.feval(e, env)
        sc.append((-(v.real / max(abs(v), 1e-300)), kid))
    sc.sort()
    return [kid for _, kid in sc]


def main():
    tp, sp, boxs, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    i0 = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    i1 = int(sys.argv[6]) if len(sys.argv) > 6 else 10 ** 9
    TR = json.load(open(tp))
    k, n = int(TR["k"]), int(TR["n"])
    lo, hi = parse_box(boxs)
    assert len(lo) == k
    pcF = [(lo[t] + hi[t]) / 2 for t in range(k)]
    hF = [(hi[t] - lo[t]) / 2 for t in range(k)]
    pc = np.array([float(x) for x in pcF]); h = np.array([float(x) for x in hF])
    S = json.load(open(sp))
    only = os.environ.get("ONLY")
    only = set(only.split(",")) if only else None
    H = {}
    kinds = {}
    t0 = time.time()
    for key, spec in TR["kinds"].items():
        if only is None or key in only:
            kinds[key] = Kind(spec, k, n, H)
    t_load = time.time() - t0
    fd = float(os.environ.get("FDSTEP", "1e-6"))
    nit = int(os.environ.get("NEWTON_IT", "40"))
    mt = int(os.environ.get("MAXTUNE", "30"))
    nok = 0; nall = 0
    with open(out, "w") as fo:
        for s in S["seeds"][i0:i1]:
            key = s["key"]
            if key not in kinds:
                continue
            K = kinds[key]
            ts = time.time()
            z = np.array([complex(float(a), float(b)) for a, b in s["zeta"]])
            z0, conv = K.newton(pc, z, nit)
            rec = {"key": key, "idx": s["idx"], "conv": conv, "dz_seed": float(np.max(np.abs(z0 - z)))}
            try:
                D, cond = make_record(K, pc, h, z0, fd)
                t1 = time.time()
                if os.environ.get("TUNE", "perron") == "perron":
                    ok, worst, its, prho = tune_perron(D, K.S)
                    rec["perron"] = prho
                else:
                    ok, worst, its = tune(D, K.S, mt)
                t2 = time.time()
                rec.update(ok=bool(ok), worst=worst, tune_it=its, cond=cond, t_rec=round(t1 - ts, 2), t_tune=round(t2 - t1, 2))
                kid_ok, kmg = None, None
                if ok:
                    for kid in kill_order(K, pc, z0):
                        pk, mg = posT(D, K.kills[kid])
                        if pk:
                            kid_ok, kmg = kid, mg
                            break
                t3 = time.time()
                nzx = nzE(D, K.ex) if ok else False
                nzy = nzE(D, K.ey) if ok else False
                rec.update(kill=kid_ok, kill_margin=kmg, nzx=nzx, nzy=nzy, t_kill=round(t3 - t2, 2), t_nz=round(time.time() - t3, 2))
                for f in ("k", "n", "pc", "h", "cR", "cI", "V", "rR", "rI", "Y", "Y1"):
                    rec[f] = D[f]
                rec["rmax"] = max(max(D["rR"]), max(D["rI"])) / SC
            except Exception as ex:
                rec.update(ok=False, error=repr(ex)[:300])
            rec["t_all"] = round(time.time() - ts, 2)
            good = bool(rec.get("ok") and rec.get("kill") and rec.get("nzx") and rec.get("nzy"))
            rec["good"] = good
            nok += good; nall += 1
            fo.write(json.dumps(rec) + "\n"); fo.flush()
            print("seed %d %s conv %s ok %s worst %s kill %s nz %s/%s rmax %.3g t %.1fs" % (
                s["idx"], key, conv, rec.get("ok"), rec.get("worst"), rec.get("kill"), rec.get("nzx"), rec.get("nzy"),
                rec.get("rmax", -1), rec["t_all"]), flush=True)
    print("DONE %d / %d good; load %.1fs; total %.1fs" % (nok, nall, t_load, time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
