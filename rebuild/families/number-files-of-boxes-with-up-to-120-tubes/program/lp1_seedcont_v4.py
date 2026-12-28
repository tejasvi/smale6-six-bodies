"""follows the solutions near a root to the centre of a box, an earlier form"""
import os
import sys
import json
import time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import linear as LA
import mm_tm2_v1 as MT

BCUT = float(os.environ.get("BCUT", "0.3"))
DSMIN = float(os.environ.get("DSMIN", "1e-6"))
BUMP = float(os.environ.get("BUMP", "0.04"))
E2SKIP_THI = float(os.environ.get("E2SKIP_THI", repr((9.0 / 256) ** (1.0 / 3))))
E2MODE = os.environ.get("E2MODE", "auto")
P1T_HI = None


def pvals(P, ch):
    tau, m2, t = P
    return (tau if ch == "B" else tau ** 3), m2, t


def at(P0, P1, s):
    if s >= 1.0:
        return tuple(P1)
    P = [P0[i] + s * (P1[i] - P0[i]) for i in range(3)]
    P[2] = P[2] + 1j * BUMP * np.sin(np.pi * s)
    return tuple(P)


def dpds(P0, P1, s, ch):
    tau = P0[0] + s * (P1[0] - P0[0])
    dtau = P1[0] - P0[0]
    dp = dtau if ch == "B" else 3 * tau * tau * dtau
    dt = (P1[2] - P0[2]) + 1j * BUMP * np.pi * np.cos(np.pi * s)
    return np.array([dp, P1[1] - P0[1], dt], dtype=complex)


def corrector(w, P, ch, its=8):
    p, m2, t = pvals(P, ch)
    w = np.array(w, dtype=complex)
    for _ in range(its):
        Fv, Jw, _ = MT.jac_at(w, p, m2, t, ch)
        try:
            dw = LA.solve(Jw, -Fv)
        except np.linalg.LinAlgError:
            return None, False
        w = w + dw
        if not np.all(np.isfinite(w)):
            return None, False
        if np.max(np.abs(dw)) < 1e-13 * max(1.0, np.max(np.abs(w))):
            return w, True
    return w, False


def tangent(w, s, ch, P0, P1):
    p, m2, t = pvals(at(P0, P1, s), ch)
    _, Jw, Jp = MT.jac_at(w, p, m2, t, ch)
    return -LA.solve(Jw, LA.times(Jp, dpds(P0, P1, s, ch)))


def track(w0, ch, P0, P1, ds0=0.125):
    s, w, ds = 0.0, np.array(w0, dtype=complex), ds0
    nstep = nrej = 0
    w, ok = corrector(w, P0, ch, its=12)
    if not ok:
        return None, dict(fail="start")
    while s < 1.0 - 1e-15:
        h = min(ds, 1.0 - s)
        try:
            v = tangent(w, s, ch, P0, P1)
        except np.linalg.LinAlgError:
            return None, dict(fail="tangent", s=s)
        wp = w + h * v
        wc, ok = corrector(wp, at(P0, P1, s + h), ch)
        if ok and np.max(np.abs(wc - wp)) < 0.05 * max(1.0, np.max(np.abs(wc))):
            s, w = s + h, wc
            nstep += 1
            ds = min(2 * h, 0.25)
        else:
            nrej += 1
            ds = h / 2
            if ds < DSMIN:
                return None, dict(fail="step", s=s)
    return w, dict(steps=nstep, rej=nrej)


def to_L(w, ch, tau, eps):
    if ch == "X":
        return np.array([w[0], w[1], w[2] / eps ** 2, w[3] / eps ** 2, w[4], w[5], w[6] / eps ** 2])
    if ch == "B":
        return np.array([w[0], w[1], w[2], w[3], w[4], w[5], w[6] / tau ** 2])
    return np.array(w)


def run_track(ref, P1):
    P0 = (ref["tau"], ref["m2"], ref["t"])
    tau0, eps0 = P0[0], P0[0] ** 3
    tau1, m21, t1 = P1
    eps1 = tau1 ** 3
    m31 = 1 - eps1 - m21
    zz2, zz3 = MT.C2.zzT(t1, 1.0, MT.D2), MT.C2.zzT(t1, 1.0, MT.D3)
    near, _ = MT.C2.near_roots(eps1, m21, m31, zz2, zz3, eps1, 1.0)
    nu = [np.array([complex(near[k][0][0]), complex(near[k][0][1])]) for k in range(2)]
    res = dict(tau=tau1, m2=m21, t=t1, eps=eps1, m3=m31, d2=MT.D2, d3=MT.D3, roots={},
               cont=dict(ref=[tau0, ref["m2"], ref["t"]], fails=0, steps=0, rej=0))
    ok_all = True
    used = set()
    for rn in sorted(ref["roots"]):
        R = ref["roots"][rn]
        items = [("X", [complex(a, b) for a, b in c["z"]]) for c in R["X"]]
        refc = eps0 ** (-2.0 / 3)
        for c in R["L"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[6]) > BCUT * refc:
                be = (z[0] ** 2 * z[3] ** 2 - z[1] ** 2 * z[2] ** 2) / tau0 ** 4
                items.append(("B", z[:6] + [z[6] * tau0 ** 2, be]))
            else:
                items.append(("L", z))
        e2idx = set()
        if len(R["L"]) == 108:
            de2 = []
            for ich in range(len(R["X"]), len(items)):
                z = items[ich][1]
                de2.append((max(abs(z[2] / z[0] + 1), abs(z[3] / z[1] + 1)), ich))
            de2.sort()
            e2idx = set(i for _, i in de2[:12])
            res["cont"].setdefault("e2gap", {})[rn] = [de2[11][0], de2[12][0]]
        skip = bool(e2idx) and E2SKIP_THI is not None and P1T_HI is not None and P1T_HI <= E2SKIP_THI
        if E2MODE == "skip":
            skip = bool(e2idx)
        only = E2MODE == "only" and bool(e2idx)
        nL_expect = 108 - (12 if skip else 0) if len(R["L"]) == 108 else len(R["L"])
        nX_expect = 12
        if only:
            nL_expect, nX_expect, skip = 12, 0, False
        Lout, Xout, Lc = [], [], []
        nf = 0
        for ich, (ch, z) in enumerate(items):
            if skip and ich in e2idx:
                continue
            if only and ich not in e2idx:
                continue
            w, st = track(z, ch, P0, P1)
            if w is None:
                nf += 1
                res["cont"].setdefault("faillist", []).append([rn, ich, ch, st.get("fail"), st.get("s")])
                continue
            res["cont"]["steps"] += st["steps"]
            res["cont"]["rej"] += st["rej"]
            p, m2, t = pvals(P1, ch)
            w = MT.newton_at(w, p, m2, t, ch)
            F = MT.rows(list(w), p, m2, t, ch)
            r = float(max(abs(f) for f in F))
            wl = to_L(w, ch, tau1, eps1)
            Lc.append(wl)
            ent = dict(z=[[float(v.real), float(v.imag)] for v in (w if ch == "X" else wl)], res=r)
            (Xout if ch == "X" else Lout).append(ent)
        res["cont"]["fails"] += nf
        ut = np.array([Lc[0][0], Lc[0][1]]) if Lc else None
        k = None
        if ut is not None:
            dists = [float(np.max(np.abs(ut - nu[j])) / max(1.0, float(np.max(np.abs(nu[j]))))) for j in range(2)]
            k = int(np.argmin(dists))
            umatch = dists[k] < 1e-8 and k not in used
            used.add(k)
        else:
            umatch = False
        uspread = max(float(np.max(np.abs(np.array([v[0], v[1]]) - ut))) for v in Lc) if Lc else 1.0
        mind = 1e99
        for i in range(len(Lc)):
            for j in range(i + 1, len(Lc)):
                a, b = Lc[i], Lc[j]
                dd = float(np.max(np.abs(a - b) / np.maximum(1.0, np.maximum(np.abs(a), np.abs(b)))))
                mind = min(mind, dd)
        maxres = max([e["res"] for e in Lout + Xout] + [0.0])
        u2, u3 = (nu[k][0], nu[k][1]) if k is not None else (0j, 0j)
        qn = complex(MT_urow(u2, tau1, m21, t1)) if k is not None else complex(1.0)
        okr = (nf == 0 and len(Lout) == nL_expect and len(Xout) == nX_expect and umatch and uspread < 1e-8 and mind > 1e-6 and
               maxres < 1e-9)
        ok_all = ok_all and okr
        res["roots"][rn] = dict(u=[[float(u2.real), float(u2.imag)], [float(u3.real), float(u3.imag)]], qn_res=abs(qn),
                                n=len(Lout) + len(Xout), nL=len(Lout), nX=len(Xout), bad=nf, L=Lout, X=Xout, e2skip=skip, e2only=only,
                                check=dict(ok=okr, umatch=umatch, uspread=uspread, mindist=mind, maxres=maxres))
    res["ok"] = ok_all
    return res


def MT_urow(u2, tau, m2, t):
    import lp1_ptm_prog_v1 as PG
    return PG.urow([complex(u2)], tau, m2, t)[0]


def tag_of(w):
    return "b_" + "_".join(x.replace("/", "o").replace("-", "m") for x in w[:6])


def main():
    A = sys.argv
    mode = A[1]
    ref = json.load(open(A[2]))
    if mode == "track":
        global P1T_HI
        P1 = tuple(float(Fr(x)) for x in A[3:6])
        P1T_HI = P1[2] + (float(Fr(A[7])) if len(A) > 7 else 0.0)
        t0 = time.time()
        res = run_track(ref, P1)
        res["cont"]["t_hi"] = P1T_HI
        res["cont"]["e2skip_thi"] = E2SKIP_THI
        res["cont"]["secs"] = time.time() - t0
        json.dump(res, open(A[6], "w"))
        for rn, R in sorted(res["roots"].items()):
            print("%s n %d L %d X %d bad %d check %s" % (rn, R["n"], R["nL"], R["nX"], R["bad"], json.dumps(R["check"])))
        print("ok", res["ok"], "steps", res["cont"]["steps"], "rej", res["cont"]["rej"], "secs %.1f" % res["cont"]["secs"])
        sys.exit(0 if res["ok"] else 4)
    assert mode == "sweep"
    boxes = [ln.split() for ln in open(A[3]) if ln.split()]
    od = A[4]
    os.makedirs(od, exist_ok=True)
    prev = None
    with open(os.path.join(od, "sweep_summary.tsv"), "a") as fs:
        for w in boxes:
            P1 = tuple(float(Fr(x)) for x in w[:3])
            t0 = time.time()
            src = "prev"
            res = run_track(prev, P1) if prev is not None else None
            if res is None or not res["ok"]:
                src = "ref"
                res = run_track(ref, P1)
            res["cont"]["secs"] = time.time() - t0
            res["cont"]["src"] = src
            tg = tag_of(w)
            json.dump(res, open(os.path.join(od, "seeds_%s.json" % tg), "w"))
            fs.write("%s\t%s\t%s\t%d\t%d\t%.1f\n" % (tg, res["ok"], src, res["cont"]["fails"], res["cont"]["steps"],
                                                     res["cont"]["secs"]))
            fs.flush()
            print(tg, "ok", res["ok"], src, "fails", res["cont"]["fails"], "%.1fs" % res["cont"]["secs"], flush=True)
            prev = res if res["ok"] else prev


if __name__ == "__main__":
    main()
