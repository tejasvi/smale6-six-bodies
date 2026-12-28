import os
import sys
import json
import subprocess
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlab_common_v1 as WL
import numpy as np
LG = None
for _p in (__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../near'),):
    if os.path.isdir(_p):
        LG = _p
        break
def main():
    ref = sys.argv[1]
    pq = [Fr(x) for x in sys.argv[2:5]]
    outp = sys.argv[5]
    ht = sys.argv[6] if len(sys.argv) > 6 else "0"
    tol = float(os.environ.get("XYTOL", "0.05"))
    keepres = float(os.environ.get("KEEPRES", "1e-8"))
    tau, m2c, t = [float(q) for q in pq]
    eps = tau ** 3
    e3 = eps ** 3
    raw = outp + ".track.json"
    env = dict(os.environ)
    env.update(D2=str(WL.L2), D3=str(WL.L3), VCROSS="off")
    env.setdefault("SEEDRES", "1e-4")
    cmd = [sys.executable, "-I", "-B", os.path.join(LG, "starts_v7.py"), "track", ref, repr(tau), repr(m2c), repr(t), raw, ht]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, env=env)
    print("seedcont %s tau %.6g m2 %.10g t %.6g rc %d | %s" % (WL.LAB, tau, m2c, t, r.returncode, r.stdout.strip().replace("\n", " | ")[:600]),
          flush=True)
    if r.returncode not in (0, 4) or not os.path.exists(raw):
        print(r.stderr[-1500:], flush=True)
        sys.exit(4)
    d = json.load(open(raw))
    assert (int(d["d2"]), int(d["d3"])) == (WL.L2, WL.L3), ("track labels", d["d2"], d["d3"])
    SR = set(x.strip() for x in os.environ.get("SEEDROOTS", "").split(",") if x.strip())
    fails = d.get("cont", {}).get("faillist", [])
    bad_nonX = [f for f in fails if f[2] != "X" and (not SR or f[0][1:] in SR)]
    roots_used = [(rn, R) for rn, R in sorted(d["roots"].items()) if not SR or rn[1:] in SR]
    worst_kept, problems = 0.0, []
    if bad_nonX:
        problems.append("non-X track failures %s" % bad_nonX)
    for rn, R in roots_used:
        if not R.get("check", {}).get("umatch", False):
            problems.append("root %s no u-match" % rn)
        for c in R["L"]:
            worst_kept = max(worst_kept, c.get("res", 0.0))
        for c in R["X"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[2] / z[3] - 1) >= tol:
                worst_kept = max(worst_kept, c.get("res", 0.0))
    if worst_kept > keepres:
        problems.append("kept-class residual %.2e > %.0e" % (worst_kept, keepres))
    print("kept-class max residual %.2e; X track failures %d; problems %s" % (worst_kept, len(fails) - len(bad_nonX), problems), flush=True)
    if problems:
        sys.exit(4)
    bcut = 0.3
    refB = eps ** (-2.0 / 3)
    out = dict(base="N", pins=[str(q) for q in pq], tau=tau, m2=m2c, t=t, d2=d["d2"], d3=d["d3"], roots={}, seeds=[], bcut=bcut, lab=WL.LAB)
    rep = {}
    for rn, R in roots_used:
        lab = rn[1:]
        (u2r, u2i), (u3r, u3i) = R["u"]
        U2f = complex(u2r, u2i)
        cand = sorted(((abs(WL.uroot_lab(eps, m2c, t, s)[0] - U2f) / max(1.0, abs(U2f)), s) for s in (1, -1)))
        dU, sign = cand[0]
        out["roots"][lab] = dict(u2=[u2r, u2i], u3=[u3r, u3i], U2=[u2r, u2i])
        k = 0
        starts = []
        for c in R["X"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[2] / z[3] - 1) < tol:
                X, Y = z[2], z[3]
                starts.append(("xmap", np.array([z[0], z[1], 1 / X, (Y / X - 1) / e3, z[4], z[5], z[6] / X], dtype=complex)))
                continue
            out["seeds"].append(dict(fam="X", cls=k, root=int(lab), z=c["z"])); k += 1
        for c in R["L"]:
            z = [complex(a, b) for a, b in c["z"]]
            if abs(z[6]) > bcut * refB:
                u2, u3, x, y = z[0], z[1], z[2], z[3]
                be = (u2 * u2 * y * y - u3 * u3 * x * x) / tau ** 4
                zb = z[:6] + [z[6] * tau ** 2, be]
                out["seeds"].append(dict(fam="B", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zb]))
            else:
                out["seeds"].append(dict(fam="L", cls=k, root=int(lab), z=c["z"]))
            k += 1
        nxy = len(starts)
        for s1 in (1, -1):
            for s2 in (1, -1):
                starts.append(("asy(%d,%d)" % (s1, s2), WL.seed_W_lab(eps, m2c, t, sign, s1, s2, 1)))
        sols = []
        for how, z0 in starts:
            zw, cond = WL.newton(WL.rows_W_np, z0, (eps, m2c, t))
            if zw is None:
                continue
            res = float(np.max(np.abs(WL.rows_W_np(zw, eps, m2c, t))))
            if res > 1e-8:
                continue
            if zw[6].real < 0 or (zw[6].real == 0 and zw[6].imag < 0):
                zw = zw.copy()
                zw[4], zw[5], zw[6] = -zw[4], -zw[5], -zw[6]
            if any(float(np.max(np.abs(zw - q[1]))) < 1e-8 * max(1.0, float(np.max(np.abs(q[1])))) for q in sols):
                continue
            sols.append((how, zw, cond, res))
        for how, zw, cond, res in sols:
            out["seeds"].append(dict(fam="W", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zw], how=how, cond=cond, xi=float(abs(zw[2])),
                                     res=res)); k += 1
        rep[lab] = dict(sign=sign, dU2=float(dU), xy_tracked=nxy, nW=len(sols), max_xi=max([float(abs(s[1][2])) for s in sols] or [float("nan")]))
        print("root %s: %d X = Y X-classes tracked (dropped), %d chart W classes, sign %+d (dU2 %.1e)" % (lab, nxy, len(sols), sign, dU), flush=True)
    cnt = {}
    for s in out["seeds"]:
        key = (s["root"], s["fam"])
        cnt[key] = cnt.get(key, 0) + 1
    out["counts"] = {"%d%s" % kk: v for kk, v in sorted(cnt.items())}
    out["wseeds"] = rep
    json.dump(out, open(outp, "w"))
    print("counts", out["counts"], flush=True)
    bad = [lab for lab, v in rep.items() if v["nW"] != 4]
    sys.exit(0 if not bad else 5)
if __name__ == "__main__":
    main()
