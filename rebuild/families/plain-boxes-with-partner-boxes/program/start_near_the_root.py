"""start points at the centre of a box near a root: the solutions followed from the reference point; the four with X = Y get a chart of their own, W, and are found there by Newton's method"""
import cmath
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import linear as LA
import same_digits as SD
LAB = os.environ.get("LAB", "PM")
L2, L3 = {"MM": (-1, -1), "PM": (1, -1), "MP": (-1, 1)}[LAB]


def pickZ(Tp, Tm):
    """the factors of the first row"""
    return (Tp if L2 == 1 else Tm), (Tp if L3 == 1 else Tm)


def rows_W_lab(z, eps, m2, m3, Tp, Tm):
    """the equations of the chart W; only the first row knows the signs of the root"""
    Z2, Z3 = pickZ(Tp, Tm)
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, xi, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    xs = xi * xi
    G1 = Tp + m2 * Z2 * U2 + m3 * Z3 * U3
    G2 = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    w1 = C12 * C12 * (e2 * U2s - 1) * (1 - e4 * U2s * xs) - U2s
    w2 = C13 * C13 * (e2 * U3s - 1) * (rs - e4 * U3s * xs) - U3s * rs
    w3 = ga * ga * (U3s - U2s) * (U2s * rs - U3s) - U2s * U3s * rs
    w4 = m3 * U2s * (3 * de + 3 * e3 * de * de + e6 * de * de * de) - U2s * U3s + e3 * U2s * U3s * xs * xi
    Pw = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * xs - 1) * C12 * C12 * C12 * rs
          + m3 * U2s * C13 * C13 * C13 * (e6 * U3s * U3s * xs - rs))
    w5 = xi * Pw + m3 * U2s * ga * ga * ga * (rs * U2s * U2s - U3s * U3s)
    return [G1, G2, w1, w2, w3, w4, w5]


def uroot_lab(eps, m2, t, sign, U2g=None):
    """the root of the limit equation at these parameters, by Newton's method"""
    m3 = 1 - eps - m2
    T = t ** 3
    Tp, Tm = T + 1j, T - 1j
    Z2, Z3 = pickZ(Tp, Tm)
    if U2g is None:
        q = math.sqrt(m3 / m2)
        U2g = -Tp / (m2 * Z2 + sign * 1j * q * m3 * Z3)
    U2 = complex(U2g)
    e3 = eps ** 3
    for _ in range(80):
        U3 = -(Tp + m2 * Z2 * U2) / (m3 * Z3)
        dU3 = -m2 * Z2 / (m3 * Z3)
        B = e3 * U2 * U2 * U3 * U3 + m2 * U3 * U3 + m3 * U2 * U2
        dB = e3 * (2 * U2 * U3 * U3 + U2 * U2 * 2 * U3 * dU3) + m2 * 2 * U3 * dU3 + m3 * 2 * U2
        d = -B / dB
        U2 += d
        if abs(d) < 1e-16 * max(1, abs(U2)):
            break
    U3 = -(Tp + m2 * Z2 * U2) / (m3 * Z3)
    return U2, U3


def seed_W_lab(eps, m2, t, sign, s1, s2, s3=1):
    """a first guess in the chart W"""
    m3 = 1 - eps - m2
    e2 = eps * eps; e3 = e2 * eps
    U2, U3 = uroot_lab(eps, m2, t, sign)
    U2s, U3s = U2 * U2, U3 * U3
    C12 = s1 * SD.root(U2s / (e2 * U2s - 1))
    C13 = s2 * SD.root(U3s / (e2 * U3s - 1))
    r = (1 + e3 * U3s / m3) ** (1.0 / 3.0)
    de = (r - 1) / e3
    g = s3 * SD.root(U2s * U3s * r * r / ((U3s - U2s) * (U2s * r * r - U3s)))
    Pw0 = -U3s * (e3 * U2s + m2) * C12 ** 3 * r * r - m3 * U2s * C13 ** 3 * r * r
    xi = -m3 * U2s * g ** 3 * (r * r * U2s * U2s - U3s * U3s) / Pw0
    return np.array([U2, U3, xi, de, C12, C13, g], dtype=complex)


def jac(f, z, args):
    F0 = np.array(f(z, *args), dtype=complex)
    n = len(z)
    Jm = np.zeros((len(F0), n), dtype=complex)
    for j in range(n):
        d = 1e-7 * max(1.0, abs(z[j]))
        zp = z.copy(); zp[j] += d
        zm = z.copy(); zm[j] -= d
        Jm[:, j] = (np.array(f(zp, *args), dtype=complex) - np.array(f(zm, *args), dtype=complex)) / (2 * d)
    return F0, Jm


def newton(f, z, args, it=60, tol=1e-14):
    z = np.array(z, dtype=complex)
    for k in range(it):
        F0, Jm = jac(f, z, args)
        try:
            dz = LA.solve(Jm, -F0)
        except np.linalg.LinAlgError:
            return None, None
        z = z + dz
        if not np.all(np.isfinite(z)):
            return None, None
        if np.max(np.abs(dz)) < tol * max(1.0, np.max(np.abs(z))):
            F0, Jm = jac(f, z, args)
            return z, float(np.linalg.cond(Jm))
    return None, None


def rows_W_np(z, eps, m2, t):
    m3 = 1 - eps - m2
    return rows_W_lab(list(z), eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)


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
    env.update(D2=str(L2), D3=str(L3), VCROSS="off")
    env.setdefault("SEEDRES", "1e-4")          # tracker gate relaxed; the KEEPRES gate below applies to kept classes only
    cmd = [sys.executable, "-I", "-B", os.path.join(HERE, "lp1_seedcont_v7.py"), "track", ref, repr(tau), repr(m2c), repr(t), raw, ht]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=1800, env=env)
    print("seedcont %s tau %.6g m2 %.10g t %.6g rc %d | %s" % (LAB, tau, m2c, t, r.returncode, r.stdout.strip().replace("\n", " | ")[:600]),
          flush=True)
    if r.returncode not in (0, 4) or not os.path.exists(raw):
        print(r.stderr[-1500:], flush=True)
        sys.exit(4)
    d = json.load(open(raw))
    assert (int(d["d2"]), int(d["d3"])) == (L2, L3), ("track labels", d["d2"], d["d3"])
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
    out = dict(base="N", pins=[str(q) for q in pq], tau=tau, m2=m2c, t=t, d2=d["d2"], d3=d["d3"], roots={}, seeds=[], bcut=bcut, lab=LAB)
    rep = {}
    for rn, R in roots_used:
        lab = rn[1:]
        (u2r, u2i), (u3r, u3i) = R["u"]
        U2f = complex(u2r, u2i)
        cand = sorted(((abs(uroot_lab(eps, m2c, t, s)[0] - U2f) / max(1.0, abs(U2f)), s) for s in (1, -1)))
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
                starts.append(("asy(%d,%d)" % (s1, s2), seed_W_lab(eps, m2c, t, sign, s1, s2, 1)))
        sols = []
        for how, z0 in starts:
            zw, cond = newton(rows_W_np, z0, (eps, m2c, t))
            if zw is None:
                continue
            res = float(np.max(np.abs(rows_W_np(zw, eps, m2c, t))))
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
