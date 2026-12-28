"""start points for the same classes in a chart where they stay bounded"""
import os
import sys
import json
import time
import sympy as sp
import mpmath as mp
from fractions import Fraction as Fr

mp.mp.dps = int(os.environ.get("DPS", "60"))
LAB = os.environ.get("LAB", "MM")
assert LAB in ("MM", "PM")
L2, L3 = {"MM": (-1, -1), "PM": (1, -1)}[LAB]
I = sp.I
q, th, T, ik = sp.symbols('q th T ik', positive=True)
Z = sp.symbols('z0:7')
lam = th ** 3 * q ** 2
m2 = q ** 2
m3 = 1 - lam - m2
tau = th * q ** sp.Rational(2, 3)
g8 = tau ** 4
OFF = {"XEL": 200, "XEC": 206, "XBL": 224, "XBC": 230}
CHART = {"XEL": "NA", "XEC": "NB", "XBL": "NA", "XBC": "NB"}
KFILE = {"XEL": "MMBANDXE_XEL_trees_x4T%s.json", "XEC": "MMBANDXE_XEC_trees_x4T%s.json",
         "XBL": "MMBANDXB_XBL_trees_x4T%s.json", "XBC": "MMBANDXB_XBC_trees_x4T%s.json"}


def rows_of(fam):
    w2, v3, F, X3, C12, C13, C23 = Z
    v2 = q * w2
    if CHART[fam] == "NA":
        F1, Ey, Dl, C12_1, C23_1, w23 = q ** 2 * F, X3, X3 - q ** 2 * F, C12, q * C23, lam ** 2
    else:
        F1, Ey, Dl, C12_1, C23_1, w23 = F, F + g8 * q ** 2 * X3, q ** 2 * X3, q * C12, C23, 1
    A = (T + I) + m2 * (T + I * L2) * v2 + m3 * (T + I * L3) * v3
    B = lam ** 3 * v2 ** 2 * v3 ** 2 + m2 * v3 ** 2 + m3 * v2 ** 2
    R12 = C12_1 ** 2 * v2 ** 2 * F1 * (2 + T * F1) * (lam ** 2 * v2 ** 2 - 1) - v2 ** 4 * (1 + T * F1) ** 2
    R13 = C13 ** 2 * v3 ** 2 * Ey * (2 + T * Ey) * (lam ** 2 * v3 ** 2 - 1) - v3 ** 4 * (1 + T * Ey) ** 2
    R23 = (C23_1 ** 2 * v2 ** 2 * v3 ** 2 * (v3 ** 2 - v2 ** 2) * Dl * (2 + T * F1 + T * Ey)
           - v2 ** 4 * v3 ** 4 * (1 + T * F1) ** 2 * (1 + T * Ey) ** 2)
    if fam in ("XEL", "XEC"):
        G = (m2 * v2 * (L2 * (T + I) * F1 * (3 + 3 * T * F1 + T ** 2 * F1 ** 2) + (L2 - 1))
             + m3 * v3 * (L3 * (T + I) * Ey * (3 + 3 * T * Ey + T ** 2 * Ey ** 2) + (L3 - 1)))
    else:
        G = (m2 * q * w2 * (-L2 * (T + I) * F1 * (3 + 3 * T * F1 + T ** 2 * F1 ** 2) - (1 + L2))
             + m3 * v3 * (L3 * (T + I) * Ey * (3 + 3 * T * Ey + T ** 2 * Ey ** 2) + (L3 - 1)) - 2 * I * L2 * w2 * ik)
    K = v2 ** 2 * v3 ** 2 * (C12_1 ** 3 * (1 + T * Ey) ** 2 * (lam ** 2 * v2 ** 2 - (1 + T * F1) ** 2)
                             - C13 ** 3 * (1 + T * F1) ** 2 * (lam ** 2 * v3 ** 2 - (1 + T * Ey) ** 2)
                             - w23 * C23_1 ** 3 * (v2 ** 2 * (1 + T * Ey) ** 2 - v3 ** 2 * (1 + T * F1) ** 2))
    rows = [A, B, R12, R13, R23, G, K]
    scal = [1, q ** 2, q ** 4, 1, q ** 4, 1, q ** 2]
    out = [sp.expand(sp.expand(r) / s) for r, s in zip(rows, scal)]
    for k, r in enumerate(out):
        for term in sp.Add.make_args(r):
            assert term.as_powers_dict().get(q, 0) >= 0, (fam, k, term)
    return out


BUILT = {}


def get(fam):
    if fam not in BUILT:
        rows = rows_of(fam)
        J = sp.Matrix(rows).jacobian(sp.Matrix(Z))
        args = (q, th, T, ik) + Z
        BUILT[fam] = (sp.lambdify(args, rows, modules='mpmath'), sp.lambdify(args, list(J), modules='mpmath'))
    return BUILT[fam]


def seed_q0(fam, Tv, root, j, c):
    Tv = mp.mpf(Tv)
    v3 = -(Tv + 1j) / (Tv + 1j * L3)
    w2 = (-1j if root == 1 else 1j) * v3
    rr = (1j - Tv) / (1j + Tv)
    s = mp.cbrt(rr)
    E = (s - 1) / Tv if Tv != 0 else mp.mpc(0, mp.mpf(2) / 3)
    om = mp.exp(2j * mp.pi / 3)
    if CHART[fam] == "NA":
        C13 = mp.sqrt(-v3 ** 2 * s ** 2 / (E * (2 + Tv * E)))
        C12 = om ** j * C13
        F = -w2 ** 2 / (2 * C12 ** 2)
        C23 = mp.sqrt(w2 ** 2 * s ** 2 / (E * (2 + Tv * E))) * (1 if c == 0 else -1)
        return [w2, v3, F, E, C12, C13, C23]
    F = E
    C12 = mp.sqrt(-w2 ** 2 * s ** 2 / (F * (2 + Tv * F))) * (1 if c == 0 else -1)
    C13 = mp.sqrt(-v3 ** 2 * s ** 2 / (F * (2 + Tv * F)))
    C23 = mp.cbrt(-C13 ** 3 * s ** 2 / v3 ** 2) * om ** j
    D = w2 ** 2 * s ** 3 / (2 * C23 ** 2)
    return [w2, v3, F, D, C12, C13, C23]


def newton(fam, qv, thv, Tv, ikv, z, itmax=60):
    f, fj = get(fam)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 12))
    z = [mp.mpc(x) for x in z]
    for it in range(itmax):
        F = mp.matrix(f(qv, thv, Tv, ikv, *z))
        if mp.norm(F) < tol:
            return z
        Jl = fj(qv, thv, Tv, ikv, *z)
        Jm = mp.matrix(7, 7)
        for a in range(7):
            for k in range(7):
                Jm[a, k] = Jl[7 * a + k]
        try:
            dz = mp.lu_solve(Jm, F)
        except ZeroDivisionError:
            return None
        z = [z[k] - dz[k] for k in range(7)]
        if max(abs(x) for x in z) > mp.mpf(10) ** 15:
            return None
    F = mp.matrix(f(qv, thv, Tv, ikv, *z))
    return z if mp.norm(F) < mp.mpf(10) ** (-(mp.mp.dps // 2)) else None


def cont(fam, qc, thc, Tc, root, j, c, nst=24):
    z, qprev = seed_q0(fam, Tc, root, j, c), mp.mpf(0)
    steps, k = [qc * mp.mpf(i) / nst for i in range(1, nst + 1)], 0
    while k < len(steps):
        qv = steps[k]
        ikv = qv ** 3 / Tc if fam in ("XBL", "XBC") else mp.mpf(0)
        zz = newton(fam, qv, thc, Tc, ikv, z)
        if zz is None:
            if qv - qprev < mp.mpf(10) ** -6:
                return None
            steps.insert(k, (qprev + qv) / 2)
            continue
        z, qprev, k = zz, qv, k + 1
    return z


def tree_eval(e, env):
    k = next(iter(e))
    a = e[k]
    if k == "cst":
        return mp.mpc(a[0], a[1]) / mp.mpf(2) ** 80
    if k == "var":
        return env[a]
    if k == "pw":
        return tree_eval(a[0], env) ** a[1]
    if k == "neg":
        return -tree_eval(a[0], env)
    x, y = tree_eval(a[0], env), tree_eval(a[1], env)
    return x + y if k == "add" else (x - y if k == "sub" else x * y)


def main():
    basep, outp = sys.argv[1], sys.argv[2]
    fams = [x for x in (sys.argv[3] if len(sys.argv) > 3 else "XEL,XEC,XBL,XBC").split(",") if x]
    S = json.load(open(basep))
    roots = [int(x) for x in os.environ.get("ROOTS", "1,2").split(",")]
    fbr = {r: [x for x in os.environ.get("FAMS%d" % r, ",".join(fams)).split(",") if x] for r in (1, 2)}
    roots = [r for r in roots if fbr[r]]
    drop = set(tuple(int(v) for v in x.split(":")) for x in os.environ.get("DROP", "").split(",") if x.strip())
    kd = os.environ.get("KDIR", "")
    sfx = "" if LAB == "MM" else "_" + LAB
    allf = sorted(set(f for r in roots for f in fbr[r]))
    xb = os.environ.get("XBASE", "T")
    if xb.startswith("MAP:"):
        tag = xb[4:]
        kdm = ""
        trees = {}
    else:
        trees = {}
    muc, thc, tc = mp.mpf(S["mu"]), mp.mpf(S["th"]), mp.mpf(S["t"])
    qc, Tc = muc ** 6, tc ** 3
    if xb.startswith("MAP:"):
        pins = []
        for x in os.environ["PINC"].split(","):
            fq = Fr(x)
            pins.append(mp.mpf(fq.numerator) / fq.denominator)
    else:
        pins = {"T": [muc, thc, tc], "W": [muc, thc, tc / muc ** 6], "R": [tc ** (mp.mpf(1) / 6), thc, muc / tc ** (mp.mpf(1) / 6)]}[xb]
    out = dict(S)
    out["seeds"] = [s for s in S["seeds"] if (int(s["root"]), int(s["cls"])) not in drop] if os.environ.get("KEEPBASE", "1") == "1" else []
    t0 = time.time()
    stats, new = [], []
    for ri in roots:
        U2 = mp.mpc(*S["roots"][str(ri)]["U2"])
        bb = mp.mpc(*S["roots"][str(ri)]["b"]) if "b" in S["roots"][str(ri)] else None
        for f in fbr[ri]:
            for j in range(3):
                for c in range(2):
                    z = cont(f, qc, thc, Tc, ri, j, c)
                    rec = dict(fam=f, root=ri, j=j, c=c)
                    if z is None:
                        rec["fail"] = 1
                        stats.append(rec)
                        continue
                    env = {0: pins[0], 1: pins[1], 2: pins[2]}
                    for k, v in enumerate(z):
                        env[3 + k] = mp.mpc(v)
                    rmax = 0.0
                    rec.update(dU2=float(abs(z[0] - U2) / abs(U2)), db=float(abs(z[1] - bb) / abs(bb)) if bb is not None else None, rowmax=float(rmax))
                    stats.append(rec)
                    new.append(dict(fam=f, cls=OFF[f] + 2 * j + c, root=ri, z=[[float(mp.re(v)), float(mp.im(v))] for v in z]))
    out["seeds"] = out["seeds"] + new
    cnt = dict(out.get("counts") or {})
    for s in new:
        key = "%s%s" % (s["root"], s["fam"])
        cnt[key] = cnt.get(key, 0) + 1
    out["counts"] = cnt
    nfail = sum(1 for r in stats if r.get("fail"))
    worst = dict(dU2=max([r["dU2"] for r in stats if "dU2" in r] or [0.0]), rowmax=max([r["rowmax"] for r in stats if "rowmax" in r] or [0.0]))
    out["xebseeds"] = dict(script="xeb_seeds_lab_v2.py", lab=LAB, xbase=xb, base_seeds=basep, families={str(r): fbr[r] for r in roots}, roots=roots,
                           dropped=sorted(drop), nnew=len(new), nfail=nfail, worst=worst, secs=time.time() - t0)
    json.dump(out, open(outp, "w"))
    print("xeb_seeds %s %s %s: +%d seeds (%s), fails %d, worst |w2 - U2| rel %.1e, worst row %.1e, %.1fs" % (
        LAB, xb, os.path.basename(outp), len(new), ",".join(allf), nfail, worst["dU2"], worst["rowmax"], time.time() - t0), flush=True)
    for r in stats:
        if r.get("fail") or r.get("dU2", 0) > 1e-6 or r.get("rowmax", 0) > 1e-8:
            print("  FLAG", json.dumps(r), flush=True)


if __name__ == "__main__":
    main()
