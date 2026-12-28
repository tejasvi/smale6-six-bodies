"""the limits of the classes, their equations and derivatives, Newton steps"""
import os
import sys
import json
import time
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import linear as LA
import sympy as sp
import mpmath as mp
import mm_band_rows_lab_v1 as R

DPS = int(os.environ.get("DPS", "50"))
NSUB = int(os.environ.get("NSUB", "8"))
T3CUT = float(os.environ.get("T3CUT", "0.3"))
LAB = os.environ.get("LAB", "MM")
assert LAB in ("MM", "PM", "MP"), LAB
D2, D3 = {"MM": (-1, -1), "PM": (1, -1), "MP": (-1, 1)}[LAB]
assert R.LAB == LAB, (R.LAB, LAB)
if LAB == "MP":
    T3CUT = float("inf")
mp.mp.dps = DPS

M = R.build()
KEYS = list(M.keys())
PAR = [R.mu, R.th, R.t, R.ah, R.b]


def mk(key):
    Z, rows, tmap = M[key]
    F = [r for _, r in rows]
    J = [[sp.diff(f, z) for z in Z] for f in F]
    fn = sp.lambdify(PAR + Z, F, "numpy")
    jn = sp.lambdify(PAR + Z, J, "numpy")
    fm = sp.lambdify(PAR + Z, F, "mpmath")
    jm = sp.lambdify(PAR + Z, J, "mpmath")
    tm = sp.lambdify(PAR + Z, list(tmap), "mpmath")
    return dict(Z=Z, fn=fn, jn=jn, fm=fm, jm=jm, tm=tm, n=len(Z))


FUN = {k: mk(k) for k in KEYS}
UA = sp.lambdify(PAR, [R.Atil, R.Bh], "mpmath")
UJ = sp.lambdify(PAR, [[sp.diff(R.Atil, R.ah), sp.diff(R.Atil, R.b)], [sp.diff(R.Bh, R.ah), sp.diff(R.Bh, R.b)]], "mpmath")
UAn = sp.lambdify(PAR, [R.Atil, R.Bh], "numpy")
UJn = sp.lambdify(PAR, [[sp.diff(R.Atil, R.ah), sp.diff(R.Atil, R.b)], [sp.diff(R.Bh, R.ah), sp.diff(R.Bh, R.b)]], "numpy")


def u_lead(mu, th, t, root):
    tp, tmm = complex(t ** 3, 1), complex(t ** 3, -1)
    eps = th ** 3 * mu ** 12
    m3 = 1 - eps - mu ** 12
    b0 = -tp / (m3 * complex(t ** 3, D3))
    a0 = (-1j if root == "N1" else 1j) * b0 / np.sqrt(m3)
    return a0, b0


def newton_np(f, j, par, z, it=30, tol=1e-14):
    z = np.array(z, dtype=complex)
    for _ in range(it):
        F = np.array(f(*par, *z), dtype=complex)
        Jm = np.array(j(*par, *z), dtype=complex)
        try:
            dz = LA.solve(Jm, -F)
        except np.linalg.LinAlgError:
            return z, False
        z = z + dz
        if not np.all(np.isfinite(z)):
            return z, False
        if np.max(np.abs(dz)) < tol * max(1.0, np.max(np.abs(z))):
            return z, True
    return z, False


def newton_mp(f, j, par, z, it=40):
    z = mp.matrix([mp.mpc(v) for v in z])
    tol = mp.mpf(10) ** (-(DPS - 8))
    for _ in range(it):
        F = mp.matrix(f(*par, *z))
        Jm = mp.matrix(j(*par, *z))
        try:
            dz = mp.lu_solve(Jm, -F)
        except ZeroDivisionError:
            return z, False
        z = z + dz
        if mp.norm(dz, mp.inf) < tol * max(1, mp.norm(z, mp.inf)):
            return z, True
    return z, False


def u_np(mu, th, t, ab):
    par = [mu, th, t]
    f = lambda a, b_: UAn(*par, a, b_)
    jj = lambda a, b_: UJn(*par, a, b_)
    z = np.array(ab, dtype=complex)
    for _ in range(40):
        F = np.array(f(*z), dtype=complex)
        Jm = np.array(jj(*z), dtype=complex)
        dz = LA.solve(Jm, -F)
        z = z + dz
        if np.max(np.abs(dz)) < 1e-15 * max(1, np.max(np.abs(z))):
            break
    return z


def u_mp(mu, th, t, ab):
    par = [mp.mpf(mu), mp.mpf(th), mp.mpf(t)]
    z = mp.matrix([mp.mpc(ab[0]), mp.mpc(ab[1])])
    tol = mp.mpf(10) ** (-(DPS - 8))
    for _ in range(60):
        F = mp.matrix(UA(*par, z[0], z[1]))
        Jm = mp.matrix(UJ(*par, z[0], z[1]))
        dz = mp.lu_solve(Jm, -F)
        z = z + dz
        if mp.norm(dz, mp.inf) < tol * max(1, mp.norm(z, mp.inf)):
            break
    return z[0], z[1]


def cbrt_all(w):
    w = complex(w)
    r = abs(w) ** (1.0 / 3)
    a = np.angle(w) / 3
    return [r * np.exp(1j * (a + 2 * np.pi * k / 3)) for k in range(3)]


def third_flags(key, pts, b):
    T, s = key
    if T not in ("B", "C"):
        return [False] * len(pts)
    ys = cbrt_all(-b * b)
    y3 = min(ys, key=lambda y: abs(b * b - y * y))
    return [abs(complex(p[1]) - y3) < 1e-6 * max(1.0, abs(y3)) for p in pts]


def limits(key, a, b):
    pts = []
    T, s = key
    b2 = b * b
    if T == "A":
        for X in cbrt_all(b2):
            for C12 in (b, -b):
                for k in range(3):
                    C13 = C12 * np.exp(2j * np.pi * k / 3)
                    for sy in (1, -1):
                        Y = sy * 1j * C13 / b
                        for sc in (1, -1):
                            C23 = sc * 1j * b * Y
                            pts.append([X, Y, C12, C13, C23])
    elif T == "B":
        for Y in cbrt_all(-b2):
            c13s = np.sqrt(b2 * Y * Y / (b2 - Y * Y))
            for C13 in (c13s, -c13s):
                for k in range(3):
                    C12 = C13 * np.exp(2j * np.pi * k / 3)
                    X1 = b2 / (2 * s * C12 * C12)
                    for sc in (1, -1):
                        pts.append([X1, Y, C12, C13, sc * C13])
    elif T == "C":
        for Y in cbrt_all(-b2):
            for sx in (1, -1):
                X = sx * Y / b
                c13s = np.sqrt(b2 * Y * Y / (b2 - Y * Y))
                c12s = np.sqrt(b2 * X * X / (X * X - 1))
                for C13 in (c13s, -c13s):
                    for C12 in (c12s, -c12s):
                        for Cc in cbrt_all(-Y * Y * C13 ** 3 / b2 ** 2):
                            Bt = b2 * b2 * X * X * Y * Y / (Cc * Cc)
                            pts.append([X, Y, C12, C13, Cc, Bt])
    elif T == "X":
        for CC12 in (b, -b):
            for CC13 in (1j * b, -1j * b):
                CC23 = -CC13 ** 3 / b2 ** 2
                for YY in (CC23, -CC23):
                    for k in range(3):
                        XX = YY * np.exp(2j * np.pi * k / 3)
                        pts.append([XX, YY, CC12, CC13, CC23])
    return pts


def raw_rows(u2, u3, x, y, c12, c13, c23, eps, m2, t):
    m3 = 1 - eps - m2
    t3 = t ** 3
    e2, e3 = eps ** 2, eps ** 3
    u2s, u3s, xs, ys = u2 * u2, u3 * u3, x * x, y * y
    G1 = (t3 + 1j) + m2 * (t3 + 1j * D2) * u2 + m3 * (t3 + 1j * D3) * u3
    G1s = abs(t3 + 1j) + abs(m2 * (t3 + 1j * D2) * u2) + abs(m3 * (t3 + 1j * D3) * u3)
    G2 = e3 * u2s * u3s + m2 * u3s + m3 * u2s
    G2s = abs(e3 * u2s * u3s) + abs(m2 * u3s) + abs(m3 * u2s)
    A = u3s - u2s
    t12a = c12 * c12 * (e2 * u2s - 1) * (xs - u2s)
    t12b = u2s * xs
    t13a = c13 * c13 * (e2 * u3s - 1) * (ys - u3s)
    t13b = u3s * ys
    t23a = c23 * c23 * A * (u2s * ys - u3s * xs)
    t23b = u2s * u3s * xs * ys
    g = [u2s * u3s, m2 * xs * x * u3s, m3 * ys * y * u2s]
    P1 = u3s * (e3 * u2s + m2)
    q2 = e2 * u2s * u2s - xs
    q3 = e2 * u3s * u3s - ys
    q23 = u2s * u2s * ys - u3s * u3s * xs
    k = [c12 ** 3 * P1 * q2 * ys, m3 * c13 ** 3 * u2s * xs * q3, e2 * m3 * c23 ** 3 * u2s * q23]
    out = [(G1, G1s), (G2, G2s), (t12a - t12b, abs(t12a) + abs(t12b)), (t13a - t13b, abs(t13a) + abs(t13b)),
           (t23a - t23b, abs(t23a) + abs(t23b)), (sum(g), sum(abs(v) for v in g)), (sum(k), sum(abs(v) for v in k))]
    return out


def kills(u2, u3, x, y, c12, c13, c23, eps, m2, t=None):
    m3 = 1 - eps - m2
    e2 = eps * eps
    z0, z1, z2, z3, z4, z5 = u2, u3, x, y, c12, c13
    z0s, z1s, z2s, z3s = z0 * z0, z1 * z1, z2 * z2, z3 * z3
    z4c, z5c = z4 ** 3, z5 ** 3
    Pi = z0s * z1s * z2s * z3s
    a = 1 - e2 * eps * z2s * z2
    C3 = c23 ** 3
    q23 = z0s * z0s * z3s - z1s * z1s * z2s
    L0n = -(eps * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)) - m3 * C3 * z0s * q23
    M5n = (a * (m2 * z4c * z0s * z1s * z3s * (z0s - z2s) + eps * z4c * z1s * z3s * z0s * (e2 * z0s * z0s - z2s)
                + m3 * z5c * z0s * z1s * z2s * (z1s - z3s))
           + m3 * C3 * z0s * (z0s * z3s * (z0s - z2s) - z1s * z2s * (z1s - z3s) - e2 * eps * z2s * z2 * q23)
           - (eps * (z4c * z1s * z0s * (e2 * z0s - 1) + m2 * z4c * z1s * z2s * z2 * (e2 * z0s - 1)
                     + m3 * z5c * z2s * z2 * z0s * (e2 * z1s - 1))) * z2s * z3s)
    M5d = Pi * a
    num = 1 + e2 * (m2 * z0s * z2 + m3 * z1s * z3)
    L0d = Pi
    M5 = M5n / M5d
    L0 = L0n / L0d
    nL = num * mp.conj(L0)
    t3re = abs(mp.im(nL)) / max(abs(num * L0), mp.mpf(10) ** -300)
    t2 = abs(mp.im(M5)) / max(abs(M5), mp.mpf(10) ** -300)
    S = -mp.re(M5 * nL) / max(abs(M5 * num * L0), mp.mpf(10) ** -300)
    t3ab = 1 - abs(num) / (9 * e2 * abs(L0)) if L0 != 0 else mp.mpf(-1)
    mg = dict(T3re=float(t3re), T2=float(t2), S=float(S), T3ab=float(t3ab))
    if t is not None:
        kap = 1 + (t + 1 / t) ** 3
        big, small = abs(num), e2 * kap * abs(L0)
        mg["Kgt"] = float(1 - small / big) if big > 0 else -1.0
        mg["Klt"] = float(1 - big / small) if small > 0 else -1.0
    best = max(mg, key=lambda k: mg[k])
    return mg, best


def run_line(th, t, mus, out):
    mus = sorted(mus)
    for root in ("N1", "N2"):
        a0, b0 = u_lead(0.0, th, t, root)
        tp, tmm = complex(t ** 3, 1), complex(t ** 3, -1)
        b0 = -tp / complex(t ** 3, D3)
        a0 = (-1j if root == "N1" else 1j) * b0
        pts = {k: [np.array(p, dtype=complex) for p in limits(k, a0, b0)] for k in KEYS}
        flags = {k: third_flags(k, pts[k], b0) for k in KEYS}
        nthird = {"%s%+d" % k: int(sum(flags[k])) for k in KEYS}
        if t < T3CUT:
            for k in KEYS:
                keep = [i for i in range(len(pts[k])) if not flags[k][i]]
                pts[k] = [pts[k][i] for i in keep]
                flags[k] = [False] * len(keep)
        for k in KEYS:
            F = FUN[k]
            for p in pts[k]:
                r = np.max(np.abs(np.array(F["fn"](0.0, th, t, a0, b0, *p), dtype=complex)))
                if r > 1e-9 * max(1.0, float(np.max(np.abs(p))) ** 6):
                    print("LIMIT FAIL", k, r, flush=True)
        ab = np.array([a0, b0])
        mu_prev = 0.0
        for mug in mus:
            t0 = time.time()
            okc = True
            s_list = list(np.linspace(mu_prev, mug, NSUB + 1)[1:])
            cur_mu = mu_prev
            while s_list:
                mt = s_list[0]
                abn = u_np(mt, th, t, ab)
                newp = {}
                good = True
                for k in KEYS:
                    F = FUN[k]
                    lst = []
                    for p in pts[k]:
                        z, ok = newton_np(F["fn"], F["jn"], [mt, th, t, abn[0], abn[1]], p)
                        if not ok or np.max(np.abs(z - p)) > 0.2 * max(1.0, np.max(np.abs(p))):
                            good = False
                            break
                        lst.append(z)
                    if not good:
                        break
                    newp[k] = lst
                if good:
                    pts, ab, cur_mu = newp, abn, mt
                    s_list.pop(0)
                else:
                    mid = 0.5 * (cur_mu + mt)
                    if mt - cur_mu < 1e-6:
                        okc = False
                        break
                    s_list.insert(0, mid)
            if not okc:
                out.write(json.dumps(dict(th=th, t=t, mu=mug, root=root, fail="continuation", at=cur_mu)) + "\n")
                out.flush()
                print("FAIL continuation", th, t, mug, root, cur_mu, flush=True)
                break
            mu_prev = mug
            am, bm = u_mp(mug, th, t, ab)
            mum, thm, tm_ = mp.mpf(mug), mp.mpf(th), mp.mpf(t)
            eps = thm ** 3 * mum ** 12
            m2 = mum ** 12
            tilde = []
            rec = dict(lab=LAB, th=th, t=t, mu=mug, root=root, eps=float(eps), m2=float(m2), types={}, nthird=nthird)
            maxres = 0.0
            for k in KEYS:
                F = FUN[k]
                worst = []
                worst3 = []
                dfree = []
                dfree3 = []
                svmin = 1e9
                svmin3 = 1e9
                nfail = 0
                for ip, p in enumerate(pts[k]):
                    is3 = flags[k][ip]
                    z, ok = newton_mp(F["fm"], F["jm"], [mum, thm, tm_, am, bm], p)
                    if not ok:
                        nfail += 1
                    Jm = np.array([[complex(v) for v in row] for row in F["jn"](mug, th, t, complex(am), complex(bm),
                                                                                 *[complex(v) for v in z])], dtype=complex)
                    Jm = Jm / np.maximum(np.max(np.abs(Jm), axis=1, keepdims=True), 1e-300)
                    Jm = Jm / np.maximum(np.max(np.abs(Jm), axis=0, keepdims=True), 1e-300)
                    sv = float(np.linalg.svd(Jm, compute_uv=False)[-1])
                    if is3:
                        svmin3 = min(svmin3, sv)
                    else:
                        svmin = min(svmin, sv)
                    tl = F["tm"](mum, thm, tm_, am, bm, *z)
                    u2, u3 = mum ** 6 * am, bm
                    xt, yt, c12, c13, c23 = tl
                    rr = raw_rows(u2, u3, xt, yt, c12, c13, c23, eps, m2, tm_)
                    res = max(float(abs(v) / s) if s != 0 else 0.0 for v, s in rr)
                    maxres = max(maxres, res)
                    mg, best = kills(u2, u3, xt, yt, c12, c13, c23, eps, m2, tm_)
                    mgd = {kk: vv for kk, vv in mg.items() if kk not in ("Kgt", "Klt")}
                    bestd = max(mgd, key=lambda kk: mgd[kk])
                    if is3:
                        dfree3.append(mgd[bestd])
                    else:
                        dfree.append(mgd[bestd])
                    (worst3 if is3 else worst).append((mg[best], best, [round(float(abs(v)), 4) for v in z],
                                                       {kk: round(vv, 4) for kk, vv in mg.items()}))
                    tilde.append([complex(v) for v in (xt, yt, c12, c13, c23)])
                worst.sort(key=lambda w: w[0])
                worst3.sort(key=lambda w: w[0])
                rec["types"]["%s%+d" % k] = dict(n=len(worst), nfail=nfail, svmin=svmin, kmin=worst[0][0], kwhich=worst[0][1],
                                                 kworst=worst[:3], dfreemin=min(dfree) if dfree else None)
                if worst3:
                    rec["types"]["%s%+d/3" % k] = dict(n=len(worst3), svmin=svmin3, kmin=worst3[0][0], kwhich=worst3[0][1],
                                                       kworst=worst3[:3], dfreemin=min(dfree3) if dfree3 else None)
            Tl = np.array(tilde)
            mind = 1e99
            for i in range(len(Tl) - 1):
                d = np.max(np.abs(Tl[i + 1:] - Tl[i]) / np.maximum(1e-300, np.maximum(np.abs(Tl[i + 1:]), np.abs(Tl[i]))), axis=1)
                mind = min(mind, float(np.min(d)))
            rec["npts"] = len(Tl)
            rec["mindist"] = mind
            rec["maxres"] = maxres
            rec["secs"] = time.time() - t0
            out.write(json.dumps(rec) + "\n")
            out.flush()
            ks = {k: (round(v["kmin"], 3), v["kwhich"], None if v["dfreemin"] is None else round(v["dfreemin"], 3),
                      round(v["svmin"], 4)) for k, v in rec["types"].items()}
            print("th %.3g t %.3g mu %.3g %s n %d mind %.2e res %.1e | %s (%.1fs)" % (th, t, mug, root, len(Tl), mind, maxres, ks,
                                                                                    rec["secs"]), flush=True)


def main():
    outp = sys.argv[1]
    ths = [float(v) for v in sys.argv[2].split(",")]
    ts = [float(v) for v in sys.argv[3].split(",")]
    mus = [float(v) for v in sys.argv[4].split(",")]
    with open(outp, "a") as out:
        for th in ths:
            for t in ts:
                run_line(th, t, mus, out)
    print("DONE", flush=True)


if __name__ == "__main__":
    main()
