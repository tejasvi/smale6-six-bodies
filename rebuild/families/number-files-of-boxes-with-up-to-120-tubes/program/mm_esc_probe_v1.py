"""the equations for solutions with large coordinates, and Newton steps for them"""
import sys, json, math, cmath
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA
import same_digits as SD

def zz_of(t):
    T = t ** 3
    return (T - 1j) / (T + 1j)

def uroot(eps, m2, t, sign, U2g=None):
    m3 = 1 - eps - m2
    zz = zz_of(t)
    if U2g is None:
        q = math.sqrt(m3 / m2)
        U2g = -1 / (zz * (m2 + sign * 1j * m3 * q))
    U2 = complex(U2g)
    e3 = eps ** 3
    for _ in range(80):
        U3 = -(1 / zz + m2 * U2) / m3
        dU3 = -m2 / m3
        B = e3 * U2 * U2 * U3 * U3 + m2 * U3 * U3 + m3 * U2 * U2
        dB = e3 * (2 * U2 * U3 * U3 + U2 * U2 * 2 * U3 * dU3) + m2 * 2 * U3 * dU3 + m3 * 2 * U2
        d = -B / dB
        U2 += d
        if abs(d) < 1e-16 * max(1, abs(U2)):
            break
    U3 = -(1 / zz + m2 * U2) / m3
    return U2, U3, zz

def m2_of(eps, lam):
    return (1 - eps - lam * eps ** 3) / 2

def escN(eps, lam, t, sign):
    m2 = m2_of(eps, lam); m3 = 1 - eps - m2
    U2, U3, zz = uroot(eps, m2, t, sign)
    e3 = eps ** 3
    U2s = U2 * U2
    U3s = -(m3 * U2s) / (m2 + e3 * U2s)
    c = (1 + e3 * U3s / m3) ** (1.0 / 3.0)
    return (U3s / m3) * (m2 + e3 * U2s) / (c * c + c + 1) - lam + U2s

def solve_curve(eps, sign, t0, lam0):
    x = np.array([t0, lam0], dtype=float)
    for it in range(80):
        f = escN(eps, x[1], x[0], sign)
        F = np.array([f.real, f.imag])
        J = np.zeros((2, 2))
        for j in range(2):
            d = 1e-7 * max(1.0, SD.length(x[j]))
            xp = x.copy(); xp[j] += d; xm = x.copy(); xm[j] -= d
            fp = escN(eps, xp[1], xp[0], sign); fm = escN(eps, xm[1], xm[0], sign)
            J[:, j] = [(fp.real - fm.real) / (2 * d), (fp.imag - fm.imag) / (2 * d)]
        dx = LA.solve(J, -F)
        x = x + dx
        if np.max(np.abs(dx)) < 1e-14:
            break
    return x, abs(escN(eps, x[1], x[0], sign)), J

def rows_X(z, eps, m2, zz):
    U2, U3, X, Y, C12, C13, C23 = z
    m3 = 1 - eps - m2
    e2 = eps * eps; e3 = e2 * eps; e4 = e2 * e2; e6 = e3 * e3
    U2s, U3s = U2 * U2, U3 * U3
    A = 1 + zz * (m2 * U2 + m3 * U3)
    B = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    E1 = C12 ** 2 * (e2 * U2s - 1) * (X * X - e4 * U2s) - U2s * X * X
    E2 = C13 ** 2 * (e2 * U3s - 1) * (Y * Y - e4 * U3s) - U3s * Y * Y
    E3 = C23 ** 2 * (U3s - U2s) * (U2s * Y * Y - U3s * X * X) - U2s * U3s * X * X * Y * Y
    E4 = e6 * U2s * U3s + m2 * U3s * X ** 3 + m3 * U2s * Y ** 3
    E5 = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s - X * X) * C12 ** 3 * Y * Y
          + m3 * U2s * C13 ** 3 * X * X * (e6 * U3s * U3s - Y * Y) + m3 * U2s * C23 ** 3 * (U2s * U2s * Y * Y - U3s * U3s * X * X))
    return [A, B, E1, E2, E3, E4, E5]

def rows_M(z, eps, m2, zz, kap=None):
    m3 = 1 - eps - m2
    h = m3 - m2
    e2 = eps * eps; e3 = e2 * eps; e4 = e2 * e2; e6 = e3 * e3
    H = h + e3
    if kap is None:
        kap = e3 / H
    U2, U3, Xh, dh, C12, C13, Ch = z
    U2s, U3s = U2 * U2, U3 * U3
    Yh = Xh + e3 * dh
    Xs, Ys = Xh * Xh, Yh * Yh
    A = 1 + zz * (m2 * U2 + m3 * U3)
    B = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    M1 = C12 * C12 * (e2 * U2s - 1) * (Xs - e4 * U2s * H * H) - U2s * Xs
    M2 = C13 * C13 * (e2 * U3s - 1) * (Ys - e4 * U3s * H * H) - U3s * Ys
    M3 = Ch * Ch * (U3s - U2s) * (U2s * Ys - U3s * Xs) - U2s * U3s * Xs * Ys
    M4 = m3 * U2s * (3 * Xs * dh + 3 * e3 * Xh * dh * dh + e6 * dh ** 3) - U2s * U3s * Xs * Xh + e3 * U2s * U3s * H ** 3
    P = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * H * H - Xs) * C12 ** 3 * Ys
         + m3 * U2s * C13 ** 3 * Xs * (e6 * U3s * U3s * H * H - Ys))
    M5 = m2 * P + m3 * U2s * Ch ** 3 * (-(Xs * (U2s - U3s) * U2s * ((1 - kap) + kap * U3s)) + kap * m2 * U2s * U2s * dh * (2 * Xh + e3 * dh))
    return [A, B, M1, M2, M3, M4, M5]

def jac(f, z, args):
    F0 = np.array(f(z, *args), dtype=complex)
    n = len(z)
    J = np.zeros((len(F0), n), dtype=complex)
    for j in range(n):
        d = 1e-7 * max(1.0, SD.length(z[j]))
        zp = z.copy(); zp[j] += d
        zm = z.copy(); zm[j] -= d
        J[:, j] = (np.array(f(zp, *args), dtype=complex) - np.array(f(zm, *args), dtype=complex)) / (2 * d)
    return F0, J

def newton(f, z, args, it=60, tol=1e-14):
    z = np.array(z, dtype=complex)
    for k in range(it):
        F0, J = jac(f, z, args)
        try:
            dz = LA.solve(J, -F0)
        except np.linalg.LinAlgError:
            return None, None
        z = z + dz
        if not np.all(np.isfinite(z)):
            return None, None
        if np.max(np.abs(dz)) < tol * max(1.0, np.max(np.abs(z))):
            F0, J = jac(f, z, args)
            return z, float(np.linalg.cond(J))
    return None, None

def seed_M(eps, m2, t, sign, s1, s2, s3):
    m3 = 1 - eps - m2
    h = m3 - m2
    e2 = eps * eps; e3 = e2 * eps
    H = h + e3
    kap = e3 / H
    U2, U3, zz = uroot(eps, m2, t, sign)
    U2s, U3s = U2 * U2, U3 * U3
    C12 = s1 * cmath.sqrt(U2s / (e2 * U2s - 1))
    C13 = s2 * cmath.sqrt(U3s / (e2 * U3s - 1))
    r = (1 + e3 * U3s / m3) ** (1.0 / 3.0)
    d = (r - 1) / e3
    c = s3 * cmath.sqrt(U2s * U3s * r * r / ((U3s - U2s) * (U2s * r * r - U3s)))
    Qp = U3s * (e3 * U2s + m2) * C12 ** 3 + m3 * U2s * C13 ** 3
    Gp = -(U2s - U3s) * U2s * ((1 - kap) + kap * U3s) + kap * m2 * U2s * U2s * d * (2 + e3 * d)
    Xh = m2 * r * r * Qp / (m3 * U2s * c ** 3 * Gp)
    return np.array([U2, U3, Xh, d * Xh, C12, C13, c * Xh], dtype=complex), zz

def solve_classes_M(eps, lam, t, sign):
    m2 = m2_of(eps, lam)
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            z0, zz = seed_M(eps, m2, t, sign, s1, s2, 1)
            z, cond = newton(rows_M, z0, (eps, m2, zz))
            if z is None:
                out.append(dict(s=[s1, s2], ok=False))
                continue
            res = float(np.max(np.abs(rows_M(z, eps, m2, zz))))
            out.append(dict(s=[s1, s2], ok=True, cond=cond, res=res, absz=[float(abs(v)) for v in z],
                            seedrel=float(abs(z0[2] / z[2] - 1)), Xh=[z[2].real, z[2].imag]))
    return out

def selfcheck():
    rng = np.random.default_rng(7)
    worst = 0.0
    for trial in range(5):
        eps = 0.05 + 0.1 * rng.random(); m2 = 0.3 + 0.1 * rng.random(); t = 0.3 + 0.6 * rng.random()
        zz = zz_of(t)
        z = rng.normal(size=7) + 1j * rng.normal(size=7)
        m3 = 1 - eps - m2; h = m3 - m2; e3 = eps ** 3; H = h + e3
        U2, U3, Xh, dh, C12, C13, Ch = z
        zX = np.array([U2, U3, Xh / H, (Xh + e3 * dh) / H, C12, C13, Ch / H])
        RX = rows_X(zX, eps, m2, zz); RM = rows_M(z, eps, m2, zz)
        B = RX[1]
        chk = [RM[2] - H ** 2 * RX[2], RM[3] - H ** 2 * RX[3], RM[4] - H ** 4 * RX[4],
               e3 * RM[5] - (H ** 3 * RX[5] - Xh ** 3 * B),
               H * RM[6] - (m2 * H ** 5 * RX[6] - m3 * U2 ** 2 * Ch ** 3 * Xh ** 2 * (U2 ** 2 - U3 ** 2) * B)]
        scale = [abs(RM[2]) + 1, abs(RM[3]) + 1, abs(RM[4]) + 1, abs(e3 * RM[5]) + 1, abs(H * RM[6]) + 1]
        worst = max(worst, max(abs(a) / s for a, s in zip(chk, scale)))
    return worst

def main():
    outf = sys.argv[1]
    R = {}
    w = selfcheck()
    print("SELFCHECK chart M identities worst rel %.2e" % w, flush=True)
    R["selfcheck"] = w
    t0 = (math.sqrt(2) - 1) ** (1.0 / 3.0)
    t1 = (math.sqrt(2) + 1) ** (1.0 / 3.0)
    A = []
    for sign, tg, lg, lab in ((-1, t0, 4.0 / 3, "N2 T~.414 h>0"), (1, t0, -4.0 / 3, "N1 T~.414 h<0"),
                              (1, t1, 4.0 / 3, "N1 T~2.414 h>0"), (-1, t1, -4.0 / 3, "N2 T~2.414 h<0")):
        for eps in (0.1, 0.07, 0.05, 0.03, 0.02, 0.01, 0.003, 0.001, 1e-4):
            x, r, J = solve_curve(eps, sign, tg, lg)
            ent = dict(lab=lab, sign=sign, eps=eps, tau=eps ** (1 / 3.0), t=float(x[0]), T=float(x[0] ** 3), lam=float(x[1]),
                       h=float(x[1] * eps ** 3), res=float(r), detJ=float(np.linalg.det(J)))
            A.append(ent)
            print("A %s eps %.0e tau %.4f: t %.9f T %.9f lam %.9f h %.3e res %.1e detJ %.3e" % (
                lab, eps, ent["tau"], ent["t"], ent["T"], ent["lam"], ent["h"], r, ent["detJ"]), flush=True)
            tg, lg = x[0], x[1]
    R["A"] = A
    B = []
    for eps in (0.05, 0.02, 0.01):
        x, r, J = solve_curve(eps, -1, t0, 4.0 / 3)
        ts, ls = float(x[0]), float(x[1])
        for dl in (1.0, 0.3, 0.1, 0.03, 0.01, 0.003, 0.001):
            for side in (1, -1):
                lam = ls + side * dl
                cl = solve_classes_M(eps, lam, ts, -1)
                okc = [c for c in cl if c["ok"]]
                mx = max([c["absz"][2] for c in okc], default=float("nan"))
                cmax = max([c["cond"] for c in okc], default=float("nan"))
                en = abs(escN(eps, lam, ts, -1))
                B.append(dict(eps=eps, t=ts, lam=lam, dl=side * dl, nok=len(okc), maxXh=mx, maxcond=cmax, escN=en, classes=cl))
                print("B eps %.0e t* %.6f lam* %.6f dlam %+.0e: ok %d/4 max|Xh| %.3e |escN| %.3e |Xh|*|escN| %.3e cond %.2e" % (
                    eps, ts, ls, side * dl, len(okc), mx, en, mx * en, cmax), flush=True)
    R["B"] = B
    C = []
    for eps in (0.05, 0.02):
        for sign in (1, -1):
            for T in (0.05, 0.1, 0.2, 0.3, 0.35, 0.4, 0.414, 0.43, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0):
                t = T ** (1.0 / 3.0)
                for lam in (0.0, 0.25, 0.5, 1.0, 1.3333, 2.0, 4.0, 8.0, 32.0, 128.0):
                    cl = solve_classes_M(eps, lam, t, sign)
                    okc = [c for c in cl if c["ok"]]
                    mx = max([max(c["absz"][2:]) for c in okc], default=float("nan"))
                    cmax = max([c["cond"] for c in okc], default=float("nan"))
                    C.append(dict(eps=eps, sign=sign, T=T, lam=lam, nok=len(okc), maxz=mx, maxcond=cmax,
                                  escN=abs(escN(eps, lam, t, sign)), classes=cl))
                print("C eps %.2f sign %+d T %.3f: %s" % (eps, sign, T, " ".join(
                    "%g:%d/%.1e/%.0e" % (c["lam"], c["nok"], c["maxz"], c["maxcond"]) for c in C if c["eps"] == eps and c["sign"] == sign and c["T"] == T)),
                    flush=True)
    R["C"] = C
    json.dump(R, open(outf, "w"))
    print("DONE", flush=True)

if __name__ == "__main__":
    main()
