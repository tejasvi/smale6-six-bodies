import os
import sys
import math
import cmath
sys.dont_write_bytecode = True
MMK1 = None
for _p in (__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../nearw'),):
    if os.path.isdir(_p):
        MMK1 = _p
        break
sys.path.insert(0, os.path.join(MMK1, "dsl"))
sys.path.insert(0, MMK1)
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
LAB = os.environ.get("LAB", "MM")
L2, L3 = {"MM": (-1, -1), "PM": (1, -1), "MP": (-1, 1)}[LAB]
def pickZ(Tp, Tm):
    return (Tp if L2 == 1 else Tm), (Tp if L3 == 1 else Tm)
def rows_W_lab(z, eps, m2, m3, Tp, Tm):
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
def rows_X_lab(w, eps, m2, m3, Tp, Tm):
    Z2, Z3 = pickZ(Tp, Tm)
    e = eps; e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    u2, u3, x, y, c12, c13, C23 = w
    u2s, u3s = u2 * u2, u3 * u3
    xs, ys = x * x, y * y
    G1 = Tp + m2 * Z2 * u2 + m3 * Z3 * u3
    G2 = e3 * u2s * u3s + m2 * u3s + m3 * u2s
    r12 = c12 * c12 * (e2 * u2s - 1) * (xs - e4 * u2s) - u2s * xs
    r13 = c13 * c13 * (e2 * u3s - 1) * (ys - e4 * u3s) - u3s * ys
    r23 = C23 * C23 * (u3s - u2s) * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
    G = e6 * u2s * u3s + m2 * u3s * xs * x + m3 * u2s * ys * y
    Kr = (u3s * (e3 * u2s + m2) * (e6 * u2s * u2s - xs) * c12 ** 3 * ys + m3 * u2s * c13 ** 3 * xs * (e6 * u3s * u3s - ys)
          + m3 * u2s * C23 ** 3 * (u2s * u2s * ys - u3s * u3s * xs))
    return [G1, G2, r12, r13, r23, G, Kr]
def num_ref_W_lab(z, pv):
    import mm_kprog_v2 as KP
    import mm_mtrees_v1 as MTR
    tau, eps, m2, m3, H, F, omkF, kF, t = KP.base_exprs("N", pv[0], pv[1], pv[2], 0.5)
    U2, U3, xi, de, C12, C13, ga = list(z)
    e3 = eps ** 3
    rho = 1 + e3 * de
    zX = [U2, U3, 1 / xi, rho / xi, C12, C13, ga / xi]
    RX = rows_X_lab(zX, eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)
    w4d = rows_W_lab(list(z), eps, m2, m3, t ** 3 + 1j, t ** 3 - 1j)[5]
    idw4 = abs(e3 * w4d - (xi ** 3 * RX[5] - RX[1])) / (1 + abs(xi ** 3 * RX[5]) + abs(RX[1]))
    assert idw4 < 1e-12, ("w4 identity", idw4)
    R = [RX[0], RX[1], xi ** 2 * RX[2], xi ** 2 * RX[3], xi ** 4 * RX[4], w4d, xi ** 5 * RX[6]]
    KX = MTR.kills_X(zX, eps, m2, m3)
    KW = KP.kills_W(list(z), eps, m2, m3)
    return R, [xi ** 3 * KX["M5n"], xi ** 3 * KX["M5d"], KW[2], xi ** 4 * KX["L0n"], xi ** 4 * KX["L0d"], KW[5], KW[6], KW[7]]
def uroot_lab(eps, m2, t, sign, U2g=None):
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
    m3 = 1 - eps - m2
    e2 = eps * eps; e3 = e2 * eps
    U2, U3 = uroot_lab(eps, m2, t, sign)
    U2s, U3s = U2 * U2, U3 * U3
    C12 = s1 * cmath.sqrt(U2s / (e2 * U2s - 1))
    C13 = s2 * cmath.sqrt(U3s / (e2 * U3s - 1))
    r = (1 + e3 * U3s / m3) ** (1.0 / 3.0)
    de = (r - 1) / e3
    g = s3 * cmath.sqrt(U2s * U3s * r * r / ((U3s - U2s) * (U2s * r * r - U3s)))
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
            dz = np.linalg.solve(Jm, -F0)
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
