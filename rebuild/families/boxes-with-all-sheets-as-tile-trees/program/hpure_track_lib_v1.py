import math
import numpy as np
def f7_val_jac(x2, x3, z):
    W2, W3, v02, v12, v03, v13, v23 = z
    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    d0 = 0.5 * (A - 1j * B)
    d1 = 0.5 * (A + 1j * B)
    d10 = 1j * B
    a = v02 ** 3
    b = v12 ** 3
    c = v03 ** 3
    d = v13 ** 3
    e = v23 ** 3
    N = d1 * a - d0 * b
    f = np.array([v02 ** 2 * (1j - x2) * (1j - W2) + 4.0, v12 ** 2 * (-1j - x2) * (-1j - W2) + 4.0, v03 ** 2 * (1j - x3) * (1j - W3) + 4.0, v13 ** 2 * (-1j - x3) * (-1j - W3) + 4.0, v23 ** 2 * (x2 - x3) * (W2 - W3) + 4.0, d1 * (a - c) - d0 * (b - d), d10 * (a * d - e) - N * (a + d - e - 1.0)], dtype=np.complex128)
    J = np.zeros((7, 7), dtype=np.complex128)
    J[0, 0] = -v02 ** 2 * (1j - x2)
    J[0, 2] = 2 * v02 * (1j - x2) * (1j - W2)
    J[1, 0] = -v12 ** 2 * (-1j - x2)
    J[1, 3] = 2 * v12 * (-1j - x2) * (-1j - W2)
    J[2, 1] = -v03 ** 2 * (1j - x3)
    J[2, 4] = 2 * v03 * (1j - x3) * (1j - W3)
    J[3, 1] = -v13 ** 2 * (-1j - x3)
    J[3, 5] = 2 * v13 * (-1j - x3) * (-1j - W3)
    J[4, 0] = v23 ** 2 * (x2 - x3)
    J[4, 1] = -v23 ** 2 * (x2 - x3)
    J[4, 6] = 2 * v23 * (x2 - x3) * (W2 - W3)
    dd0_W2 = 0.5 * (1.0 - 1j * x3)
    dd0_W3 = 0.5 * (-1.0 + 1j * x2)
    dd1_W2 = 0.5 * (1.0 + 1j * x3)
    dd1_W3 = 0.5 * (-1.0 - 1j * x2)
    dd10_W2 = 1j * x3
    dd10_W3 = -1j * x2
    J[5, 0] = dd1_W2 * (a - c) - dd0_W2 * (b - d)
    J[5, 1] = dd1_W3 * (a - c) - dd0_W3 * (b - d)
    J[5, 2] = d1 * 3 * v02 ** 2
    J[5, 3] = -d0 * 3 * v12 ** 2
    J[5, 4] = -d1 * 3 * v03 ** 2
    J[5, 5] = d0 * 3 * v13 ** 2
    S = a + d - e - 1.0
    dN_W2 = dd1_W2 * a - dd0_W2 * b
    dN_W3 = dd1_W3 * a - dd0_W3 * b
    J[6, 0] = dd10_W2 * (a * d - e) - dN_W2 * S
    J[6, 1] = dd10_W3 * (a * d - e) - dN_W3 * S
    J[6, 2] = d10 * 3 * v02 ** 2 * d - d1 * 3 * v02 ** 2 * S - N * 3 * v02 ** 2
    J[6, 3] = d0 * 3 * v12 ** 2 * S
    J[6, 5] = d10 * a * 3 * v13 ** 2 - N * 3 * v13 ** 2
    J[6, 6] = (-d10 + N) * 3 * v23 ** 2
    return (f, J)
def newton(x2, x3, z, iters=12):
    z = z.copy()
    for _ in range(iters):
        f, J = f7_val_jac(x2, x3, z)
        nf = np.max(np.abs(f))
        if nf < 1e-13:
            return (z, nf)
        try:
            dz = np.linalg.solve(J, f)
        except np.linalg.LinAlgError:
            return (z, 1000000000.0)
        z -= dz
        if np.max(np.abs(dz)) < 1e-14:
            break
    f, _ = f7_val_jac(x2, x3, z)
    return (z, float(np.max(np.abs(f))))
def sigma_vec(z):
    return np.array([z[0].conjugate(), z[1].conjugate(), z[3].conjugate(), z[2].conjugate(), z[5].conjugate(), z[4].conjugate(), z[6].conjugate()], dtype=np.complex128)
def track_detour(x2a, x3a, roots, x2b, x3b, steps=200, e2=0.23, e3=0.17):
    out = roots.copy()
    ok = np.ones(len(roots), dtype=bool)
    for k in range(1, steps + 1):
        t = k / steps
        x2 = x2a + t * (x2b - x2a) + 1j * e2 * math.sin(math.pi * t)
        x3 = x3a + t * (x3b - x3a) + 1j * e3 * math.sin(math.pi * t)
        for i in range(len(out)):
            if not ok[i]:
                continue
            z, nf = newton(x2, x3, out[i], iters=12)
            if nf < 1e-08:
                out[i] = z
            else:
                t0 = (k - 1) / steps
                zcur = out[i].copy()
                good = True
                for m in range(1, 33):
                    tm = t0 + m / 32 * (t - t0)
                    zcur, nf2 = newton(x2a + tm * (x2b - x2a) + 1j * e2 * math.sin(math.pi * tm), x3a + tm * (x3b - x3a) + 1j * e3 * math.sin(math.pi * tm), zcur, iters=12)
                    if nf2 > 1e-07:
                        good = False
                        break
                if good:
                    out[i] = zcur
                else:
                    ok[i] = False
    return (out, ok)
def complete_368(x2m, x3m, Rctr):
    extra = list(Rctr) + [sigma_vec(z) for z in Rctr]
    for s02 in (1, -1):
        for s12 in (1, -1):
            for s03 in (1, -1):
                for s13 in (1, -1):
                    for s23 in (1, -1):
                        v02 = s02 * np.sqrt(-4.0 / (1j - x2m) ** 2)
                        v12 = s12 * np.sqrt(-4.0 / (-1j - x2m) ** 2)
                        v03 = s03 * np.sqrt(-4.0 / (1j - x3m) ** 2)
                        v13 = s13 * np.sqrt(-4.0 / (-1j - x3m) ** 2)
                        v23 = s23 * (2j / abs(x2m - x3m))
                        extra.append(np.array([x2m, x3m, v02, v12, v03, v13, v23], dtype=np.complex128))
    R_list = []
    for z in extra:
        zr, nf = newton(x2m, x3m, z, iters=8)
        if nf < 1e-09 and all((np.max(np.abs(zr - q)) > 1e-06 for q in R_list)):
            R_list.append(zr)
    return np.array(R_list, dtype=np.complex128)
