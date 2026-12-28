import os, sys, json, hashlib
import numpy as np
S80 = 1 << 80
class J:
    __slots__ = ("e",)
    def __init__(self, e):
        self.e = e
    @staticmethod
    def c(o):
        if isinstance(o, J):
            return o
        if isinstance(o, complex):
            assert o.real == int(o.real) and o.imag == int(o.imag)
            return J({"cst": [int(o.real) * S80, int(o.imag) * S80]})
        assert isinstance(o, int)
        return J({"cst": [o * S80, 0]})
    def __add__(self, o): return J({"add": [self.e, J.c(o).e]})
    def __radd__(self, o): return J({"add": [J.c(o).e, self.e]})
    def __sub__(self, o): return J({"sub": [self.e, J.c(o).e]})
    def __rsub__(self, o): return J({"sub": [J.c(o).e, self.e]})
    def __mul__(self, o): return J({"mul": [self.e, J.c(o).e]})
    def __rmul__(self, o): return J({"mul": [J.c(o).e, self.e]})
    def __neg__(self): return J({"neg": [self.e]})
def half():
    return J({"cst": [S80 >> 1, 0]})
def conj(a):
    if isinstance(a, J):
        return J({"conj": [a.e]})
    return np.conj(a)
def ev(e, env, atoms):
    k = next(iter(e))
    a = e[k]
    if k == "cst":
        return complex(a[0], a[1]) / S80
    if k == "var":
        return env[a]
    if k == "atom":
        return atoms[a]
    if k == "neg":
        return -ev(a[0], env, atoms)
    if k == "conj":
        return ev(a[0], env, atoms).conjugate()
    x, y = ev(a[0], env, atoms), ev(a[1], env, atoms)
    return x + y if k == "add" else (x - y if k == "sub" else x * y)
def pw(x, k):
    r = x
    for _ in range(k - 1):
        r = r * x
    return r
def base(kind, P, A, num):
    if kind in ("MII", "Mb", "U_lam"):
        tau, lam, t = P
        eps = A("tEps")
        m2 = A("tM2L")
        m3 = A("tM3L")
        H = pw(eps, 3) * (1 + lam)
        F = 1 + lam
        omkF = lam
        kF = 1
    elif kind == "MI":
        tau, m2, t = P
        eps = A("tEps")
        m3 = A("tM3")
        H = m3 - m2 + pw(eps, 3)
        F = H
        omkF = m3 - m2
        kF = pw(eps, 3)
    elif kind in ("MC", "U_C"):
        mu, s, t = P
        eps = A("tEpsC")
        m2 = A("tM2C")
        m3 = A("tM3C")
        mu9 = pw(mu, 9)
        H = pw(s, 9) * (1 + mu9)
        F = 1 + mu9
        omkF = 1
        kF = mu9
    else:
        raise ValueError(kind)
    Tp, Tm = A("tTp"), A("tTm")
    return eps, m2, m3, H, F, omkF, kF, Tp, Tm
def rows_M(z, eps, m2, m3, H, F, omkF, kF, Tp, Tm):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, Xh, dh, C12, C13, Ch = z
    U2s, U3s = U2 * U2, U3 * U3
    Yh = Xh + e3 * dh
    Xs, Ys = Xh * Xh, Yh * Yh
    G1 = Tp + m2 * Tm * U2 + m3 * Tm * U3
    G2 = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    M1 = C12 * C12 * (e2 * U2s - 1) * (Xs - e4 * U2s * H * H) - U2s * Xs
    M2 = C13 * C13 * (e2 * U3s - 1) * (Ys - e4 * U3s * H * H) - U3s * Ys
    M3 = Ch * Ch * (U3s - U2s) * (U2s * Ys - U3s * Xs) - U2s * U3s * Xs * Ys
    M4 = m3 * U2s * (3 * Xs * dh + 3 * e3 * Xh * dh * dh + e6 * dh * dh * dh) - U2s * U3s * Xs * Xh + e3 * U2s * U3s * H * H * H
    P = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * H * H - Xs) * C12 * C12 * C12 * Ys
         + m3 * U2s * C13 * C13 * C13 * Xs * (e6 * U3s * U3s * H * H - Ys))
    M5p = m2 * F * P + m3 * U2s * Ch * Ch * Ch * ((Xs * (U3s - U2s) * U2s) * (omkF + kF * U3s) + kF * m2 * U2s * U2s * dh * (2 * Xh + e3 * dh))
    return [G1, G2, M1, M2, M3, M4, M5p]
def kills_M(z, eps, m2, m3, H):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, Xh, dh, C12, C13, Ch = z
    U2s, U3s = U2 * U2, U3 * U3
    Yh = Xh + e3 * dh
    Xs, Ys = Xh * Xh, Yh * Yh
    C12c, C13c = C12 * C12 * C12, C13 * C13 * C13
    H3 = H * H * H
    M5n = (-(m3 * Ch * Ch * Ch * U2s * (U2s - U3s))
           - e4 * H3 * (e3 * C12c * U3s * U2s * (e2 * U2s - 1) + m2 * C12c * U3s * (e2 * U2s - 1) + m3 * C13c * U2s * (e2 * U3s - 1)))
    M5d = U2s * U3s * (e3 * H3 - Xs * Xh)
    num = H + m2 * U2s * Xh + m3 * U3s * Yh
    L0n = m2 * C12c * U3s * Ys * (e6 * U2s * U2s * H * H - Xs) + m3 * C13c * U2s * Xs * (e6 * U3s * U3s * H * H - Ys)
    L0d = U2s * U3s * Xs * Ys
    return dict(tM5n=M5n, tM5d=M5d, tNum=num, tL0n=L0n, tL0d=L0d, tK3a=num * L0d, tK3b=H * L0n)
def rows_Mb(z, eps, m2, m3, H, F, omkF, kF, Tp, Tm):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, ze, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    zs = ze * ze
    G1 = Tp + m2 * Tm * U2 + m3 * Tm * U3
    G2 = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    b1 = C12 * C12 * (e2 * U2s - 1) * (1 - e4 * U2s * H * H * zs) - U2s
    b2 = C13 * C13 * (e2 * U3s - 1) * (rs - e4 * U3s * H * H * zs) - U3s * rs
    b3 = ga * ga * (U3s - U2s) * (U2s * rs - U3s) - U2s * U3s * rs
    b4 = m3 * U2s * (3 * de + 3 * e3 * de * de + e6 * de * de * de) - U2s * U3s + e3 * U2s * U3s * H * H * H * zs * ze
    Pb = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * H * H * zs - 1) * C12 * C12 * C12 * rs
          + m3 * U2s * C13 * C13 * C13 * (e6 * U3s * U3s * H * H * zs - rs))
    b5p = m2 * F * ze * Pb + m3 * U2s * ga * ga * ga * (((U3s - U2s) * U2s) * (omkF + kF * U3s) + kF * m2 * U2s * U2s * de * (2 + e3 * de))
    return [G1, G2, b1, b2, b3, b4, b5p]
def kills_Mb(z, eps, m2, m3, H):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, ze, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    zs = ze * ze
    C12c, C13c = C12 * C12 * C12, C13 * C13 * C13
    H3 = H * H * H
    M5n = (-(m3 * ga * ga * ga * U2s * (U2s - U3s))
           - e4 * H3 * zs * ze * (e3 * C12c * U3s * U2s * (e2 * U2s - 1) + m2 * C12c * U3s * (e2 * U2s - 1) + m3 * C13c * U2s * (e2 * U3s - 1)))
    M5d = U2s * U3s * (e3 * H3 * zs * ze - 1)
    Pb = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * H * H * zs - 1) * C12c * rs
          + m3 * U2s * C13c * (e6 * U3s * U3s * H * H * zs - rs))
    phi = 1 - e3 * H3 * zs * ze
    W = m3 * U2s * ga * ga * ga * (rho * U2s - U3s)
    D = rho * W
    NumBn = D - (m2 * phi + m3 * rs) * Pb + e3 * H * H * zs * U2s * (m2 * rho - m3) * W
    L0n = m2 * C12c * U3s * rs * (e6 * U2s * U2s * H * H * zs - 1) + m3 * C13c * U2s * (e6 * U3s * U3s * H * H * zs - rs)
    L0d = U2s * U3s * rs
    return dict(tM5n=M5n, tM5d=M5d, tNum=NumBn * conj(D), tL0n=L0n, tL0d=L0d, tK3a=NumBn * L0d, tK3b=D * L0n, _NumBn=NumBn, _D=D)
def urow(z, eps, m2, m3, Tp, Tm):
    u2 = z[0]
    a = Tp + m2 * Tm * u2
    return [eps * eps * eps * u2 * u2 * a * a + m2 * a * a + m3 * m3 * m3 * Tm * Tm * u2 * u2]
ATOMDEF = {
    "MII": {"tEps": "tau^3", "tM2L": "(1 - tau^3 - lam tau^9)/2", "tM3L": "(1 - tau^3 + lam tau^9)/2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
    "Mb": {"tEps": "tau^3", "tM2L": "(1 - tau^3 - lam tau^9)/2", "tM3L": "(1 - tau^3 + lam tau^9)/2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
    "U_lam": {"tEps": "tau^3", "tM2L": "(1 - tau^3 - lam tau^9)/2", "tM3L": "(1 - tau^3 + lam tau^9)/2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
    "MI": {"tEps": "tau^3", "tM3": "1 - tau^3 - m2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
    "MC": {"tEpsC": "mu^3 s^3", "tM2C": "(1 - mu^3 s^3 - s^9)/2", "tM3C": "(1 - mu^3 s^3 + s^9)/2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
    "U_C": {"tEpsC": "mu^3 s^3", "tM2C": "(1 - mu^3 s^3 - s^9)/2", "tM3C": "(1 - mu^3 s^3 + s^9)/2", "tTp": "t^3 + i", "tTm": "t^3 - i"},
}
PINS = {"MII": ["tau", "lam", "t"], "Mb": ["tau", "lam", "t"], "U_lam": ["tau", "lam", "t"], "MI": ["tau", "m2", "t"],
        "MC": ["mu", "s", "t"], "U_C": ["mu", "s", "t"]}
UNK = {"M": ["U2", "U3", "Xh", "dh", "C12", "C13", "Ch"], "Mb": ["U2", "U3", "zeta", "delta", "C12", "C13", "gamma"], "U": ["u2t"]}
def atoms_num(kind, P):
    if kind in ("MII", "Mb", "U_lam"):
        tau, lam, t = P
        return {"tEps": tau ** 3, "tM2L": (1 - tau ** 3 - lam * tau ** 9) / 2, "tM3L": (1 - tau ** 3 + lam * tau ** 9) / 2,
                "tTp": t ** 3 + 1j, "tTm": t ** 3 - 1j}
    if kind == "MI":
        tau, m2, t = P
        return {"tEps": tau ** 3, "tM3": 1 - tau ** 3 - m2, "tTp": t ** 3 + 1j, "tTm": t ** 3 - 1j}
    mu, s, t = P
    return {"tEpsC": mu ** 3 * s ** 3, "tM2C": (1 - mu ** 3 * s ** 3 - s ** 9) / 2, "tM3C": (1 - mu ** 3 * s ** 3 + s ** 9) / 2,
            "tTp": t ** 3 + 1j, "tTm": t ** 3 - 1j}
def build(kind):
    n = 1 if kind.startswith("U") else 7
    W = [J({"var": 3 + j}) for j in range(n)]
    P = [J({"var": k}) for k in range(3)]
    A = lambda nm: J({"atom": nm})
    eps, m2, m3, H, F, omkF, kF, Tp, Tm = base(kind, P, A, False)
    if kind.startswith("U"):
        return urow(W, eps, m2, m3, Tp, Tm), {}
    if kind == "Mb":
        K = kills_Mb(W, eps, m2, m3, H)
        return rows_Mb(W, eps, m2, m3, H, F, omkF, kF, Tp, Tm), {k: v for k, v in K.items() if not k.startswith("_")}
    return rows_M(W, eps, m2, m3, H, F, omkF, kF, Tp, Tm), kills_M(W, eps, m2, m3, H)
def rows_X(w, eps, m2, m3, Tp, Tm):
    e = eps; e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    u2, u3, x, y, c12, c13, C23 = w
    u2s, u3s = u2 * u2, u3 * u3
    xs, ys = x * x, y * y
    G1 = Tp + m2 * Tm * u2 + m3 * Tm * u3
    G2 = e3 * u2s * u3s + m2 * u3s + m3 * u2s
    r12 = c12 * c12 * (e2 * u2s - 1) * (xs - e4 * u2s) - u2s * xs
    r13 = c13 * c13 * (e2 * u3s - 1) * (ys - e4 * u3s) - u3s * ys
    r23 = C23 * C23 * (u3s - u2s) * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
    G = e6 * u2s * u3s + m2 * u3s * xs * x + m3 * u2s * ys * y
    Kr = (u3s * (e3 * u2s + m2) * (e6 * u2s * u2s - xs) * c12 ** 3 * ys + m3 * u2s * c13 ** 3 * xs * (e6 * u3s * u3s - ys)
          + m3 * u2s * C23 ** 3 * (u2s * u2s * ys - u3s * u3s * xs))
    return [G1, G2, r12, r13, r23, G, Kr]
def kills_X(z, eps, m2, m3):
    e2 = eps * eps
    z0, z1, z2, z3, z4, z5, z6 = z
    z0s, z1s, z2s, z3s = z0 * z0, z1 * z1, z2 * z2, z3 * z3
    z4c, z5c, z6c = z4 ** 3, z5 ** 3, z6 ** 3
    e4 = e2 * e2; e6 = e4 * e2
    M5n = -(m3 * z6c * z0s * (z0s - z1s)) - e4 * (eps * e2 * z4c * z1s * z0s * (e2 * z0s - 1) + m2 * z4c * z1s * (e2 * z0s - 1)
                                                 + m3 * z5c * z0s * (e2 * z1s - 1))
    M5d = z0s * z1s * (eps * e2 - z2s * z2)
    num = 1 + m2 * z0s * z2 + m3 * z1s * z3
    L0n = m2 * z4c * z1s * z3s * (e6 * z0s * z0s - z2s) + m3 * z5c * z0s * z2s * (e6 * z1s * z1s - z3s)
    L0d = z0s * z1s * z2s * z3s
    return dict(M5n=M5n, M5d=M5d, num=num, L0n=L0n, L0d=L0d, K3a=num * L0d, K3b=L0n)
def self_check(rng):
    out = {}
    for kind in ("MII", "MI", "MC", "Mb", "U_lam", "U_C"):
        F, KL = build(kind)
        n = len(UNK["U"]) if kind.startswith("U") else 7
        err_tree, err_id, err_kill = 0.0, 0.0, 0.0
        for _ in range(6):
            z = rng.normal(size=n) + 1j * rng.normal(size=n)
            if kind in ("MII", "Mb", "U_lam"):
                P = [0.15 + 0.2 * rng.random(), 0.1 + 3 * rng.random(), 0.2 + 0.7 * rng.random()]
            elif kind == "MI":
                P = [0.15 + 0.2 * rng.random(), 0.4 + 0.04 * rng.random(), 0.2 + 0.7 * rng.random()]
            else:
                P = [0.2 + 0.6 * rng.random(), 0.3 + 0.4 * rng.random(), 0.2 + 0.7 * rng.random()]
            atoms = atoms_num(kind, P)
            env = {k: P[k] for k in range(3)}
            for j in range(n):
                env[3 + j] = z[j]
            got = [ev(f.e, env, atoms) for f in F]
            eps, m2, m3, H, Ff, omkF, kF, Tp, Tm = base(kind, P, lambda nm: atoms[nm], True)
            if kind.startswith("U"):
                ref = urow(list(z), eps, m2, m3, Tp, Tm)
                err_tree = max(err_tree, max(abs(g - r) / (1 + abs(r)) for g, r in zip(got, ref)))
                continue
            if kind == "Mb":
                ref = rows_Mb(list(z), eps, m2, m3, H, Ff, omkF, kF, Tp, Tm)
            else:
                ref = rows_M(list(z), eps, m2, m3, H, Ff, omkF, kF, Tp, Tm)
            err_tree = max(err_tree, max(abs(g - r) / (1 + abs(r)) for g, r in zip(got, ref)))
            e3 = eps ** 3
            kap = e3 / H
            if kind == "Mb":
                U2, U3, ze, de, C12, C13, ga = z
                zM = [U2, U3, 1 / ze, de / ze, C12, C13, ga / ze]
            else:
                zM = list(z)
            U2, U3, Xh, dh, C12, C13, Ch = zM
            zX = [U2, U3, Xh / H, (Xh + e3 * dh) / H, C12, C13, Ch / H]
            RX = rows_X(zX, eps, m2, m3, Tp, Tm)
            RM = rows_M(zM, eps, m2, m3, H, Ff, omkF, kF, Tp, Tm)
            Bt = RX[1]
            M5 = RM[6] / Ff
            chk = [(RM[0], RX[0]), (RM[1], RX[1]), (RM[2], H ** 2 * RX[2]), (RM[3], H ** 2 * RX[3]), (RM[4], H ** 4 * RX[4]),
                   (e3 * RM[5], H ** 3 * RX[5] - Xh ** 3 * Bt),
                   (H * M5, m2 * H ** 5 * RX[6] - m3 * U2 ** 2 * Ch ** 3 * Xh ** 2 * (U2 ** 2 - U3 ** 2) * Bt)]
            err_id = max(err_id, max(abs(a - b) / (1 + abs(b)) for a, b in chk))
            if kind == "Mb":
                pz = [0, 0, 2, 2, 4, 3, 5]
                chk2 = [(got[i], ze ** pz[i] * RM[i]) for i in range(7)]
                err_id = max(err_id, max(abs(a - b) / (1 + abs(b)) for a, b in chk2))
            KX = kills_X(zX, eps, m2, m3)
            if kind == "Mb":
                Kb = kills_Mb(list(z), eps, m2, m3, H)
                fac = dict(tM5n=(ze ** 3 * H ** 3, "M5n"), tM5d=(ze ** 3 * H ** 3, "M5d"), tL0n=(ze ** 4 * H ** 4, "L0n"), tL0d=(ze ** 4 * H ** 4, "L0d"))
                for nm, (f_, xn) in fac.items():
                    err_kill = max(err_kill, abs(Kb[nm] - f_ * KX[xn]) / (abs(Kb[nm]) + 1e-300))
                for nm, v in KL.items():
                    err_kill = max(err_kill, abs(ev(v.e, env, atoms) - Kb[nm]) / (abs(Kb[nm]) + 1e-300))
            else:
                Km = kills_M(zM, eps, m2, m3, H)
                fac = dict(tM5n=(H ** 3, "M5n"), tM5d=(H ** 3, "M5d"), tNum=(H, "num"), tL0n=(H ** 4, "L0n"), tL0d=(H ** 4, "L0d"),
                           tK3a=(H ** 5, "K3a"), tK3b=(H ** 5, "K3b"))
                for nm, (f_, xn) in fac.items():
                    err_kill = max(err_kill, abs(Km[nm] - f_ * KX[xn]) / (abs(Km[nm]) + 1e-300))
                for nm, v in KL.items():
                    err_kill = max(err_kill, abs(ev(v.e, env, atoms) - Km[nm]) / (abs(Km[nm]) + 1e-300))
        out[kind] = dict(tree=err_tree, ident=err_id, kill=err_kill)
    return out
MENU = {"T2": "imNe(tM5n * conj(tM5d))", "T3re": "imNe(tNum * conj(tL0n) * tL0d)",
        "S": "reNegS(tM5n * conj(tM5d) * tNum * conj(tL0n) * tL0d)", "T3ab": "lt: |tK3a| < 9 |tK3b|"}
BASEMAP = {
    "MII": "P = (tau, lam, t) |-> (eps = tau^3, mu = 1, m2 = (1 - tau^3 - lam tau^9)/2, t, s = 1, d2 = -1, d3 = -1); h = m3 - m2 = lam tau^9 >= 0",
    "Mb": "as MII; unknown map Xh = 1/zeta, dh = delta/zeta, Ch = gamma/zeta (zeta != 0 for genuine points; zeta = 0 <=> ESC = 0)",
    "U_lam": "as MII",
    "MI": "P = (tau, m2, t) standard (the same pins); H = 1 - tau^3 - 2 m2 + tau^9 > 0 needed on the box (h >= h0 > 0)",
    "MC": "P = (mu, s, t) |-> (eps = mu^3 s^3, mu_lp1 = 1, m2 = (1 - mu^3 s^3 - s^9)/2, t, s_lp1 = 1, d2 = d3 = -1); tau = mu s, h = s^9",
    "U_C": "as MC",
}
def main():
    od = sys.argv[1]
    os.makedirs(od, exist_ok=True)
    sc = self_check(np.random.default_rng(11))
    print("self-check (max rel err):", json.dumps(sc), flush=True)
    lines = []
    for kind in ("MII", "MI", "MC", "Mb", "U_lam", "U_C"):
        F, KL = build(kind)
        unk = UNK["U"] if kind.startswith("U") else (UNK["Mb"] if kind == "Mb" else UNK["M"])
        D = dict(kind="LP1N_" + kind, labels=[-1, -1], pins=PINS[kind], unknowns=unk, k=3, n=len(unk), F=[f.e for f in F],
                 atoms={k: "<hpAL1 Lean def, value " + v + ">" for k, v in ATOMDEF[kind].items()}, basemap=BASEMAP[kind],
                 scale="constants at 2^80; vars 0..2 = pins; var 3 + j = unknown j", self_check=sc[kind])
        if not kind.startswith("U"):
            D["rows"] = (["Tp A~", "B~", "M1", "M2", "M3", "M4", {"MII": "(1+lam) M5", "MI": "H M5", "MC": "(1+mu^9) M5"}[kind]]
                         if kind != "Mb" else ["Tp A~", "B~", "b1 = zeta^2 M1", "b2 = zeta^2 M2", "b3 = zeta^4 M3", "b4 = zeta^3 M4",
                                               "(1+lam) b5 = zeta^5 (1+lam) M5"])
            D["kill"] = dict(menu=MENU, **{k: v.e for k, v in KL.items()})
        fn = os.path.join(od, "LP1N_%s_trees_v1.json" % kind)
        s = json.dumps(D)
        open(fn, "w").write(s)
        lines.append("%s  %s" % (hashlib.sha256(s.encode()).hexdigest()[:16], os.path.basename(fn)))
    open(os.path.join(od, "SHA16_LP1N_M_trees_v1.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
if __name__ == "__main__":
    main()
