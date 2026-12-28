"""the closed limits of the band families at MU = 0 and Newton steps"""
import os
import sys
import json
import time
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import sympy as sp
import mpmath as mp
import band_rows as R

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


def newton_np(f, j, par, z, it=30, tol=1e-14):
    z = np.array(z, dtype=complex)
    for _ in range(it):
        F = np.array(f(*par, *z), dtype=complex)
        Jm = np.array(j(*par, *z), dtype=complex)
        try:
            dz = np.linalg.solve(Jm, -F)
        except np.linalg.LinAlgError:
            return z, False
        z = z + dz
        if not np.all(np.isfinite(z)):
            return z, False
        if np.max(np.abs(dz)) < tol * max(1.0, np.max(np.abs(z))):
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
        dz = np.linalg.solve(Jm, -F)
        z = z + dz
        if np.max(np.abs(dz)) < 1e-15 * max(1, np.max(np.abs(z))):
            break
    return z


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
