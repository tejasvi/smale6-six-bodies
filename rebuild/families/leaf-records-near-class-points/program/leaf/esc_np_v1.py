import numpy as np
import sympy as sp
m1, m2, m3, a, b, dl = sp.symbols('m1 m2 m3 a b dl')
X, Y, H12, H13, H23 = sp.symbols('X Y H12 H13 H23')
ZS = (X, Y, H12, H13, H23)
CH = ('A', 'Bp', 'D', 'E', 'Z')

def chart_rows_sym(ch):
    if ch == 'A':
        d = dl
        R = H13 ** 3 * Y * (b ** 2 - Y ** 2) + H23 ** 3 * X * Y * (a ** 2 * Y ** 2 - b ** 2 * X ** 2)
        return [m2 * b * (X ** 3 - 1) + m3 * a * (Y ** 3 - 1), H12 ** 2 * (X ** 2 - a) - a * d, H13 ** 2 * (b - 1) * (Y ** 2 - b) - b, H23 ** 2 * (b - a) * (a * Y ** 2 - b * X ** 2) - a * b, a * X * H12 * (H12 ** 2 - 1) - d * d * R]
    if ch == 'D':
        return [m2 * b * (X ** 3 - 1) + m3 * a * (Y ** 3 - 1), H12 ** 2 * (X ** 2 - a) - a, H13 ** 2 * (b - 1) * (Y ** 2 - b) - b * dl ** 2, H23 ** 2 * (b - a) * (a * Y ** 2 - b * X ** 2) - a * b, H12 ** 3 * X * (a ** 2 - X ** 2) - H13 ** 3 * Y * (b ** 2 - Y ** 2) - dl ** 3 * H23 ** 3 * X * Y * (a ** 2 * Y ** 2 - b ** 2 * X ** 2)]
    if ch == 'E':
        return [m2 * b * (X ** 3 - 1) + m3 * a * (Y ** 3 - 1), H12 ** 2 * (X ** 2 - a) - a, H13 ** 2 * (b - 1) * (Y ** 2 - b) - b, H23 ** 2 * (b - a) * (a * Y ** 2 - b * X ** 2) - a * b * dl ** 2, H12 ** 3 * X * (a ** 2 - X ** 2) - dl ** 3 * H13 ** 3 * Y * (b ** 2 - Y ** 2) - H23 ** 3 * X * Y * (a ** 2 * Y ** 2 - b ** 2 * X ** 2)]
    if ch == 'Bp':
        S_, rho, G12, G13, G23 = ZS
        d3, d6, d9 = (dl ** 3, dl ** 6, dl ** 9)
        return [m2 * b * (1 - d9 * S_ ** 3) + m3 * a * (rho ** 3 - d9 * S_ ** 3), G12 ** 2 * (1 - a * d6 * S_ ** 2) - a, G13 ** 2 * (b - 1) * (rho ** 2 - b * d6 * S_ ** 2) - b * rho ** 2, G23 ** 2 * (b - a) * (a * rho ** 2 - b) - a * b, S_ * rho ** 2 * G12 ** 3 * (a ** 2 * d6 * S_ ** 2 - 1) - d3 * S_ * G13 ** 3 * (b ** 2 * d6 * S_ ** 2 - rho ** 2) - G23 ** 3 * rho ** 3 * (a ** 2 * rho ** 2 - b ** 2)]
    if ch == 'Z':
        d3, d6, d9 = (dl ** 3, dl ** 6, dl ** 9)
        return [m2 * b * (d9 * X ** 3 - 1) + m3 * a * (Y ** 3 - 1), H12 ** 2 * (d6 * X ** 2 - a) - a, H13 ** 2 * (b - 1) * (Y ** 2 - b) - b, H23 ** 2 * (b - a) * (a * Y ** 2 - b * d6 * X ** 2) - a * b, H12 ** 3 * X * (a ** 2 - d6 * X ** 2) - H13 ** 3 * Y * (b ** 2 - Y ** 2) - d3 * H23 ** 3 * X * Y * (a ** 2 * Y ** 2 - b ** 2 * d6 * X ** 2)]
    raise ValueError(ch)
_F, _J = ({}, {})
ARGS = ZS + (dl, a, b, m1, m2, m3)
for _ch in CH:
    rows = chart_rows_sym(_ch)
    _F[_ch] = sp.lambdify(ARGS, rows, 'numpy')
    _J[_ch] = sp.lambdify(ARGS, [[sp.diff(r, z) for z in ZS] for r in rows], 'numpy')

def base(ch, m, t):
    aa = 1 + t if ch == 'A' else 1 + t * t
    bb = -m[2] * aa / (m[0] * aa + m[1])
    return (t, aa, bb)

def FJ(ch, Z, m, t):
    tt, aa, bb = base(ch, m, t)
    shp = np.broadcast(*Z, tt, *m).shape
    F = np.stack([np.broadcast_to(np.asarray(f, dtype=complex), shp) for f in _F[ch](*Z, tt, aa, bb, *m)], -1)
    Jl = _J[ch](*Z, tt, aa, bb, *m)
    J = np.stack([np.stack([np.broadcast_to(np.asarray(Jl[i][j], dtype=complex), shp) for j in range(5)], -1) for i in range(5)], -2)
    return (F, J)

def newton(ch, Z, m, t, iters=8):
    Z = [np.asarray(z, dtype=complex) for z in Z]
    err = None
    for _ in range(iters):
        F, J = FJ(ch, Z, m, t)
        dz = np.linalg.solve(J, F[..., None])[..., 0]
        Z = [Z[k] - dz[..., k] for k in range(5)]
        err = np.max(np.abs(dz), axis=-1)
    return (Z, err)

def limit_roots(ch, m):
    m1_, m2_, m3_ = m
    b0 = -m3_ / (m1_ + m2_)
    w = np.exp(2j * np.pi / 3)
    cb = lambda z: [complex(z) ** (1 / 3) * w ** k for k in range(3)]
    sq = lambda z: [np.sqrt(complex(z)), -np.sqrt(complex(z))]
    out = []
    if ch == 'A':
        for X_ in (1.0, -1.0):
            for Y_ in cb(1 - m2_ * b0 * (X_ ** 3 - 1) / m3_):
                for h12 in (1.0, -1.0):
                    for h13 in sq(b0 / ((b0 - 1) * (Y_ ** 2 - b0))):
                        for h23 in sq(b0 / ((b0 - 1) * (Y_ ** 2 - b0 * X_ ** 2))):
                            out.append([X_, Y_, h12, h13, h23])
    elif ch == 'D':
        for Y_ in sq(b0):
            for X_ in cb(-(m1_ + m3_ * Y_) / m2_):
                for h12 in sq(1 / (X_ ** 2 - 1)):
                    for h13 in cb(h12 ** 3 * X_ * (1 - X_ ** 2) / (Y_ * b0 * (b0 - 1))):
                        for h23 in sq(b0 / ((b0 - 1) * (Y_ ** 2 - b0 * X_ ** 2))):
                            out.append([X_, Y_, h12, h13, h23])
    elif ch == 'E':
        for rho in sq(b0):
            for X_ in cb((m2_ * b0 + m3_) / (m2_ * b0 + m3_ * rho ** 3)):
                Y_ = rho * X_
                for h12 in sq(1 / (X_ ** 2 - 1)):
                    for h13 in sq(b0 / ((b0 - 1) * (Y_ ** 2 - b0))):
                        for h23 in cb(h12 ** 3 * (1 - X_ ** 2) / (Y_ * X_ ** 2 * b0 * (1 - b0))):
                            out.append([X_, Y_, h12, h13, h23])
    elif ch == 'Bp':
        for rho in cb(-m2_ * b0 / m3_):
            for g12 in (1.0, -1.0):
                for g13 in sq(b0 / (b0 - 1)):
                    for g23 in sq(b0 / ((b0 - 1) * (rho ** 2 - b0))):
                        S_ = -g23 ** 3 * rho * (rho ** 2 - b0 ** 2) / g12 ** 3
                        out.append([S_, rho, g12, g13, g23])
    elif ch == 'Z':
        for Y_ in cb(m1_ / (m1_ + m2_)):
            for h12 in sq(-1):
                for h13 in sq(b0 / ((b0 - 1) * (Y_ ** 2 - b0))):
                    for h23 in sq(b0 / ((b0 - 1) * Y_ ** 2)):
                        X_ = h13 ** 3 * Y_ * (b0 ** 2 - Y_ ** 2) / h12 ** 3
                        out.append([X_, Y_, h12, h13, h23])
    return [[complex(v) for v in r] for r in out]

def class_reps(ch, m):
    reps = []
    for Z in limit_roots(ch, m):
        if any((abs(Z[0] - W[0]) + abs(Z[1] - W[1]) < 1e-09 and max((abs(Z[k] + W[k]) for k in (2, 3, 4))) < 1e-09 for W in reps)):
            continue
        reps.append(Z)
    return reps

def to_fibre(ch, Z, t):
    if ch == 'A':
        return [Z[0], Z[1], Z[2] / t, Z[3], Z[4]]
    if ch == 'D':
        return [Z[0], Z[1], Z[2] / t, Z[3] / t, Z[4]]
    if ch == 'E':
        return [Z[0], Z[1], Z[2] / t, Z[3], Z[4] / t]
    if ch == 'Z':
        return [t ** 3 * Z[0], Z[1], Z[2] / t, Z[3], Z[4]]
    if ch == 'Bp':
        S_, rho, g12, g13, g23 = Z
        return [1 / (t ** 3 * S_), rho / (t ** 3 * S_), t ** 2 * g12 * S_, t ** 3 * g13 * S_ / rho, t ** 3 * g23 * S_]

def track_ray(ch, Z0, m, t_end, steps=40, iters=5):
    shp = np.broadcast(np.asarray(t_end), *[np.asarray(v) for v in m]).shape
    Z = [np.full(shp, z, dtype=complex) for z in Z0]
    ok = np.ones(shp, dtype=bool)
    for k in range(1, steps + 1):
        Z, err = newton(ch, Z, m, t_end * k / steps, iters=iters)
        ok &= np.isfinite(err) & (err < 1e-08)
    return (Z, ok)
