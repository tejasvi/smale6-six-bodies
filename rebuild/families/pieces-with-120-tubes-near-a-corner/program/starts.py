"""The start points of the 120 classes of a root over the middle (mu, th, t) of a box.

The five classes of the band are known in closed form at mu = 0; from there Newton steps lead to mu (double precision). The classes near the corner start from
an exact solution at q = 0 or nu = 0 and are continued with sixty digits. A class stands for a pair of solutions that differ by a sign of the C unknowns."""
import math

import linear
import mpmath as mp
import numpy as np
import start_rows as E

BAND = (('A', 1, 'BA', E.band_A_fn, E.band_A_jn), ('B', 1, 'BBp', E.band_B_plus_fn, E.band_B_plus_jn), ('B', -1, 'BBm', E.band_B_minus_fn, E.band_B_minus_jn),
        ('C', 1, 'BC', E.band_C_fn, E.band_C_jn), ('X', 1, 'BX', E.band_X_fn, E.band_X_jn))
THIRD = 0.3          # below this t the classes at the third root are left to the classes near the corner


def newton_double(f, j, par, z, it=30, tol=1e-14):
    z = np.array(z, dtype=complex)
    for _ in range(it):
        F = np.array(f(*par, *z), dtype=complex)
        Jm = np.array(j(*par, *z), dtype=complex)
        try:
            dz = linear.solve(Jm, -F)
        except np.linalg.LinAlgError:
            return z, False
        z = z + dz
        if not np.all(np.isfinite(z)):
            return z, False
        if np.max(np.abs(dz)) < tol * max(1.0, np.max(np.abs(z))):
            return z, True
    return z, False


def first_two(mu, th, t, ab):
    z = np.array(ab, dtype=complex)
    for _ in range(40):
        F = np.array(E.UAn(mu, th, t, *z), dtype=complex)
        Jm = np.array(E.UJn(mu, th, t, *z), dtype=complex)
        dz = linear.solve(Jm, -F)
        z = z + dz
        if np.max(np.abs(dz)) < 1e-15 * max(1, np.max(np.abs(z))):
            break
    return z


def length(x, y):
    """the root of x^2 + y^2 with one fused step (C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481, 2019); the C libraries do not agree in its
    last digit. Where the smaller number b is more than half of a: a^2 + b^2 = 2ab + (a - b)^2."""
    b, a = sorted((abs(x), abs(y)))
    d = a - b
    return math.sqrt(linear.fma(2 * b, a, d * d) if 2 * b >= a else linear.fma(a, a, b * b))


def square_root(z):
    """t = sqrt((|z| + |x|) / 2) and w = |y| / (2 t): the root is t + iw or w + it by the sign of x, with the sign of y"""
    x, y = float(z.real), float(z.imag)
    t = math.sqrt(0.5 * (length(x, y) + abs(x)))
    w = 0.5 * (abs(y) / t)
    r, s = (t, w) if x >= 0 else (w, t)
    return np.complex128(complex(r, math.copysign(s, y)))


def cube_roots(w):
    w = complex(w)
    r = length(w.real, w.imag) ** (1.0 / 3)
    a = math.atan2(w.imag, w.real) / 3
    return [r * np.exp(1j * (a + 2 * np.pi * k / 3)) for k in range(3)]


def at_third_root(T, pts, b):
    if T not in ('B', 'C'):
        return [False] * len(pts)
    y3 = min(cube_roots(-b * b), key=lambda y: abs(y + b))
    return [abs(complex(p[1]) - y3) < 1e-6 * max(1.0, abs(y3)) for p in pts]


def limits(T, s, a, b):
    """the solutions at mu = 0"""
    pts = []
    b2 = b * b
    if T == 'A':
        for X in cube_roots(b2):
            for C12 in (b, -b):
                for k in range(3):
                    C13 = C12 * np.exp(2j * np.pi * k / 3)
                    for sy in (1, -1):
                        Y = sy * 1j * C13 / b
                        for sc in (1, -1):
                            C23 = sc * 1j * b * Y
                            pts.append([X, Y, C12, C13, C23])
    elif T == 'B':
        for Y in cube_roots(-b2):
            c13s = square_root(b2 * Y * Y / (b2 - Y * Y))
            for C13 in (c13s, -c13s):
                for k in range(3):
                    C12 = C13 * np.exp(2j * np.pi * k / 3)
                    X1 = b2 / (2 * s * C12 * C12)
                    for sc in (1, -1):
                        pts.append([X1, Y, C12, C13, sc * C13])
    elif T == 'C':
        for Y in cube_roots(-b2):
            for sx in (1, -1):
                X = sx * Y / b
                c13s = square_root(b2 * Y * Y / (b2 - Y * Y))
                c12s = square_root(b2 * X * X / (X * X - 1))
                for C13 in (c13s, -c13s):
                    for C12 in (c12s, -c12s):
                        for Cc in cube_roots(-Y * Y * C13 ** 3 / b2 ** 2):
                            Bt = b2 * b2 * X * X * Y * Y / (Cc * Cc)
                            pts.append([X, Y, C12, C13, Cc, Bt])
    else:
        for CC12 in (b, -b):
            for CC13 in (1j * b, -1j * b):
                CC23 = -CC13 ** 3 / b2 ** 2
                for YY in (CC23, -CC23):
                    for k in range(3):
                        XX = YY * np.exp(2j * np.pi * k / 3)
                        pts.append([XX, YY, CC12, CC13, CC23])
    return pts


def one_of_each_pair(pts):
    keep, used = [], set()
    P = [np.array(p, dtype=complex) for p in pts]
    for i, p in enumerate(P):
        if i in used:
            continue
        q = p.copy()
        q[2:5] = -q[2:5]
        d = [np.max(np.abs(P[j] - q)) / max(1.0, np.max(np.abs(q))) for j in range(len(P))]
        j = int(np.argmin(d))
        assert d[j] < 1e-9 and j != i
        used.update((i, j))
        keep.append(i)
    return keep


def band(mu_c, th, t, root, nsub=16):
    """the first two unknowns and the start points (kind, z) of the classes of the band"""
    tp, tmm = complex(t ** 3, 1), complex(t ** 3, -1)
    b0 = -tp / tmm
    a0 = (-1j if root == 1 else 1j) * b0
    pts = {}
    for T, s, kind, f, j in BAND:
        lim = limits(T, s, a0, b0)
        third = at_third_root(T, lim, b0)
        idx = one_of_each_pair(lim)
        if t < THIRD:
            idx = [i for i in idx if not third[i]]
        pts[kind] = [np.array(lim[i], dtype=complex) for i in idx]
    ab = np.array([a0, b0])
    cur = 0.0
    todo = list(np.linspace(0, mu_c, nsub + 1)[1:])
    while todo:
        mt = todo[0]
        abn = first_two(mt, th, t, ab)
        newp, good = {}, True
        for T, s, kind, f, j in BAND:
            lst = []
            for p in pts[kind]:
                z, ok = newton_double(f, j, [mt, th, t, abn[0], abn[1]], p)
                if not ok or np.max(np.abs(z - p)) > 0.2 * max(1.0, np.max(np.abs(p))):
                    good = False
                    break
                lst.append(z)
            if not good:
                break
            newp[kind] = lst
        if good:
            pts, ab, cur = newp, abn, mt
            todo.pop(0)
        else:
            if mt - cur < 1e-8:
                raise RuntimeError('continuation failed at mu %.6g' % cur)
            todo.insert(0, 0.5 * (cur + mt))
    return ab, [(kind, [ab[0], ab[1]] + list(z)) for _, _, kind, _, _ in BAND for z in pts[kind]]


def newton_long(rows, jac, par, z, drop, bound, itmax=60):
    """Newton steps with sixty digits"""
    n = len(z)
    tol = mp.mpf(10) ** (-(mp.mp.dps - drop))
    z = [mp.mpc(x) for x in z]
    for it in range(itmax):
        F = mp.matrix(rows(*par, *z))
        if mp.norm(F) < tol:
            return z
        Jl = jac(*par, *z)
        J = mp.matrix(n, n)
        for a in range(n):
            for k in range(n):
                J[a, k] = Jl[n * a + k]
        try:
            dz = mp.lu_solve(J, F)
        except ZeroDivisionError:
            return None
        z = [z[k] - dz[k] for k in range(n)]
        if max(abs(x) for x in z) > mp.mpf(10) ** bound:
            return None
    F = mp.matrix(rows(*par, *z))
    return z if mp.norm(F) < mp.mpf(10) ** (-(mp.mp.dps // 2)) else None


def at_q_zero(first, T, root, j, c):
    zeta = (T + 1j) / (T - 1j)
    v3 = -zeta
    w2 = (-1j if root == 1 else 1j) * v3
    s = mp.cbrt((1j - T) / (1j + T))
    F = (s - 1) / T
    om = mp.exp(2j * mp.pi / 3)
    C13 = mp.sqrt(-v3 ** 2 * s ** 2 / (F * (2 + T * F)))
    if first:
        C12 = om ** j * C13
        C23 = mp.sqrt(w2 ** 2 * s ** 2 / (F * (2 + T * F))) * (1 if c == 0 else -1)
        return [w2, v3, -w2 ** 2 / (2 * C12 ** 2), F, C12, C13, C23]
    C12 = mp.sqrt(-w2 ** 2 * s ** 2 / (F * (2 + T * F))) * (1 if c == 0 else -1)
    C23 = mp.cbrt(-C13 ** 3 * s ** 2 / v3 ** 2) * om ** j
    return [w2, v3, F, w2 ** 2 * s ** 3 / (2 * C23 ** 2), C12, C13, C23]


def collision(first, q, th, T, root, j, c):
    rows, jac = (E.E2_NA2_rows, E.E2_NA2_jac) if first else (E.E2_NB2_rows, E.E2_NB2_jac)
    z = at_q_zero(first, T, root, j, c)
    for x in [q * mp.mpf(k) / 8 for k in range(1, 9)] if q > mp.mpf('0.02') else [q]:
        z = newton_long(rows, jac, (x, th, T), z, 10, 12)
        if z is None:
            return None
    return z


def continued(step, z, end, n):
    before, todo, k = mp.mpf(0), [end * mp.mpf(i) / n for i in range(1, n + 1)], 0
    while k < len(todo):
        x = todo[k]
        new = step(x, z)
        if new is None:
            if x - before < mp.mpf(10) ** -6:
                return None
            todo.insert(k, (before + x) / 2)
            continue
        z, before, k = new, x, k + 1
    return z


def crossing_b(first, q, th, T, root, j, c):
    rows, jac = (E.XB_NA2c_rows, E.XB_NA2c_jac) if first else (E.XB_NB2c_rows, E.XB_NB2c_jac)
    return continued(lambda x, z: newton_long(rows, jac, (x, th, T, x ** 3 / T), z, 12, 12), at_q_zero(first, T, root, j, c), q, 24)


def crossing_a(first, mu, th, w, root, j, c):
    ah, om = (mp.mpc(0, -1) if root == 1 else mp.mpc(0, 1)), mp.exp(2j * mp.pi / 3)
    if first:
        rows, jac, r = E.XA_L_rows, E.XA_L_jac, om ** j
        z = [ah, mp.mpc(1), mp.mpf(1) / 2, -1 / (2 * r ** 2), -(4 * r ** 2 / 3) * (ah + 1j * w ** 3), r, r * (1 if c == 0 else -1)]
    else:
        rows, jac, rd = E.XA_C_rows, E.XA_C_jac, -om ** j
        z = [ah, mp.mpc(1), -mp.mpf(1) / 2, -mp.mpf(1) / 2, -(mp.mpf(4) / 3) * (ah + 1j * w ** 3), mp.mpc(0, 1) * (1 if c == 0 else -1), rd, 1 / rd ** 2]
    z = continued(lambda x, y: newton_long(rows, jac, (x, th, w), y, 12, 15), z, mu, max(4, int(mu / mp.mpf('0.02')) + 1))
    return list(z) + [1 / z[5], 1 / mp.sqrt(z[4])] if first and z is not None else z


def corner(kind, mu, th, t, root):
    """six start points of a class near the corner"""
    mu, th, t = mp.mpf(mu), mp.mpf(th), mp.mpf(t)
    out = []
    for j in range(3):
        for c in range(2):
            if kind in ('XEL', 'XEC'):
                z = collision(kind == 'XEL', mu ** 6, th, t ** 3, root, j, c)
            elif kind in ('XBL', 'XBC'):
                z = crossing_b(kind == 'XBL', mu ** 6, th, t ** 3, root, j, c)
            else:
                z = crossing_a(kind == 'XLV', mu, th, t / mu ** 6, root, j, c)
            out.append([complex(float(mp.re(v)), float(mp.im(v))) for v in z])
    return out


def all_points(mu, th, t, root, corner_kinds):
    mp.mp.dps = 60
    ab, points = band(mu, th, t, root)
    for kind in corner_kinds:
        points += [(kind, z) for z in corner(kind, mu, th, t, root)]
    return complex(ab[0]), points
