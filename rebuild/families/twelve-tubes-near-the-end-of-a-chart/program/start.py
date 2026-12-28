"""start.py: the twelve solutions at the end T = 0 of the chart, to 40 digits (mpmath). They solve one polynomial of degree 12 in xi; the
other unknowns follow. From here end_cell.py follows them into the cell."""
import mpmath as mp


def rows7(z, m1, m2):
    u2, u3, xi, ze, g12, g13, g23 = z
    m3 = 1 - m1 - m2
    a, b = u2 * u2, u3 * u3
    x, y = u2, u3
    return [m1 + m2 * u2 + m3 * u3,
            m1 * a * b + m2 * b + m3 * a,
            1 + m2 * u2 * xi * 3 + m3 * u3 * ze * 3,
            (a - 1) * xi * 2 * g12 ** 2 - 1,
            (b - 1) * ze * 2 * g13 ** 2 - 1,
            (b - a) * (ze - xi) * 2 * g23 ** 2 - 1,
            x * (a * a - x * x) * g12 ** 3 - y * (b * b - y * y) * g13 ** 3 - x * y * (a * a * y * y - b * b * x * x) * g23 ** 3]


def newton7(z, m1, m2):
    h = mp.mpf(10) ** (-(mp.mp.dps // 2))
    for _ in range(40):
        F = rows7(z, m1, m2)
        J = mp.matrix(7, 7)
        for j in range(7):
            zz = list(z)
            zz[j] = zz[j] + h
            Fh = rows7(zz, m1, m2)
            for i in range(7):
                J[i, j] = (Fh[i] - F[i]) / h
        st = mp.lu_solve(J, mp.matrix(F))
        z = [z[i] - st[i] for i in range(7)]
        if max(abs(s) for s in st) < mp.mpf(10) ** (-(mp.mp.dps - 8)):
            break
    return z


def lead(m1, m2, u2, u3):
    """the point (u2, u3) of the end, from its first digits"""
    m3 = 1 - m1 - m2
    for _ in range(40):
        F = [m1 + m2 * u2 + m3 * u3, m1 * u2 ** 2 * u3 ** 2 + m2 * u3 ** 2 + m3 * u2 ** 2]
        J = mp.matrix([[m2, m3], [2 * m1 * u2 * u3 ** 2 + 2 * m3 * u2, 2 * m1 * u2 ** 2 * u3 + 2 * m2 * u3]])
        st = mp.lu_solve(J, mp.matrix(F))
        u2, u3 = u2 - st[0], u3 - st[1]
    return u2, u3


def twelve(m1, m2, u2, u3):
    """the solutions z = (u2, u3, xi, zeta, g12, g13, g23), one sign of g12 for each"""
    m3 = 1 - m1 - m2
    a, b = u2 * u2, u3 * u3

    def zeta(xi):
        return -(1 + 3 * m2 * u2 * xi) / (3 * m3 * u3)
    pts = [mp.mpf(k) / 3 + mp.mpc(0, 1) * mp.mpf(k * k % 7) / 5 for k in range(1, 14)]
    vals = []
    for p in pts:
        ze = zeta(p)
        R = ze - p
        t1, t2, t3 = a ** 3 / (2 * (a - 1) * p ** 3), b ** 3 / (2 * (b - 1) * ze ** 3), a ** 3 * b ** 3 / (2 * (b - a) * R ** 3)
        vals.append(4 * p ** 6 * ze ** 6 * R ** 6 * (t1 * t1 + t2 * t2 + t3 * t3 - 2 * t1 * t2 - 2 * t1 * t3 - 2 * t2 * t3))
    c = mp.lu_solve(mp.matrix([[p ** j for j in range(13)] for p in pts]), mp.matrix(vals))
    out = []
    for xi in mp.polyroots([c[j] for j in range(13)][::-1], maxsteps=500, extraprec=500):
        ze = zeta(xi)
        g12 = mp.sqrt(1 / (2 * (a - 1) * xi))
        best = None
        for s2 in (1, -1):
            for s3 in (1, -1):
                z = [u2, u3, xi, ze, g12, s2 * mp.sqrt(1 / (2 * (b - 1) * ze)), s3 * mp.sqrt(1 / (2 * (b - a) * (ze - xi)))]
                nr = max(abs(t) for t in rows7(z, m1, m2))
                if best is None or nr < best[0]:
                    best = (nr, z)
        out.append(newton7(best[1], m1, m2))
    return out
