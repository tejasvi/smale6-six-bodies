"""solutions.py: all solutions of y_i^2 = (sum over j other than i of m_j y_j), i = 0 .. 3, with masses m = (1, t1, t2, A0 + A1 t1 + A2 t2 + u), and for each of them what a record holds besides its radii.

The solutions are reached by following paths from sixteen known start points in double precision and are then made exact by Newton's method with 50 digits. All numbers are whole, in units of 2^-80."""
import itertools
import numpy as np
import mpmath as mp

SC = 2 ** 80
S3C = 2093920942154385339393396          # the square root of 3
mp.mp.dps = 50


def amat(m, a, b):
    # rows i, cols j; masses mh = (1, m0, m1, m2); pattern z01=z02=z03=z12=1, z13=a, z23=b
    z = {(0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 2): 1, (1, 3): a, (2, 3): b}
    mh = [mp.mpf(1), m[0], m[1], m[2]]
    A = mp.matrix(4, 4)
    for i in range(4):
        for j in range(4):
            if i != j:
                A[i, j] = z[(min(i, j), max(i, j))] * mh[j]
    return A


def track(A, start, gam):
    x = np.array(start, dtype=complex)
    t, dt = 0.0, 0.02
    while t < 1.0:
        t1 = min(1.0, t + dt)
        Hx = lambda x, t: (1 - t) * gam * np.diag(2 * x) + t * (np.diag(2 * x) - A)
        Ht = lambda x, t: -gam * (x * x - 1) + (x * x - A @ x)
        H = lambda x, t: (1 - t) * gam * (x * x - 1) + t * (x * x - A @ x)
        try:
            dx = np.linalg.solve(Hx(x, t), -Ht(x, t))
        except np.linalg.LinAlgError:
            return None
        xp = x + dx * (t1 - t)
        ok = False
        for it in range(10):
            try:
                st = np.linalg.solve(Hx(xp, t1), -H(xp, t1))
            except np.linalg.LinAlgError:
                break
            xp = xp + st
            if np.max(np.abs(st)) < 1e-13 * (1 + np.max(np.abs(xp))):
                ok = True
                break
        if ok and np.max(np.abs(xp - x)) < 0.25 * (1 + np.max(np.abs(x))):
            x, t = xp, t1
            dt = min(0.05, dt * 1.6)
        else:
            dt *= 0.5
            if dt < 1e-12:
                return None
    return x


def newton_mp(Am, y0, iters=80):
    y = mp.matrix([mp.mpc(c) for c in y0])
    for it in range(iters):
        F = mp.matrix(4, 1)
        J = mp.matrix(4, 4)
        Ay = Am * y
        for i in range(4):
            F[i] = y[i] ** 2 - Ay[i]
            for j in range(4):
                J[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        st = mp.lu_solve(J, -F)
        y = y + st
        if mp.norm(st) < mp.mpf(10) ** (-50) * (1 + mp.norm(y)):
            break
    return y


def solve_all(m, a, b, want):
    Am = amat(m, a, b)
    A = np.array([[complex(Am[i, j]) for j in range(4)] for i in range(4)])
    sols = []
    for gam in (complex(0.8, 0.6), complex(-0.3, 0.95), complex(0.6, -0.8), complex(0.28, 0.96), complex(-0.96, -0.28)):
        for s in itertools.product([1, -1], repeat=4):
            x = track(A, s, gam)
            if x is None or np.max(np.abs(x)) < 1e-9 * (1 + np.max(np.abs(A))):
                continue
            y = newton_mp(Am, x)
            if mp.norm(y) < mp.mpf(10) ** (-30):
                continue
            if all(mp.norm(y - z) > mp.mpf(10) ** (-20) * (1 + mp.norm(y)) for z in sols):
                sols.append(y)
        if len(sols) >= want:
            break
    return Am, sols


def realify(Jc):
    n = Jc.rows
    M = mp.matrix(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            M[i, j] = mp.re(Jc[i, j])
            M[i, n + j] = -mp.im(Jc[i, j])
            M[n + i, j] = mp.im(Jc[i, j])
            M[n + i, n + j] = mp.re(Jc[i, j])
    return M


def inverse(Y, digits=60):
    """the matrix Z: the inverse of a matrix of whole numbers, rounded"""
    n = len(Y)
    with mp.workdps(digits):
        Z = mp.inverse(mp.matrix([[mp.mpf(Y[a][c]) / SC for c in range(n)] for a in range(n)])); return [[int(mp.nint(Z[a, c] * SC)) for c in range(n)] for a in range(n)]


def solutions(pc, A):
    """centre, slopes, near-inverse, its inverse, the largest coordinate, the direction of g = sum m_j y_j^3, and which coordinates are the smallest and the largest; sorted by the centre"""
    A0, A1, A2 = A; t1c, t2c, uc = [mp.mpf(pc[t]) / SC for t in range(3)]
    m = [t1c, t2c, mp.mpf(A0) / SC + mp.mpf(A1) / SC * t1c + mp.mpf(A2) / SC * t2c + uc]
    Am, sols = solve_all(m, 1, 1, 15); out = []
    for y in sols:
        Jm = mp.matrix(4, 4)
        for i in range(4):
            for j in range(4):
                Jm[i, j] = (2 * y[i] if i == j else 0) - Am[i, j]
        # dF/dmass (columns m0 m1 m2), then chain rule to params (t1, t2, u, s)
        Fm = mp.matrix(4, 3)
        Fm[0, 0], Fm[0, 1], Fm[0, 2] = -y[1], -y[2], -y[3]
        Fm[1, 1], Fm[1, 2] = -y[2], -y[3]
        Fm[2, 0], Fm[2, 2] = -y[1], -y[3]
        Fm[3, 0], Fm[3, 1] = -y[1], -y[2]
        Fp = mp.matrix(4, 4)
        a1, a2 = mp.mpf(A1) / SC, mp.mpf(A2) / SC
        for i in range(4):
            Fp[i, 0] = Fm[i, 0] + a1 * Fm[i, 2]
            Fp[i, 1] = Fm[i, 1] + a2 * Fm[i, 2]
            Fp[i, 2] = Fm[i, 2]
            Fp[i, 3] = 0
        Ji = mp.inverse(Jm)
        dy = -(Ji * Fp)
        V = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(4)] for j in range(4)] + \
            [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(4)] for j in range(4)]
        Mi = mp.inverse(realify(Jm))
        Y = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(8)] for a_ in range(8)]
        ay = [abs(complex(y[j])) for j in range(4)]
        gv = y[0] ** 3 + m[0] * y[1] ** 3 + m[1] * y[2] ** 3 + m[2] * y[3] ** 3
        c = mp.conj(gv) / abs(gv) if abs(gv) > 0 else mp.mpc(0)
        out.append({'cR': [int(mp.nint(SC * mp.re(y[j]))) for j in range(4)], 'cI': [int(mp.nint(SC * mp.im(y[j]))) for j in range(4)], 'V': V, 'Y': Y, 'Z': inverse(Y), 'jn': max(range(4), key=lambda j: ay[j]),
                    'g': (int(mp.nint(SC * mp.re(c))), int(mp.nint(SC * mp.im(c)))), 'r': (min(range(4), key=lambda j: ay[j]), max(range(4), key=lambda j: ay[j]))})
    return sorted(out, key=lambda D: D['cR'] + D['cI'])
