"""Newton's method over a torus of masses around the centre of a box, and the Fourier fit of the polynomials."""
import numpy as np
import floating as PF
import linear

def newton(fs, key, X, pins, iters=8, tol=1e-14):
    """batched Newton for the chart system `key`; X: list of 5 arrays (shape K); pins: list of 4 arrays.
    Returns (X, ok mask, last step norm)."""
    X = [x.copy() for x in X]
    K = X[0].shape[0]
    step = np.full(K, np.inf)
    for _ in range(iters):
        F = np.stack(fs.F(key, X, pins), axis=-1)  # (K, 5)
        J = np.array(fs.J(key, X, pins))  # (5, 5, K)
        J = np.moveaxis(J, -1, 0)  # (K, 5, 5)
        try:
            dx = linear.solve(J, F)
        except np.linalg.LinAlgError:
            dx = np.full((K, 5), np.nan, dtype=complex)
        for k in range(5):
            X[k] = X[k] - dx[:, k]
        scale = np.maximum(1.0, np.max(np.abs(np.stack(X, axis=-1)), axis=-1))
        step = np.max(np.abs(dx), axis=-1) / scale
        if np.all(step < tol):
            break
    ok = np.isfinite(step) & (step < 1e-9)
    return X, ok, step


def newton_u(fs, u, pins3, iters=30, tol=1e-15):
    u = u.copy()
    for _ in range(iters):
        f = fs.U(u, pins3)
        df = fs.dU(u, pins3)
        du = f / df
        u = u - du
        if np.all(np.abs(du) < tol * np.maximum(1.0, np.abs(u))):
            break
    return u


def torus(N, rho=1.0):
    th = 2 * np.pi * np.arange(N) / N
    z1 = rho * np.exp(1j * th)[:, None] * np.ones((1, N))
    z2 = rho * np.exp(1j * th)[None, :] * np.ones((N, 1))
    return z1.ravel(), z2.ravel()


def fit_fft(vals, N, d, rho=1.0):
    """vals: complex array of shape (N*N,) on the torus grid (index k1*N + k2) -> C[a1, a2] for a1 + a2 <= d and the
    l1 norm of the coefficients of total degree in (d, N) as a truncation-error proxy"""
    A = np.fft.fft2(vals.reshape(N, N)) / (N * N)
    C = np.zeros((d + 1, d + 1), dtype=complex)
    tail = 0.0
    for a1 in range(N):
        for a2 in range(N):
            c = A[a1, a2] / rho ** (a1 + a2)
            if a1 + a2 <= d:
                C[a1, a2] = c
            elif a1 + a2 < N:
                tail += abs(c)
    return C, tail


def track_box(fs, key, X0, u0, bx, zs1, zs2, nsteps=4):
    """continue the solutions X0 (5 scalars) and the u-root u0 from z = 0 to every point (zs1, zs2) along
    straight rays; returns X (5 arrays), u (array), ok mask"""
    K = zs1.shape[0]
    X = [np.full(K, x, dtype=complex) for x in X0]
    u = np.full(K, u0, dtype=complex)
    ok = np.ones(K, dtype=bool)
    for k in range(1, nsteps + 1):
        s = k / nsteps
        m1, m2, m3 = PF.masses(bx, s * zs1, s * zs2)
        u = newton_u(fs, u, [m1, m2, m3])
        X, okk, _ = newton(fs, key, X, [m1, m2, m3, u])
        ok &= okk
    return X, u, ok
