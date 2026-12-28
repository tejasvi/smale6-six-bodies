import numpy as np
import ck_t1x_v1 as X1
IJ = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; W3 = np.exp(2j * np.pi / 3); S3 = 3 ** .5


def wpos(R, Z):

    R01, R02, R03, R12, R13, R23 = R.T; b2, b3 = R02 + R01 - R12, R03 + R01 - R13; W = np.zeros_like(Z); W[:, :, 1] = R01[:, None]; W[:, :, 2] = b2[:, None] - R01[:, None] * Z[:, :, 2]; W[:, :, 3] = b3[:, None] - R01[:, None] * Z[:, :, 3]; return W


def hh_margin(E, S4, M4, mu, k):

    e = E * W3 ** k; er = e.real - np.abs(e.imag) / S3; r2 = np.cbrt(mu) ** 2; c = 2 * np.abs(e.imag)[:, None] / S3; m0 = (c * np.cbrt(1 + r2) / r2) ** .6; m5 = r2 * m0; S6 = S4[:, None] + (m0 + m5) * M4[:, None] + m0 * m5; M6 = M4[:, None] + m0 + m5
    return np.where(er[:, None] <= 0, 1.0, 1 - M6 * np.maximum(er, 0)[:, None] ** 3 / S6 ** 3)


def analyse(R, a, m):

    n = len(R); M4 = m.sum(1); S4 = sum(m[:, i] * m[:, j] for i, j in IJ); P = a / np.cbrt(M4)[:, None]; E = sum(m[:, i] * m[:, j] * P[:, k] for k, (i, j) in enumerate(IJ)); Z, err = X1.positions(R); W = wpos(R, Z); mu = m / M4[:, None]
    X = Z - (Z * mu[:, None, :]).sum(2)[:, :, None]; Y = (W - (W * mu[:, None, :]).sum(2)[:, :, None]) * np.cbrt(M4)[:, None, None] ** 2
    y = 1 / np.sqrt(X); tt = m[:, None, :] * y; A = np.einsum('nok,sk->nos', tt, X1.SG); q = len(X1.PR); cs = np.empty((n, 2, q)); muv = np.empty((n, 2, q)); B = np.empty((n, 2, q, 4), complex)
    for c, (i, j) in enumerate(X1.PR):
        r = A[:, :, i] / A[:, :, j]; cs[:, :, c] = np.abs(r.real) / np.abs(r); muv[:, :, c] = np.abs(r); mc = 1j * r; B[:, :, c, :] = (X1.SG[i][None, None, :] + 1j * mc[:, :, None] * X1.SG[j][None, None, :]) * tt / X
    hh = np.stack([np.stack([hh_margin(E, S4, M4, muv[:, o], k) for o in range(2)], axis=1) for k in range(3)], axis=1); hr = np.empty((n, 2, q)); res = np.empty((n, 2))
    for o in range(2):
        G = np.zeros((n, 9, 8), complex); G[:, 0, 3] = 1
        for k, (i, j) in enumerate(IJ):
            p3 = P[:, k] ** 3; p5 = 1.5 * P[:, k] ** 5; dz, dw = X[:, o, i] - X[:, o, j], Y[:, o, i] - Y[:, o, j]; al = p3 - p5 * dz * dw; bz = p5 * dz * dz; bw = p5 * dw * dw
            for u, v in ((i, j), (j, i)):
                mv = m[:, v]; G[:, 1 + u, u] -= mv * al; G[:, 1 + u, v] += mv * al; G[:, 1 + u, 4 + u] += mv * bz; G[:, 1 + u, 4 + v] -= mv * bz; G[:, 5 + u, 4 + u] -= mv * al; G[:, 5 + u, 4 + v] += mv * al; G[:, 5 + u, u] += mv * bw; G[:, 5 + u, v] -= mv * bw
        for u in range(4): G[:, 1 + u, u] += 1; G[:, 5 + u, 4 + u] += 1
        rh = np.zeros((n, 9, q), complex); rh[:, 5:, :] = np.transpose(B[:, o] / m[:, None, :], (0, 2, 1))
        sz = np.abs(X[:, o]).max(1); sw = np.abs(Y[:, o]).max(1); cl = np.concatenate([np.repeat(sz[:, None], 4, 1), np.repeat(sw[:, None], 4, 1)], axis=1); Gs = G * cl[:, None, :]; rs = np.abs(Gs).max(2) + 1e-300; Gs = Gs / rs[:, :, None]; rh = rh / rs[:, :, None]
        for t in range(n):
            x, _, rk, sv = np.linalg.lstsq(Gs[t], rh[t], rcond=1e-13); res[t, o] = np.abs(Gs[t] @ x - rh[t]).max() / (np.abs(rh[t]).max() + 1e-300); dz = (x[:4] * cl[t, :4, None]).T; b = B[t, o]; H = np.abs((b * dz).sum(1)); lam = -dz / X[t, o][None, :]; den = np.min(np.stack([np.abs(b * (dz + lam[:, [k]] * X[t, o][None, :])).sum(1) for k in range(4)], axis=1), axis=1); hr[t, o] = H / (den + 1e-300)
    return dict(cos=cs, mu=muv, hh=hh, hr=hr, res=res, err=err, E=E, S4=S4, M4=M4)
