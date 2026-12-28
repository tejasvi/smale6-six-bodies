import numpy as np, itertools
SG = np.array([(1,) + s for s in itertools.product((1, -1), repeat=3)], float)
PR = [(i, j) for i in range(8) for j in range(i + 1, 8)]


def quad(a, b, c):

    d = np.sqrt(b * b - 4 * a * c); s = np.where((np.conj(b) * d).real >= 0, 1, -1); q = (b + s * d) / 2; return q / a, c / q


def positions(R):

    R01, R02, R03, R12, R13, R23 = R.T; b2, b3 = R02 + R01 - R12, R03 + R01 - R13; z2, z3 = quad(R01, b2, R02), quad(R01, b3, R03); E = np.empty((len(R), 4)); Z = np.zeros((len(R), 4, 4), complex); Z[:, :, 1] = 1
    for c, (i, j) in enumerate(((0, 0), (1, 1), (0, 1), (1, 0))):
        v = (z2[i] - z3[j]) * ((b2 - R01 * z2[i]) - (b3 - R01 * z3[j])); E[:, c] = np.abs(v - R23) / np.maximum(np.abs(R23), 1e-300); Z[:, c, 2] = z2[i]; Z[:, c, 3] = z3[j]
    p = np.maximum(E[:, 0], E[:, 1]) <= np.maximum(E[:, 2], E[:, 3]); k = np.where(p[:, None], np.array([[0, 1]]), np.array([[2, 3]])); a = np.arange(len(R))[:, None]; return Z[a, k], E[a, k]


def t1(R, m):

    Z, err = positions(R); mu = m / m.sum(1)[:, None]; X = Z - (Z * mu[:, None, :]).sum(2)[:, :, None]; y = 1 / np.sqrt(X); t = mu[:, None, :] * y; at = np.abs(t); mx = at.max(2); Q = mx / (at.sum(2) - mx); dom = ((Q - 1) / (Q + 1)).min(1)
    A = np.einsum('nok,sk->nos', t, SG); c = np.empty((len(R), 2, len(PR))); r = np.empty_like(c)
    for q, (i, j) in enumerate(PR): c[:, :, q] = np.abs((A[:, :, i] * np.conj(A[:, :, j])).real) / (np.abs(A[:, :, i]) * np.abs(A[:, :, j]) + 1e-300); r[:, :, q] = np.abs(A[:, :, i]) / (np.abs(A[:, :, j]) + 1e-300)
    f = c.reshape(len(R), -1); b = f.argmin(1); n = np.arange(len(R)); return dict(dom=dom, cosm=f[n, b], mu=r.reshape(len(R), -1)[n, b], pat=b % len(PR), ori=b // len(PR), err=err.max(1), X=X, cosall=c, muall=r)
