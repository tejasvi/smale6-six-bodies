"""The collinear solutions in closed form and the determinant that vanishes where another solution crosses them."""
#!/usr/bin/env python3
import itertools
import json
import sys
from fractions import Fraction
import numpy as np


def f7_j7_batch(Z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = [Z[:, k] for k in range(7)]
    Ix2, mIx2 = 1j - x2, -1j - x2
    Ix3, mIx3 = 1j - x3, -1j - x3
    x23 = x2 - x3
    L02 = Ix2 * (1j - W2); L12 = mIx2 * (-1j - W2)
    L03 = Ix3 * (1j - W3); L13 = mIx3 * (-1j - W3)
    L23 = x23 * (W2 - W3)
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23
    A = W2 - W3 - x2 + x3
    iB = 1j * (x3 * W2 - x2 * W3)
    d0 = 0.5 * (A - iB); d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    S = a + d - e - 1.0
    adme = a * d - e
    n = Z.shape[0]
    F = np.stack([v02_2 * L02 + 4.0, v12_2 * L12 + 4.0, v03_2 * L03 + 4.0, v13_2 * L13 + 4.0,
                  v23_2 * L23 + 4.0, d1 * (a - c) - d0 * (b - d), iB * adme - N * S], axis=1)
    dd02, dd03 = 0.5 * (1.0 - 1j * x3), 0.5 * (1j * x2 - 1.0)
    dd12, dd13 = 0.5 * (1.0 + 1j * x3), 0.5 * (-1.0 - 1j * x2)
    dd102, dd103 = 1j * x3, -1j * x2
    dN2, dN3 = dd12 * a - dd02 * b, dd13 * a - dd03 * b
    J = np.zeros((n, 7, 7), dtype=np.complex128)
    J[:, 0, 0] = -v02_2 * Ix2; J[:, 0, 2] = 2.0 * v02 * L02
    J[:, 1, 0] = -v12_2 * mIx2; J[:, 1, 3] = 2.0 * v12 * L12
    J[:, 2, 1] = -v03_2 * Ix3; J[:, 2, 4] = 2.0 * v03 * L03
    J[:, 3, 1] = -v13_2 * mIx3; J[:, 3, 5] = 2.0 * v13 * L13
    j40 = v23_2 * x23
    J[:, 4, 0] = j40; J[:, 4, 1] = -j40; J[:, 4, 6] = 2.0 * v23 * L23
    J[:, 5, 0] = dd12 * (a - c) - dd02 * (b - d)
    J[:, 5, 1] = dd13 * (a - c) - dd03 * (b - d)
    J[:, 5, 2] = d1 * 3.0 * v02_2; J[:, 5, 3] = -d0 * 3.0 * v12_2
    J[:, 5, 4] = -d1 * 3.0 * v03_2; J[:, 5, 5] = d0 * 3.0 * v13_2
    J[:, 6, 0] = dd102 * adme - dN2 * S
    J[:, 6, 1] = dd103 * adme - dN3 * S
    J[:, 6, 2] = (iB * d - d1 * S - N) * 3.0 * v02_2
    J[:, 6, 3] = (d0 * S) * 3.0 * v12_2
    J[:, 6, 5] = (iB * a - N) * 3.0 * v13_2
    J[:, 6, 6] = (N - iB) * 3.0 * v23_2
    return F, J


def col_root(eps, x2, x3):
    e02, e12, e03, e13, e23 = eps
    return np.array([x2, x3, e02 * 2j / (1j - x2), e12 * 2j / (-1j - x2), e03 * 2j / (1j - x3),
                     e13 * 2j / (-1j - x3), e23 * 2j / (x2 - x3)], dtype=np.complex128)


def rk_root(eps, x2, x3):
    e0, e1, e2 = eps
    s2, s3 = 2.0 / np.sqrt(1.0 + x2 * x2), 2.0 / np.sqrt(1.0 + x3 * x3)
    return np.array([-x2, -x3, e0 * s2, e0 * s2, e1 * s3, e1 * s3, e2 * 2.0 / (x3 - x2)], dtype=np.complex128)


def detM_col(eps, x2, x3):
    z = col_root(eps, x2, x3)[None, :]
    F, J = f7_j7_batch(z, x2, x3)
    M = J[0, 5:7, 0:2]
    return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0], float(np.max(np.abs(F)))


def detJ_rk(eps, x2, x3):
    z = rk_root(eps, x2, x3)[None, :]
    F, J = f7_j7_batch(z, x2, x3)
    return np.linalg.det(J[0]), float(np.max(np.abs(F)))


def newton2(fun, x, y, iters=40):
    for _ in range(iters):
        f0 = fun(x, y)
        h = 1e-7
        fx = (fun(x + h, y) - f0) / h
        fy = (fun(x, y + h) - f0) / h
        A = np.array([[fx.real, fy.real], [fx.imag, fy.imag]])
        r = np.array([f0.real, f0.imag])
        try:
            dx = np.linalg.solve(A, r)
        except np.linalg.LinAlgError:
            return None
        x, y = x - dx[0], y - dx[1]
        if abs(dx[0]) + abs(dx[1]) < 1e-14:
            break
    return x, y, abs(fun(x, y))


def main():
    x2lo, x2hi, x3lo, x3hi = [float(Fraction(s)) for s in sys.argv[1:5]]
    N, mg, out = int(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
    xs = np.linspace(x2lo - mg, x2hi + mg, N)
    ys = np.linspace(x3lo - mg, x3hi + mg, N)
    res = dict(box=[x2lo, x2hi, x3lo, x3hi], N=N, margin=mg, col=[], rk=[])
    for eps in itertools.product([1, -1], repeat=5):
        D = np.array([[detM_col(eps, x, y)[0] for x in xs] for y in ys])  # D[j, i]
        cands = []
        for j in range(N - 1):
            for i in range(N - 1):
                sq = D[j:j + 2, i:i + 2]
                if (sq.real.min() <= 0 <= sq.real.max()) and (sq.imag.min() <= 0 <= sq.imag.max()):
                    cands.append((xs[i] + 0.5 * (xs[1] - xs[0]), ys[j] + 0.5 * (ys[1] - ys[0])))
        zeros = []
        for (cx, cy) in cands:
            r = newton2(lambda a, b: detM_col(eps, a, b)[0], cx, cy)
            if r is None:
                continue
            zx, zy, fr = r
            if fr < 1e-9 and all(abs(zx - q[0]) + abs(zy - q[1]) > 1e-9 for q in zeros):
                zeros.append((zx, zy, fr))
        inside = [q for q in zeros if x2lo - mg <= q[0] <= x2hi + mg and x3lo - mg <= q[1] <= x3hi + mg]
        mn = np.unravel_index(int(np.argmin(np.abs(D))), D.shape)
        res["col"].append(dict(eps=list(eps), min_absdet=float(np.abs(D).min()), at=[float(xs[mn[1]]), float(ys[mn[0]])],
                               zeros=[[float(q[0]), float(q[1])] for q in inside]))
        if inside:
            print("COL eps", eps, "zeros", ["(%.9f, %.9f)" % (q[0], q[1]) for q in inside])
    for eps in itertools.product([1, -1], repeat=3):
        D = np.array([[detJ_rk(eps, x, y)[0] for x in xs] for y in ys])
        ph = np.angle(D[N // 2, N // 2])
        R = (D * np.exp(-1j * ph))
        imrel = float(np.max(np.abs(R.imag)) / (np.max(np.abs(R.real)) + 1e-300))
        sgn = np.sign(R.real)
        crosses = bool(sgn.min() < 0 < sgn.max())
        rows = ["".join("+" if s > 0 else "-" for s in sgn[j]) for j in range(N - 1, -1, -N // 8 if N >= 8 else -1)]
        res["rk"].append(dict(eps=list(eps), crosses=crosses, imrel=imrel, min_absdet=float(np.abs(D).min()),
                              sign_rows_top_first=rows))
        if crosses:
            print("RK eps", eps, "det changes sign in box; imrel %.1e" % imrel)
            for r in rows:
                print("   ", r)
    json.dump(res, open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
