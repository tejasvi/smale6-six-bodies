from flint import ctx
import numpy as np
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
ctx.dps = 40
def f7_j7_np(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2, mIx2 = (1j - x2, -1j - x2)
    Ix3, mIx3 = (1j - x3, -1j - x3)
    x23 = x2 - x3
    L02 = Ix2 * (1j - W2)
    L12 = mIx2 * (-1j - W2)
    L03 = Ix3 * (1j - W3)
    L13 = mIx3 * (-1j - W3)
    L23 = x23 * (W2 - W3)
    v02_2, v12_2, v03_2, v13_2, v23_2 = (v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23)
    a, b, c, d, e = (v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23)
    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    iB = 1j * B
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    S = a + d - e - 1.0
    adme = a * d - e
    F = np.array([v02_2 * L02 + 4.0, v12_2 * L12 + 4.0, v03_2 * L03 + 4.0, v13_2 * L13 + 4.0, v23_2 * L23 + 4.0, d1 * (a - c) - d0 * (b - d), iB * adme - N * S], dtype=np.complex128)
    dd02, dd03 = (0.5 * (1.0 - 1j * x3), 0.5 * (1j * x2 - 1.0))
    dd12, dd13 = (0.5 * (1.0 + 1j * x3), 0.5 * (-1.0 - 1j * x2))
    dd102, dd103 = (1j * x3, -1j * x2)
    dN2, dN3 = (dd12 * a - dd02 * b, dd13 * a - dd03 * b)
    J = np.zeros((7, 7), dtype=np.complex128)
    J[0, 0] = -v02_2 * Ix2
    J[0, 2] = 2.0 * v02 * L02
    J[1, 0] = -v12_2 * mIx2
    J[1, 3] = 2.0 * v12 * L12
    J[2, 1] = -v03_2 * Ix3
    J[2, 4] = 2.0 * v03 * L03
    J[3, 1] = -v13_2 * mIx3
    J[3, 5] = 2.0 * v13 * L13
    j40 = v23_2 * x23
    J[4, 0] = j40
    J[4, 1] = -j40
    J[4, 6] = 2.0 * v23 * L23
    J[5, 0] = dd12 * (a - c) - dd02 * (b - d)
    J[5, 1] = dd13 * (a - c) - dd03 * (b - d)
    J[5, 2] = d1 * 3.0 * v02_2
    J[5, 3] = -d0 * 3.0 * v12_2
    J[5, 4] = -d1 * 3.0 * v03_2
    J[5, 5] = d0 * 3.0 * v13_2
    J[6, 0] = dd102 * adme - dN2 * S
    J[6, 1] = dd103 * adme - dN3 * S
    J[6, 2] = (iB * d - d1 * S - N) * 3.0 * v02_2
    J[6, 3] = d0 * S * 3.0 * v12_2
    J[6, 5] = (iB * a - N) * 3.0 * v13_2
    J[6, 6] = (N - iB) * 3.0 * v23_2
    return (F, J)
