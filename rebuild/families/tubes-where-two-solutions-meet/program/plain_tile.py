"""plain_tile.py: the equations, their series on a small rectangle, Newton steps, and the floating point part of a tile, in plain Python"""
import math
from plain_matrices import inverse, product, solve, times


def pairs(M):
    return [[(z.real, z.imag) for z in r] for r in M]


def vec(v):
    return [(z.real, z.imag) for z in v]


def cx(v):
    return [complex(*z) for z in v]


def values(z, x2, x3):
    """the seven equations and their matrix of derivatives at one point"""
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2, mIx2 = 1j - x2, -1j - x2
    Ix3, mIx3 = 1j - x3, -1j - x3
    x23 = x2 - x3
    L02 = Ix2 * (1j - W2)
    L12 = mIx2 * (-1j - W2)
    L03 = Ix3 * (1j - W3)
    L13 = mIx3 * (-1j - W3)
    L23 = x23 * (W2 - W3)
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23
    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    iB = 1j * B
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    S = a + d - e - 1.0
    adme = a * d - e
    F = [v02_2 * L02 + 4.0, v12_2 * L12 + 4.0, v03_2 * L03 + 4.0, v13_2 * L13 + 4.0, v23_2 * L23 + 4.0,
         d1 * (a - c) - d0 * (b - d), iB * adme - N * S]
    dd02, dd03 = 0.5 * (1.0 - 1j * x3), 0.5 * (1j * x2 - 1.0)
    dd12, dd13 = 0.5 * (1.0 + 1j * x3), 0.5 * (-1.0 - 1j * x2)
    dd102, dd103 = 1j * x3, -1j * x2
    dN2, dN3 = dd12 * a - dd02 * b, dd13 * a - dd03 * b
    J = [[0j] * 7 for _ in range(7)]
    J[0][0] = -v02_2 * Ix2
    J[0][2] = 2.0 * v02 * L02
    J[1][0] = -v12_2 * mIx2
    J[1][3] = 2.0 * v12 * L12
    J[2][1] = -v03_2 * Ix3
    J[2][4] = 2.0 * v03 * L03
    J[3][1] = -v13_2 * mIx3
    J[3][5] = 2.0 * v13 * L13
    j40 = v23_2 * x23
    J[4][0] = j40
    J[4][1] = -j40
    J[4][6] = 2.0 * v23 * L23
    J[5][0] = dd12 * (a - c) - dd02 * (b - d)
    J[5][1] = dd13 * (a - c) - dd03 * (b - d)
    J[5][2] = d1 * 3.0 * v02_2
    J[5][3] = -d0 * 3.0 * v12_2
    J[5][4] = -d1 * 3.0 * v03_2
    J[5][5] = d0 * 3.0 * v13_2
    J[6][0] = dd102 * adme - dN2 * S
    J[6][1] = dd103 * adme - dN3 * S
    J[6][2] = (iB * d - d1 * S - N) * 3.0 * v02_2
    J[6][3] = d0 * S * 3.0 * v12_2
    J[6][5] = (iB * a - N) * 3.0 * v13_2
    J[6][6] = (N - iB) * 3.0 * v23_2
    return F, J


class S(list):
    """a truncated series in the two parameters: the coefficients in a fixed order"""
    def __add__(s, o):
        return S([p + q for p, q in zip(s, o)])

    def __sub__(s, o):
        return S([p - q for p, q in zip(s, o)])

    def __neg__(s):
        return S([-p for p in s])

    def __rmul__(s, k):
        return S([k * p for p in s])

    def __mul__(s, o):
        if len(s) == 3:
            return S([s[0] * o[0], s[0] * o[1] + s[1] * o[0], s[0] * o[2] + s[2] * o[0]])
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 = s
        b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 = o
        return S([a0 * b0, a0 * b1 + a1 * b0, a0 * b2 + a2 * b0, a0 * b3 + a1 * b1 + a3 * b0, a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0,
                  a0 * b5 + a2 * b2 + a5 * b0, a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0,
                  a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0,
                  a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0, a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0])


def unit(k, n):
    return S([complex(k)] + [0j] * (n - 1))


def series(z, x2, x3):
    """the seven equations as series of degree 3"""
    W2, W3, v02, v12, v03, v13, v23 = z
    I, mI, FOUR, ONE = unit(1j, 10), unit(-1j, 10), unit(4.0, 10), unit(1.0, 10)
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23
    F0 = v02_2 * ((I - x2) * (I - W2)) + FOUR
    F1 = v12_2 * ((mI - x2) * (mI - W2)) + FOUR
    F2 = v03_2 * ((I - x3) * (I - W3)) + FOUR
    F3 = v13_2 * ((mI - x3) * (mI - W3)) + FOUR
    F4 = v23_2 * ((x2 - x3) * (W2 - W3)) + FOUR
    A = W2 - W3 - x2 + x3
    iB = 1j * (x3 * W2 - x2 * W3)
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    F5 = d1 * (a - c) - d0 * (b - d)
    F6 = iB * (a * d - e) - N * (a + d - e - ONE)
    return F0, F1, F2, F3, F4, F5, F6


def slopes(z, x2, x3):
    """the linear terms of the matrix of derivatives"""
    W2, W3, v02, v12, v03, v13, v23 = [S(r[:3]) for r in z]
    x2, x3 = S(x2[:3]), S(x3[:3])
    I, mI, O = unit(1j, 3), unit(-1j, 3), unit(1.0, 3)
    Ix2, mIx2, Ix3, mIx3, x23 = I - x2, mI - x2, I - x3, mI - x3, x2 - x3
    L02, L12, L03, L13, L23 = Ix2 * (I - W2), mIx2 * (mI - W2), Ix3 * (I - W3), mIx3 * (mI - W3), x23 * (W2 - W3)
    v02_2, v12_2, v03_2, v13_2, v23_2 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v02_2 * v02, v12_2 * v12, v03_2 * v03, v13_2 * v13, v23_2 * v23
    A = W2 - W3 - x2 + x3
    iB = 1j * (x3 * W2 - x2 * W3)
    d0 = 0.5 * (A - iB)
    d1 = 0.5 * (A + iB)
    N = d1 * a - d0 * b
    T = a + d - e - O
    adme = a * d - e
    dd12, dd02 = 0.5 * (O + 1j * x3), 0.5 * (O - 1j * x3)
    dd13, dd03 = 0.5 * (-O - 1j * x2), 0.5 * (-O + 1j * x2)
    dd102, dd103 = 1j * x3, -1j * x2
    dN2, dN3 = dd12 * a - dd02 * b, dd13 * a - dd03 * b
    t02, t12, t03, t13, t23 = 3 * v02_2, 3 * v12_2, 3 * v03_2, 3 * v13_2, 3 * v23_2
    j40 = v23_2 * x23
    J = {(0, 0): -(v02_2 * Ix2), (0, 2): (2 * v02) * L02, (1, 0): -(v12_2 * mIx2), (1, 3): (2 * v12) * L12,
         (2, 1): -(v03_2 * Ix3), (2, 4): (2 * v03) * L03, (3, 1): -(v13_2 * mIx3), (3, 5): (2 * v13) * L13,
         (4, 0): j40, (4, 1): -j40, (4, 6): (2 * v23) * L23,
         (5, 0): dd12 * (a - c) - dd02 * (b - d), (5, 1): dd13 * (a - c) - dd03 * (b - d),
         (5, 2): d1 * t02, (5, 3): -(d0 * t12), (5, 4): -(d1 * t03), (5, 5): d0 * t13,
         (6, 0): dd102 * adme - dN2 * T, (6, 1): dd103 * adme - dN3 * T, (6, 2): (iB * d - d1 * T - N) * t02,
         (6, 3): (d0 * T) * t12, (6, 5): (iB * a - N) * t13, (6, 6): (N - iB) * t23}
    return [[[J[i, j][m] if (i, j) in J else 0j for j in range(7)] for i in range(7)] for m in (1, 2)]


def newton(z, x2, x3, sky):
    """the root next to z, by the steps of the first program; None if it does not settle"""
    for _ in range(12):
        F, J = values(z, x2, x3)
        dz = cx(solve(pairs(J), vec(F), sky))
        z = [a - b for a, b in zip(z, dz)]
        if largest(dz) < 1e-13 * (1.0 + largest(z)):
            return z
    return None


def largest(v):
    return max(math.hypot(a.real, a.imag) for a in v)


def witness(z, x2c, x3c, hw2, hw3, sky):
    """centre curve and inverse with its linear terms, as numbers with 53 bits"""
    _, J = values(z, x2c, x3c)
    Y0 = inverse(pairs(J), sky)
    x2 = S([complex(x2c), complex(hw2)] + [0j] * 8)
    x3 = S([complex(x3c), 0j, complex(hw3)] + [0j] * 7)
    C = [S([a] + [0j] * 9) for a in z]
    for ks in ((1, 2), (3, 4, 5), (6, 7, 8, 9)):
        F = series(C, x2, x3)
        new = {k: times(Y0, vec([f[k] for f in F]), sky) for k in ks}
        for k in ks:
            for i in range(7):
                C[i][k] = complex(-new[k][i][0], -new[k][i][1])
    J1, J2 = slopes(C, x2, x3)
    Y = [Y0]
    for K in (J1, J2):
        P = product(Y0, pairs(K), sky)
        Y.append([[(-a, -b) for a, b in r] for r in product(P, Y0, sky)])
    return C, Y
