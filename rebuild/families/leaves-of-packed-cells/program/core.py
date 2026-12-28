"""core.py: polynomial and inverse of many leaves at once.

A leaf follows one zero z(x2, x3) of the seven equations of a central configuration of four bodies over a box of parameters.
Out of the box and the zero at its centre come: a polynomial of order 3 for the zero over the box (7 x 10 complex coefficients)
and an approximate inverse of the derivative, linear in the box (7 x 7 x 3 complex numbers).
The sums and products are done part by part (real, imaginary) in one fixed order, so that they come out the same everywhere; the products of
matrices and the inverse go through the library of numpy, whose last digits depend on the processor setting (see README)."""
import numpy as np


class C:                      # complex numbers in two real arrays: no combined multiply-add can enter
    __slots__ = ('r', 'i')
    def __init__(s, r, i): s.r = r; s.i = i
    def __add__(s, o): return C(s.r + o.r, s.i + o.i)
    def __sub__(s, o): return C(s.r - o.r, s.i - o.i)
    def __neg__(s): return C(-s.r, -s.i)
    def __mul__(s, o): return C(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)
    def sc(s, f): return C(f * s.r, f * s.i)          # times a real number
    def mi(s): return C(-s.i, s.r)                    # times i
    def mni(s): return C(s.i, -s.r)                   # times -i


def rl(x): return C(x, np.zeros_like(x))


def f7_j7(z, x2, x3):
    """the seven equations and their derivative at a point; z: list of seven C, x2 x3 real arrays; J[(row, column)]"""
    W2, W3, v02, v12, v03, v13, v23 = z; o = np.ones_like(x2)
    Ix2, mIx2, Ix3, mIx3, x23 = C(-x2, o), C(-x2, -o), C(-x3, o), C(-x3, -o), rl(x2 - x3); I1, mI1 = C(0 * o, o), C(0 * o, -o)
    L02 = Ix2 * (I1 - W2); L12 = mIx2 * (mI1 - W2); L03 = Ix3 * (I1 - W3); L13 = mIx3 * (mI1 - W3); L23 = x23 * (W2 - W3)
    v022, v122, v032, v132, v232 = v02 * v02, v12 * v12, v03 * v03, v13 * v13, v23 * v23
    a, b, c, d, e = v022 * v02, v122 * v12, v032 * v03, v132 * v13, v232 * v23
    X2, X3 = rl(x2), rl(x3); A = W2 - W3 - X2 + X3; B = W2.sc(x3) - W3.sc(x2); iB = B.mi()
    d0 = (A - iB).sc(.5); d1 = (A + iB).sc(.5); N = d1 * a - d0 * b; one = rl(o); S = a + d - e - one; adme = a * d - e
    four = rl(4.0 * o); F = [v022 * L02 + four, v122 * L12 + four, v032 * L03 + four, v132 * L13 + four, v232 * L23 + four, d1 * (a - c) - d0 * (b - d), iB * adme - N * S]
    dd02, dd03 = C(.5 * o, .5 * -x3), C(.5 * -o, .5 * x2); dd12, dd13 = C(.5 * o, .5 * x3), C(.5 * -o, .5 * -x2)
    dd102, dd103 = C(0 * o, x3), C(0 * o, -x2); dN2, dN3 = dd12 * a - dd02 * b, dd13 * a - dd03 * b; J = {}
    J[0, 0] = -v022 * Ix2; J[0, 2] = v02.sc(2.) * L02; J[1, 0] = -v122 * mIx2; J[1, 3] = v12.sc(2.) * L12
    J[2, 1] = -v032 * Ix3; J[2, 4] = v03.sc(2.) * L03; J[3, 1] = -v132 * mIx3; J[3, 5] = v13.sc(2.) * L13
    j40 = v232 * x23; J[4, 0] = j40; J[4, 1] = -j40; J[4, 6] = v23.sc(2.) * L23
    J[5, 0] = dd12 * (a - c) - dd02 * (b - d); J[5, 1] = dd13 * (a - c) - dd03 * (b - d)
    J[5, 2] = d1.sc(3.) * v022; J[5, 3] = (-d0).sc(3.) * v122; J[5, 4] = (-d1).sc(3.) * v032; J[5, 5] = d0.sc(3.) * v132
    J[6, 0] = dd102 * adme - dN2 * S; J[6, 1] = dd103 * adme - dN3 * S
    J[6, 2] = (iB * d - d1 * S - N).sc(3.) * v022; J[6, 3] = (d0 * S).sc(3.) * v122
    J[6, 5] = (iB * a - N).sc(3.) * v132; J[6, 6] = (N - iB).sc(3.) * v232
    return F, J


def dense(J, B):
    M = np.zeros((B, 7, 7), dtype=np.complex128)
    for (r, c), v in J.items(): M[:, r, c].real = v.r; M[:, r, c].imag = v.i
    return M


P3 = {0: [(0, 0)], 1: [(0, 1), (1, 0)], 2: [(0, 2), (2, 0)], 3: [(0, 3), (1, 1), (3, 0)], 4: [(0, 4), (1, 2), (2, 1), (4, 0)], 5: [(0, 5), (2, 2), (5, 0)],
      6: [(0, 6), (1, 3), (3, 1), (6, 0)], 7: [(0, 7), (1, 4), (2, 3), (3, 2), (4, 1), (7, 0)], 8: [(0, 8), (1, 5), (2, 4), (4, 2), (5, 1), (8, 0)], 9: [(0, 9), (2, 5), (5, 2), (9, 0)]}


def tm(a, b, n):              # product of two polynomials, coefficients 0 .. n-1
    out = []
    for m in range(n):
        s = None
        for p, q in P3[m]:
            t = a[p] * b[q]; s = t if s is None else s + t
        out.append(s)
    return out


def ad(a, b): return [x + y for x, y in zip(a, b)]
def sb(a, b): return [x - y for x, y in zip(a, b)]


def F7_tm3(z, x2, x3, n):     # the seven equations on polynomials, coefficients 0 .. n-1
    W2, W3, v02, v12, v03, v13, v23 = [q[:n] for q in z]; x2, x3 = x2[:n], x3[:n]; o = np.ones_like(x2[0].r); O = 0 * o
    def con(re, im): return [C(re * o, im * o)] + [C(O, O)] * (n - 1)
    I, mI, FOUR, ONE = con(0., 1.), con(0., -1.), con(4., 0.), con(1., 0.); T = lambda p, q: tm(p, q, n)
    v022, v122, v032, v132, v232 = T(v02, v02), T(v12, v12), T(v03, v03), T(v13, v13), T(v23, v23)
    a, b, c, d, e = T(v022, v02), T(v122, v12), T(v032, v03), T(v132, v13), T(v232, v23)
    F0 = ad(T(v022, T(sb(I, x2), sb(I, W2))), FOUR); F1 = ad(T(v122, T(sb(mI, x2), sb(mI, W2))), FOUR)
    F2 = ad(T(v032, T(sb(I, x3), sb(I, W3))), FOUR); F3 = ad(T(v132, T(sb(mI, x3), sb(mI, W3))), FOUR)
    F4 = ad(T(v232, T(sb(x2, x3), sb(W2, W3))), FOUR)
    A = ad(sb(sb(W2, W3), x2), x3); iB = [q.mi() for q in sb(T(x3, W2), T(x2, W3))]
    d0 = [q.sc(.5) for q in sb(A, iB)]; d1 = [q.sc(.5) for q in ad(A, iB)]; N = sb(T(d1, a), T(d0, b))
    F5 = sb(T(d1, sb(a, c)), T(d0, sb(b, d))); F6 = sb(T(iB, sb(T(a, d), e)), T(N, sb(sb(ad(a, d), e), ONE)))
    return [F0, F1, F2, F3, F4, F5, F6]


def m1(p, q): return [p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[0] * q[2] + p[2] * q[0]]


def J_lin(z, x2, x3):         # the parts of the derivative that are linear in the box
    W2, W3, v02, v12, v03, v13, v23 = [q[:3] for q in z]; x2, x3 = x2[:3], x3[:3]; o = np.ones_like(x2[0].r); O = C(0 * o, 0 * o)
    I1, mI1, O1 = [C(0 * o, o), O, O], [C(0 * o, -o), O, O], [C(o, 0 * o), O, O]; ng = lambda p: [-q for q in p]; s_ = lambda p, f: [q.sc(f) for q in p]
    Ix2, mIx2, Ix3, mIx3, x23 = sb(I1, x2), sb(mI1, x2), sb(I1, x3), sb(mI1, x3), sb(x2, x3)
    L02 = m1(Ix2, sb(I1, W2)); L12 = m1(mIx2, sb(mI1, W2)); L03 = m1(Ix3, sb(I1, W3)); L13 = m1(mIx3, sb(mI1, W3)); L23 = m1(x23, sb(W2, W3))
    v022, v122, v032, v132, v232 = m1(v02, v02), m1(v12, v12), m1(v03, v03), m1(v13, v13), m1(v23, v23)
    a, b, c, d, e = m1(v022, v02), m1(v122, v12), m1(v032, v03), m1(v132, v13), m1(v232, v23)
    A = ad(sb(sb(W2, W3), x2), x3); iB = [q.mi() for q in sb(m1(x3, W2), m1(x2, W3))]; d0 = s_(sb(A, iB), .5); d1 = s_(ad(A, iB), .5)
    N = sb(m1(d1, a), m1(d0, b)); S = sb(sb(ad(a, d), e), O1); adme = sb(m1(a, d), e)
    ix3, ix2 = [q.mi() for q in x3], [q.mi() for q in x2]; mix2 = [q.mni() for q in x2]
    dd12, dd02, dd13, dd03 = s_(ad(O1, ix3), .5), s_(sb(O1, ix3), .5), s_(sb(ng(O1), ix2), .5), s_(ad(ng(O1), ix2), .5)
    dN2 = sb(m1(dd12, a), m1(dd02, b)); dN3 = sb(m1(dd13, a), m1(dd03, b)); t02, t12, t03, t13, t23 = [s_(q, 3.) for q in (v022, v122, v032, v132, v232)]; j40 = m1(v232, x23)
    return {(0, 0): ng(m1(v022, Ix2)), (0, 2): m1(s_(v02, 2.), L02), (1, 0): ng(m1(v122, mIx2)), (1, 3): m1(s_(v12, 2.), L12), (2, 1): ng(m1(v032, Ix3)), (2, 4): m1(s_(v03, 2.), L03),
            (3, 1): ng(m1(v132, mIx3)), (3, 5): m1(s_(v13, 2.), L13), (4, 0): j40, (4, 1): ng(j40), (4, 6): m1(s_(v23, 2.), L23), (5, 0): sb(m1(dd12, sb(a, c)), m1(dd02, sb(b, d))),
            (5, 1): sb(m1(dd13, sb(a, c)), m1(dd03, sb(b, d))), (5, 2): m1(d1, t02), (5, 3): ng(m1(d0, t12)), (5, 4): ng(m1(d1, t03)), (5, 5): m1(d0, t13),
            (6, 0): sb(m1(ix3, adme), m1(dN2, S)), (6, 1): sb(m1(mix2, adme), m1(dN3, S)), (6, 2): m1(sb(sb(m1(iB, d), m1(d1, S)), N), t02), (6, 3): m1(m1(d0, S), t12),
            (6, 5): m1(sb(m1(iB, a), N), t13), (6, 6): m1(sb(N, iB), t23)}


def cv(m): return C(m.real.copy(), m.imag.copy())


def witness(zm, b, fix=None):
    """zm: (B, 7) complex, b: (B, 4) real (centre x2, half width, centre x3, half width). Gives z_cub (B, 7, 10), Y0, Y1, Y2 (B, 7, 7).
    fix(name, array): may change the numbers of one step in place before the next step uses them; names 0 (Y0), 1 .. 9 (coefficient m), 11, 12 (Y1, Y2)"""
    B = len(zm); x2c, hw2, x3c, hw3 = b[:, 0], b[:, 1], b[:, 2], b[:, 3]; z0 = [cv(zm[:, k]) for k in range(7)]
    Y0 = np.linalg.inv(dense(f7_j7(z0, x2c, x3c)[1], B)); O = C(np.zeros(B), np.zeros(B))
    if fix: fix(0, Y0)
    x2, x3 = [rl(x2c), rl(hw2)] + [O] * 8, [rl(x3c), O, rl(hw3)] + [O] * 7; z = [[q] + [O] * 9 for q in z0]; zc = np.zeros((B, 7, 10), dtype=np.complex128); zc[:, :, 0] = zm
    for n, ms in ((3, (1, 2)), (6, (3, 4, 5)), (10, (6, 7, 8, 9))):
        F = F7_tm3(z, x2, x3, n)
        for m in ms:
            v = np.empty((B, 7, 1), dtype=np.complex128)
            for k in range(7): v[:, k, 0].real = F[k][m].r; v[:, k, 0].imag = F[k][m].i
            r = -(Y0 @ v)[:, :, 0]
            if fix: fix(m, r)
            zc[:, :, m] = r
            for k in range(7): z[k][m] = cv(r[:, k])
    J = J_lin(z, x2, x3); Y = [Y0]
    for q in (1, 2):
        A = -(Y0 @ dense({k: v[q] for k, v in J.items()}, B) @ Y0)
        if fix: fix(10 + q, A)
        Y.append(A)
    return zc, Y[0], Y[1], Y[2]
