SC = 1 << 80
def fl(a: int, b: int) -> int:
    return a // b
def ce(a: int, b: int) -> int:
    return -(-a // b)
C_ZERO = (0, 0)
C_I = (0, SC)
C_NEGI = (0, -SC)
C_ONE = (SC, 0)
C_M1 = (-SC, 0)
C_FOUR = (4 * SC, 0)
def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])
def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])
def c_neg(a):
    return (-a[0], -a[1])
def c_conj(a):
    return (a[0], -a[1])
def c_muli(a):
    return (-a[1], a[0])
def c_sc(k, a):
    return (k * a[0], k * a[1])
def c_n1(a):
    return abs(a[0]) + abs(a[1])
def c_half(a):
    return (a[0] // 2, a[1] // 2)
def tm2_varU(c, hw):
    return ([(c, 0), (hw, 0), C_ZERO, C_ZERO, C_ZERO, C_ZERO], 0)
def tm2_varV(c, hw):
    return ([(c, 0), C_ZERO, (hw, 0), C_ZERO, C_ZERO, C_ZERO], 0)
def tm2_rad1(p):
    return c_n1(p[0][1]) + c_n1(p[0][2])
def tm2_rad2(p):
    return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])
def tm2_absUb(p):
    return c_n1(p[0][0]) + tm2_rad1(p) + tm2_rad2(p) + p[1]
def tm2_absLb(p):
    return max(abs(p[0][0][0]), abs(p[0][0][1])) - (tm2_rad1(p) + tm2_rad2(p) + p[1])
def tm2_encRe(p):
    a = p[0]
    r = sum((abs(a[k][0]) for k in range(1, 6))) + p[1]
    return (a[0][0] - r, a[0][0] + r)
def tm2_encIm(p):
    a = p[0]
    r = sum((abs(a[k][1]) for k in range(1, 6))) + p[1]
    return (a[0][1] - r, a[0][1] + r)
def tm2_add(p, q):
    return ([c_add(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])
def tm2_sub(p, q):
    return ([c_sub(p[0][k], q[0][k]) for k in range(6)], p[1] + q[1])
def tm2_neg(p):
    return ([c_neg(p[0][k]) for k in range(6)], p[1])
def tm2_conj(p):
    return ([c_conj(p[0][k]) for k in range(6)], p[1])
def tm2_muli(p):
    return ([c_muli(p[0][k]) for k in range(6)], p[1])
def tm2_sc(k, p):
    return ([c_sc(k, p[0][i]) for i in range(6)], abs(k) * p[1])
def tm2_half(p):
    return ([c_half(p[0][k]) for k in range(6)], ce(p[1], 2) + 6)
def tm2_addC(p, c):
    a = list(p[0])
    a[0] = c_add(a[0], c)
    return (a, p[1])
def tm2_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(6)]
    a[0] = c_sub(c, p[0][0])
    return (a, p[1])
def tm2_mul(p, q):
    pa, pe = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]), mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]), mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]), mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    r1p = tm2_rad1(p)
    r2p = tm2_rad2(p)
    r1q = tm2_rad1(q)
    r2q = tm2_rad2(q)
    rap = c_n1(pa[0]) + r1p + r2p
    raq = c_n1(qa[0]) + r1q + r2q
    err = r1p * r2q + r2p * (r1q + r2q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)
def tm2_mulLin(p, q):
    pa0, pa1, pa2 = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]), mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm2_rad2(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5], ce(err, SC) + 12)
def tm3_varU(c, hw):
    return ([(c, 0), (hw, 0)] + [C_ZERO] * 8, 0)
def tm3_varV(c, hw):
    return ([(c, 0), C_ZERO, (hw, 0)] + [C_ZERO] * 7, 0)
def tm3_rad1(p):
    return c_n1(p[0][1]) + c_n1(p[0][2])
def tm3_rad2(p):
    return c_n1(p[0][3]) + c_n1(p[0][4]) + c_n1(p[0][5])
def tm3_rad3(p):
    return c_n1(p[0][6]) + c_n1(p[0][7]) + c_n1(p[0][8]) + c_n1(p[0][9])
def tm3_absUb(p):
    return c_n1(p[0][0]) + tm3_rad1(p) + tm3_rad2(p) + tm3_rad3(p) + p[1]
def tm3_toTM2(p, extra=0):
    return (p[0][:6], tm3_rad3(p) + p[1] + extra)
def tm3_add(p, q):
    return ([c_add(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])
def tm3_sub(p, q):
    return ([c_sub(p[0][k], q[0][k]) for k in range(10)], p[1] + q[1])
def tm3_neg(p):
    return ([c_neg(p[0][k]) for k in range(10)], p[1])
def tm3_addC(p, c):
    a = list(p[0])
    a[0] = c_add(a[0], c)
    return (a, p[1])
def tm3_subFromC(c, p):
    a = [c_neg(p[0][k]) for k in range(10)]
    a[0] = c_sub(c, p[0][0])
    return (a, p[1])
def tm3_mul(p, q):
    pa, pe = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa[0], qa[0]), mI(pa[0], qa[0]))
    c1 = mk(mR(pa[0], qa[1]) + mR(pa[1], qa[0]), mI(pa[0], qa[1]) + mI(pa[1], qa[0]))
    c2 = mk(mR(pa[0], qa[2]) + mR(pa[2], qa[0]), mI(pa[0], qa[2]) + mI(pa[2], qa[0]))
    c3 = mk(mR(pa[0], qa[3]) + mR(pa[3], qa[0]) + mR(pa[1], qa[1]), mI(pa[0], qa[3]) + mI(pa[3], qa[0]) + mI(pa[1], qa[1]))
    c4 = mk(mR(pa[0], qa[4]) + mR(pa[4], qa[0]) + mR(pa[1], qa[2]) + mR(pa[2], qa[1]), mI(pa[0], qa[4]) + mI(pa[4], qa[0]) + mI(pa[1], qa[2]) + mI(pa[2], qa[1]))
    c5 = mk(mR(pa[0], qa[5]) + mR(pa[5], qa[0]) + mR(pa[2], qa[2]), mI(pa[0], qa[5]) + mI(pa[5], qa[0]) + mI(pa[2], qa[2]))
    c6 = mk(mR(pa[0], qa[6]) + mR(pa[6], qa[0]) + mR(pa[1], qa[3]) + mR(pa[3], qa[1]), mI(pa[0], qa[6]) + mI(pa[6], qa[0]) + mI(pa[1], qa[3]) + mI(pa[3], qa[1]))
    c7 = mk(mR(pa[0], qa[7]) + mR(pa[7], qa[0]) + mR(pa[1], qa[4]) + mR(pa[4], qa[1]) + mR(pa[2], qa[3]) + mR(pa[3], qa[2]), mI(pa[0], qa[7]) + mI(pa[7], qa[0]) + mI(pa[1], qa[4]) + mI(pa[4], qa[1]) + mI(pa[2], qa[3]) + mI(pa[3], qa[2]))
    c8 = mk(mR(pa[0], qa[8]) + mR(pa[8], qa[0]) + mR(pa[1], qa[5]) + mR(pa[5], qa[1]) + mR(pa[2], qa[4]) + mR(pa[4], qa[2]), mI(pa[0], qa[8]) + mI(pa[8], qa[0]) + mI(pa[1], qa[5]) + mI(pa[5], qa[1]) + mI(pa[2], qa[4]) + mI(pa[4], qa[2]))
    c9 = mk(mR(pa[0], qa[9]) + mR(pa[9], qa[0]) + mR(pa[2], qa[5]) + mR(pa[5], qa[2]), mI(pa[0], qa[9]) + mI(pa[9], qa[0]) + mI(pa[2], qa[5]) + mI(pa[5], qa[2]))
    r1p = tm3_rad1(p)
    r2p = tm3_rad2(p)
    r3p = tm3_rad3(p)
    r1q = tm3_rad1(q)
    r2q = tm3_rad2(q)
    r3q = tm3_rad3(q)
    rap = c_n1(pa[0]) + r1p + r2p + r3p
    raq = c_n1(qa[0]) + r1q + r2q + r3q
    err = r1p * r3q + r2p * (r2q + r3q) + r3p * (r1q + r2q + r3q) + rap * qe + raq * pe + pe * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)
def tm3_mulLin(p, q):
    pa0, pa1, pa2 = p
    qa, qe = q

    def mR(x, y):
        return x[0] * y[0] - x[1] * y[1]

    def mI(x, y):
        return x[0] * y[1] + x[1] * y[0]

    def mk(r, im):
        return (r >> 80, im >> 80)
    c0 = mk(mR(pa0, qa[0]), mI(pa0, qa[0]))
    c1 = mk(mR(pa0, qa[1]) + mR(pa1, qa[0]), mI(pa0, qa[1]) + mI(pa1, qa[0]))
    c2 = mk(mR(pa0, qa[2]) + mR(pa2, qa[0]), mI(pa0, qa[2]) + mI(pa2, qa[0]))
    c3 = mk(mR(pa0, qa[3]) + mR(pa1, qa[1]), mI(pa0, qa[3]) + mI(pa1, qa[1]))
    c4 = mk(mR(pa0, qa[4]) + mR(pa1, qa[2]) + mR(pa2, qa[1]), mI(pa0, qa[4]) + mI(pa1, qa[2]) + mI(pa2, qa[1]))
    c5 = mk(mR(pa0, qa[5]) + mR(pa2, qa[2]), mI(pa0, qa[5]) + mI(pa2, qa[2]))
    c6 = mk(mR(pa0, qa[6]) + mR(pa1, qa[3]), mI(pa0, qa[6]) + mI(pa1, qa[3]))
    c7 = mk(mR(pa0, qa[7]) + mR(pa1, qa[4]) + mR(pa2, qa[3]), mI(pa0, qa[7]) + mI(pa1, qa[4]) + mI(pa2, qa[3]))
    c8 = mk(mR(pa0, qa[8]) + mR(pa1, qa[5]) + mR(pa2, qa[4]), mI(pa0, qa[8]) + mI(pa1, qa[5]) + mI(pa2, qa[4]))
    c9 = mk(mR(pa0, qa[9]) + mR(pa2, qa[5]), mI(pa0, qa[9]) + mI(pa2, qa[5]))
    r1p = c_n1(pa1) + c_n1(pa2)
    rap = c_n1(pa0) + r1p
    err = r1p * tm3_rad3(q) + rap * qe
    return ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], ce(err, SC) + 20)
def evalJ7Sparse_TM2(z, x2, x3):
    W2, W3, v02, v12, v03, v13, v23 = z
    Ix2 = tm2_subFromC(C_I, x2)
    mIx2 = tm2_subFromC(C_NEGI, x2)
    Ix3 = tm2_subFromC(C_I, x3)
    mIx3 = tm2_subFromC(C_NEGI, x3)
    x23 = tm2_sub(x2, x3)
    L02 = tm2_mul(Ix2, tm2_subFromC(C_I, W2))
    L12 = tm2_mul(mIx2, tm2_subFromC(C_NEGI, W2))
    L03 = tm2_mul(Ix3, tm2_subFromC(C_I, W3))
    L13 = tm2_mul(mIx3, tm2_subFromC(C_NEGI, W3))
    L23 = tm2_mul(x23, tm2_sub(W2, W3))
    v02_2 = tm2_mul(v02, v02)
    v12_2 = tm2_mul(v12, v12)
    v03_2 = tm2_mul(v03, v03)
    v13_2 = tm2_mul(v13, v13)
    v23_2 = tm2_mul(v23, v23)
    a = tm2_mul(v02_2, v02)
    b = tm2_mul(v12_2, v12)
    c = tm2_mul(v03_2, v03)
    d = tm2_mul(v13_2, v13)
    e = tm2_mul(v23_2, v23)
    A = tm2_add(tm2_sub(tm2_sub(W2, W3), x2), x3)
    B = tm2_sub(tm2_mul(x3, W2), tm2_mul(x2, W3))
    iB = tm2_muli(B)
    d0 = tm2_half(tm2_sub(A, iB))
    d1 = tm2_half(tm2_add(A, iB))
    N = tm2_sub(tm2_mul(d1, a), tm2_mul(d0, b))
    S = tm2_addC(tm2_sub(tm2_add(a, d), e), C_M1)
    dd02 = tm2_half(tm2_subFromC(C_ONE, tm2_muli(x3)))
    dd03 = tm2_half(tm2_addC(tm2_muli(x2), C_M1))
    dd12 = tm2_half(tm2_addC(tm2_muli(x3), C_ONE))
    dd13 = tm2_half(tm2_subFromC(C_M1, tm2_muli(x2)))
    dd102 = tm2_muli(x3)
    dd103 = tm2_neg(tm2_muli(x2))
    dN2 = tm2_sub(tm2_mul(dd12, a), tm2_mul(dd02, b))
    dN3 = tm2_sub(tm2_mul(dd13, a), tm2_mul(dd03, b))
    adme = tm2_sub(tm2_mul(a, d), e)
    t02 = tm2_sc(3, v02_2)
    t12 = tm2_sc(3, v12_2)
    t03 = tm2_sc(3, v03_2)
    t13 = tm2_sc(3, v13_2)
    t23 = tm2_sc(3, v23_2)
    j40 = tm2_mul(v23_2, x23)
    return {(0, 0): tm2_neg(tm2_mul(v02_2, Ix2)), (0, 2): tm2_mul(tm2_sc(2, v02), L02), (1, 0): tm2_neg(tm2_mul(v12_2, mIx2)), (1, 3): tm2_mul(tm2_sc(2, v12), L12), (2, 1): tm2_neg(tm2_mul(v03_2, Ix3)), (2, 4): tm2_mul(tm2_sc(2, v03), L03), (3, 1): tm2_neg(tm2_mul(v13_2, mIx3)), (3, 5): tm2_mul(tm2_sc(2, v13), L13), (4, 0): j40, (4, 1): tm2_neg(j40), (4, 6): tm2_mul(tm2_sc(2, v23), L23), (5, 0): tm2_sub(tm2_mul(dd12, tm2_sub(a, c)), tm2_mul(dd02, tm2_sub(b, d))), (5, 1): tm2_sub(tm2_mul(dd13, tm2_sub(a, c)), tm2_mul(dd03, tm2_sub(b, d))), (5, 2): tm2_mul(d1, t02), (5, 3): tm2_neg(tm2_mul(d0, t12)), (5, 4): tm2_neg(tm2_mul(d1, t03)), (5, 5): tm2_mul(d0, t13), (6, 0): tm2_sub(tm2_mul(dd102, adme), tm2_mul(dN2, S)), (6, 1): tm2_sub(tm2_mul(dd103, adme), tm2_mul(dN3, S)), (6, 2): tm2_mul(tm2_sub(tm2_sub(tm2_mul(iB, d), tm2_mul(d1, S)), N), t02), (6, 3): tm2_mul(tm2_mul(d0, S), t12), (6, 5): tm2_mul(tm2_mul(tm2_sub(tm2_mul(iB, a), N), t13) if False else tm2_sub(tm2_mul(iB, a), N), t13), (6, 6): tm2_mul(tm2_sub(N, iB), t23)}
COL_ROWS = {0: (0, 1, 4, 5, 6), 1: (2, 3, 4, 5, 6), 2: (0, 5, 6), 3: (1, 5, 6), 4: (2, 5), 5: (3, 5, 6), 6: (4, 6)}
