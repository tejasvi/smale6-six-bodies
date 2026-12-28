import lean_exact_check_v3 as LX
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
SC = LX.SC
fl = LX.fl
ce = LX.ce
def norm1(c):
    return abs(c[0]) + abs(c[1])
MONS5 = [(d - b, b) for d in range(6) for b in range(d + 1)]
IDX5 = {m: k for k, m in enumerate(MONS5)}
MUL55 = [[] for _ in range(21)]
MUL53 = [[] for _ in range(21)]
MUL33 = [[] for _ in range(21)]
MULLIN5 = [[] for _ in range(21)]
for i, (ai, bi) in enumerate(MONS5):
    for j, (aj, bj) in enumerate(MONS5):
        if ai + bi + aj + bj <= 5:
            k = IDX5[ai + aj, bi + bj]
            MUL55[k].append((i, j))
            if j < 10:
                MUL53[k].append((i, j))
            if i < 10 and j < 10:
                MUL33[k].append((i, j))
            if i < 3:
                MULLIN5[k].append((i, j))
def tm5_of_tm3(p):
    return (p[0] + [(0, 0)] * 11, p[1])
def tm5_rads(p):
    a = p[0]
    r1 = norm1(a[1]) + norm1(a[2])
    r2 = norm1(a[3]) + norm1(a[4]) + norm1(a[5])
    r3 = norm1(a[6]) + norm1(a[7]) + norm1(a[8]) + norm1(a[9])
    r4 = norm1(a[10]) + norm1(a[11]) + norm1(a[12]) + norm1(a[13]) + norm1(a[14])
    r5 = norm1(a[15]) + norm1(a[16]) + norm1(a[17]) + norm1(a[18]) + norm1(a[19]) + norm1(a[20])
    return (r1, r2, r3, r4, r5)
def tm5_absUb(p):
    r1, r2, r3, r4, r5 = tm5_rads(p)
    return norm1(p[0][0]) + r1 + r2 + r3 + r4 + r5 + p[1]
def tm5_add(p, q):
    pa, qa = (p[0], q[0])
    return ([(pa[k][0] + qa[k][0], pa[k][1] + qa[k][1]) for k in range(21)], p[1] + q[1])
def tm5_sub(p, q):
    pa, qa = (p[0], q[0])
    return ([(pa[k][0] - qa[k][0], pa[k][1] - qa[k][1]) for k in range(21)], p[1] + q[1])
def tm5_muli(p):
    return ([(-c[1], c[0]) for c in p[0]], p[1])
def tm5_half(p):
    return ([(fl(c[0], 2), fl(c[1], 2)) for c in p[0]], ce(p[1], 2) + 21)
def tm5_addC(p, c):
    a = list(p[0])
    a[0] = (a[0][0] + c[0], a[0][1] + c[1])
    return (a, p[1])
def tm5_mul33(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL33:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(pa[1]) + norm1(pa[2])
    r2p = norm1(pa[3]) + norm1(pa[4]) + norm1(pa[5])
    r3p = norm1(pa[6]) + norm1(pa[7]) + norm1(pa[8]) + norm1(pa[9])
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    err = r3p * r3q + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)
def tm5_mul53(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL53:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q = norm1(qa[1]) + norm1(qa[2])
    r2q = norm1(qa[3]) + norm1(qa[4]) + norm1(qa[5])
    r3q = norm1(qa[6]) + norm1(qa[7]) + norm1(qa[8]) + norm1(qa[9])
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q
    tail = r3p * r3q + r4p * (r2q + r3q) + r5p * (r1q + r2q + r3q)
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)
def tm5_mul(p, q):
    pa, qa = (p[0], q[0])
    cs = []
    for terms in MUL55:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = pa[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p, r2p, r3p, r4p, r5p = tm5_rads(p)
    r1q, r2q, r3q, r4q, r5q = tm5_rads(q)
    rap = norm1(pa[0]) + r1p + r2p + r3p + r4p + r5p
    raq = norm1(qa[0]) + r1q + r2q + r3q + r4q + r5q
    tail = r1p * r5q + r2p * (r4q + r5q) + r3p * (r3q + r4q + r5q) + r4p * (r2q + r3q + r4q + r5q) + r5p * (r1q + r2q + r3q + r4q + r5q)
    err = tail + rap * q[1] + raq * p[1] + p[1] * q[1]
    return (cs, ce(err, SC) + 42)
def tm5_mulLin(L, q):
    qa = q[0]
    cs = []
    for terms in MULLIN5:
        sr = 0
        si = 0
        for i, j in terms:
            xr, xi = L[i]
            yr, yi = qa[j]
            sr += xr * yr - xi * yi
            si += xr * yi + xi * yr
        cs.append((fl(sr, SC), fl(si, SC)))
    r1p = norm1(L[1]) + norm1(L[2])
    rap = norm1(L[0]) + r1p
    r5q = norm1(qa[15]) + norm1(qa[16]) + norm1(qa[17]) + norm1(qa[18]) + norm1(qa[19]) + norm1(qa[20])
    err = r1p * r5q + rap * q[1]
    return (cs, ce(err, SC) + 42)
def evalF7_Hyb(z_cub_i, x2_3, x3_3):
    W2, W3, v02, v12, v03, v13, v23 = z_cub_i
    f0 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v02, v02), LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x2_3), LX.tm3_subFromC(LX.C_I, W2))), LX.C_FOUR)
    f1 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v12, v12), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x2_3), LX.tm3_subFromC(LX.C_NEGI, W2))), LX.C_FOUR)
    f2 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v03, v03), LX.tm3_mul(LX.tm3_subFromC(LX.C_I, x3_3), LX.tm3_subFromC(LX.C_I, W3))), LX.C_FOUR)
    f3 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v13, v13), LX.tm3_mul(LX.tm3_subFromC(LX.C_NEGI, x3_3), LX.tm3_subFromC(LX.C_NEGI, W3))), LX.C_FOUR)
    f4 = LX.tm3_addC(LX.tm3_mul(LX.tm3_mul(v23, v23), LX.tm3_mul(LX.tm3_sub(x2_3, x3_3), LX.tm3_sub(W2, W3))), LX.C_FOUR)
    a = tm5_mul53(tm5_mul33(v02, v02), v02)
    b = tm5_mul53(tm5_mul33(v12, v12), v12)
    c = tm5_mul53(tm5_mul33(v03, v03), v03)
    d = tm5_mul53(tm5_mul33(v13, v13), v13)
    e = tm5_mul53(tm5_mul33(v23, v23), v23)
    A = tm5_of_tm3(LX.tm3_add(LX.tm3_sub(LX.tm3_sub(W2, W3), x2_3), x3_3))
    iB = tm5_muli(tm5_sub(tm5_mul33(x3_3, W2), tm5_mul33(x2_3, W3)))
    d0 = tm5_half(tm5_sub(A, iB))
    d1 = tm5_half(tm5_add(A, iB))
    N = tm5_sub(tm5_mul(d1, a), tm5_mul(d0, b))
    f5 = tm5_sub(tm5_mul(d1, tm5_sub(a, c)), tm5_mul(d0, tm5_sub(b, d)))
    f6 = tm5_sub(tm5_mul(iB, tm5_sub(tm5_mul(a, d), e)), tm5_mul(N, tm5_addC(tm5_sub(tm5_add(a, d), e), (-SC, 0))))
    return (f0, f1, f2, f3, f4, f5, f6)
def rowDotF_Hyb(r, f0, f1, f2, f3, f4, f5, f6):
    s3 = LX.tm3_add(LX.tm3_add(LX.tm3_mulLin(r[0], f0), LX.tm3_mulLin(r[1], f1)), LX.tm3_add(LX.tm3_add(LX.tm3_mulLin(r[2], f2), LX.tm3_mulLin(r[3], f3)), LX.tm3_mulLin(r[4], f4)))
    s5 = tm5_add(tm5_of_tm3(s3), tm5_add(tm5_mulLin(r[5], f5), tm5_mulLin(r[6], f6)))
    return tm5_absUb(s5)
