"""The charts of the sheet: geometry of a box, the leaf tests (mode number and up to eight multipliers), the choice of the side to halve, and the search:
a box is a leaf when one of the tests passes, otherwise it is halved."""
import math
import corner_b as gb
import corner as gc
import cusp as gmh
import models as tp
SCALE = tp.SCALE
BA_RE_I = -346346162749
BA_IM_I = 698189883638
U20_RE_B = -347822195726
U20_IM_B = 1854992853988
P20_RE_B = 677219518394
P20_IM_B = 147129114448
RHO20_IN = 16777216
U21_RE_B = -373691447968
U21_IM_B = 1764040785381
P21_RE_B = 730123497586
P21_IM_B = 130888659549
RHO21_IN = 16777216
P_ZERO = tp.P_ZERO
P_ONE = tp.P_ONE
P_TWO = tp.pScaleNat(2, P_ONE)
P_THREE = tp.pScaleNat(3, P_ONE)
P_SEVEN = tp.pScaleNat(7, P_ONE)
P_THIRD = tp.pAddRem(tp.pConst(SCALE // 3, 0), 1)
pAddT = gc.pAddT
pSubT = gc.pSubT
pMulT = gc.pMul
pSqT = gc.pSq
pPow3T = gc.pPow3
pPow5T = gc.pPow5
pNeg = tp.pNeg
pScaleNat = tp.pScaleNat
pInvQuadT = gc.pInvQuad
pDivQuadT = gc.pDivQuad
pRootQuadT = gc.pRootQuad
pMulW3 = tp.pMulW3
pMulW3Sq = tp.pMulW3Sq
pHi = tp.pHi
pLo = tp.pLo
pReLo = tp.pReLo
pReHi = tp.pReHi
pImLo = tp.pImLo
pImHi = tp.pImHi
pNz = tp.pNz
pRealPosFailConj = gb.pRealPosFailConj
pNotInSector = gc.pNotInSector
boxMid = gc.boxMid
boxRad = gc.boxRad
boxZ2TM2P = gc.boxZ2TM2P
minAbs1 = gc.minAbs1
maxAbs1 = gc.maxAbs1
boxOutDisk = gc.boxOutDisk
boxInDisk = gb.boxInDisk
boxInDiskAt = gb.boxInDiskAt
tdiv = gb.int_tdiv

def pBallL(rad: int):
    return tp.pAddRem(P_ZERO, rad)

def natMax0(x: int) -> int:
    return x if x > 0 else 0

def natPow(a: int, k: int) -> int:
    return a ** k
SC_POW = [SCALE ** k for k in range(40)]

def scPow(k: int) -> int:
    return SC_POW[k] if k < len(SC_POW) else SCALE ** k

def pDivPow2(x, k: int):
    c = SCALE // (1 << k)
    return pMulT(boxZ2TM2P(c, c, 0, 0), x)

def tmPow(x, k: int):
    if k == 0:
        return P_ONE
    if k == 1:
        return x
    acc = x
    for _ in range(k - 1):
        acc = pMulT(acc, x)
    return acc

def pPowDiff(a, b, da, n: int):
    acc = P_ZERO
    for j in range(n):
        term = pMulT(tmPow(a, j), tmPow(b, n - 1 - j))
        acc = pAddT(acc, term)
    return pMulT(da, acc)

def pi7OutDomain(wedge: int, lo0: int, lo1: int) -> bool:
    l0 = natMax0(lo0)
    l1 = natMax0(lo1)
    if wedge == 1:
        return l0 * 8 > SCALE or natPow(l0, 3) * l1 * 16 > scPow(4)
    if wedge == 2:
        return l0 * l1 * 8 > scPow(2) or natPow(l0, 3) * 16 > scPow(3)
    if wedge == 3:
        return l0 * l1 * 8 > scPow(2) or natPow(l0, 3) * natPow(l1, 2) * 16 > scPow(5)
    if wedge == 4:
        return l0 * l1 * 8 > scPow(2) or natPow(l0, 2) * l1 * 16 > scPow(3)
    return l0 * l1 * 8 > scPow(2) or l0 * 16 > SCALE

def boxInCorner01(hi0: int, lo1: int) -> bool:
    return natMax0(hi0) * 8 <= SCALE and natMax0(lo1) * 64 >= 63 * SCALE

def dConst(x):
    return (x, P_ZERO)

def dAdd(x, y):
    return (pAddT(x[0], y[0]), pAddT(x[1], y[1]))

def dSub(x, y):
    return (pSubT(x[0], y[0]), pSubT(x[1], y[1]))

def dNeg(x):
    return (pNeg(x[0]), pNeg(x[1]))

def dMul(a2, x, y):
    return (pMulT(x[0], y[0]), pAddT(pAddT(pMulT(x[0], y[1]), pMulT(x[1], y[0])), pMulT(a2, pMulT(x[1], y[1]))))
_JET_EXPS = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (1, 3), (0, 6)]

def jConst(x):
    r = [P_ZERO] * 14
    r[0] = x
    return r

def jVarU():
    r = [P_ZERO] * 14
    r[6] = P_ONE
    return r

def jVarW():
    r = [P_ZERO] * 14
    r[1] = P_ONE
    return r

def jAdd(a, b):
    return [pAddT(a[k], b[k]) for k in range(14)]

def jSub(a, b):
    return [pSubT(a[k], b[k]) for k in range(14)]

def jNeg(a):
    return [pNeg(a[k]) for k in range(14)]

def jScaleNat(n: int, a):
    return [pScaleNat(n, a[k]) for k in range(14)]

def isZeroTM2P(x) -> bool:
    return x.ok and pHi(x) == 0

def jAddTerm(uTM, wTM, acc, i: int, j: int, val):
    if isZeroTM2P(val):
        return
    if j >= 6:
        v1 = val if i == 0 else pMulT(val, tmPow(uTM, i))
        v2 = v1 if j == 6 else pMulT(v1, tmPow(wTM, j - 6))
        acc[13] = pAddT(acc[13], v2)
    elif i >= 1 and j >= 3:
        v1 = val if i == 1 else pMulT(val, tmPow(uTM, i - 1))
        v2 = v1 if j == 3 else pMulT(v1, tmPow(wTM, j - 3))
        acc[12] = pAddT(acc[12], v2)
    elif i >= 2 and j >= 2:
        v1 = val if i == 2 else pMulT(val, tmPow(uTM, i - 2))
        v2 = v1 if j == 2 else pMulT(v1, tmPow(wTM, j - 2))
        acc[11] = pAddT(acc[11], v2)
    elif i >= 2:
        v1 = val if i == 2 else pMulT(val, tmPow(uTM, i - 2))
        idx = 9 if j == 0 else 10
        acc[idx] = pAddT(acc[idx], v1)
    elif i == 1:
        idx = 6 if j == 0 else 7 if j == 1 else 8
        acc[idx] = pAddT(acc[idx], val)
    else:
        acc[j] = pAddT(acc[j], val)

def jMul(uTM, wTM, a, b):
    acc = [P_ZERO] * 14
    for ka, va in enumerate(a):
        if isZeroTM2P(va):
            continue
        ia, ja = _JET_EXPS[ka]
        for kb, vb in enumerate(b):
            if isZeroTM2P(vb):
                continue
            ib, jb = _JET_EXPS[kb]
            jAddTerm(uTM, wTM, acc, ia + ib, ja + jb, pMulT(va, vb))
    return acc

def evalEcleanJet(S, P, dQi, uTM, wTM):
    M = lambda a, b: jMul(uTM, wTM, a, b)
    one = jConst(P_ONE)
    ju = jVarU()
    jw = jVarW()
    jw2 = M(jw, jw)
    jw3 = M(jw2, jw)
    jw5 = M(jw3, jw2)
    S2 = pSqT(S)
    S3 = pMulT(S2, S)
    S4 = pSqT(S2)
    S5 = pMulT(S4, S)
    S6 = pMulT(S4, S2)
    S7 = pMulT(S6, S)
    P2t = pSqT(P)
    P3t = pMulT(P2t, P)
    P5t = pMulT(P3t, P2t)
    jS = jConst(S)
    jS2 = jConst(S2)
    jS3 = jConst(S3)
    jP2 = jConst(P2t)
    jP3 = jConst(P3t)
    jdQi = jConst(dQi)
    js32 = jSub(one, ju)
    js34 = M(js32, js32)
    js36 = M(js34, js32)
    js310 = M(js36, js34)
    ja2 = M(jP2, jw2)
    jc = M(jP3, jw3)
    jMs = jAdd(jS, jc)
    jMs2 = M(jMs, jMs)
    jMs3 = M(jMs2, jMs)
    jh12 = jSub(jS2, M(ja2, js34))
    jh13 = jSub(jMs2, ja2)
    jms = jAdd(jAdd(ja2, js32), one)
    jQi = jAdd(one, M(jw3, jdQi))
    jQi2 = M(jQi, jQi)
    jQi3 = M(jQi2, jQi)
    jQi5 = M(jQi3, jQi2)
    jD12 = jSub(jP2, one)
    jD12_2 = M(jD12, jD12)
    jD13 = jSub(M(jP2, jQi2), one)
    jD13_2 = M(jD13, jD13)
    jD23_0 = M(jdQi, jAdd(jQi, one))
    jD23i = M(jw3, jD23_0)
    jr23i = jAdd(jSub(M(M(ja2, js34), M(jAdd(js32, one), jw)), jS3), M(M(js34, jMs3), jQi))
    jr33i = M(M(jD12, jD13), jSub(M(M(js36, jMs2), M(jQi3, jD23i)), M(jMs, jS3)))
    jr3b = jNeg(M(jMs, M(jD12, jD13)))
    jr31s = M(M(jS2, M(jh12, jD13)), jSub(M(jMs, jD12), M(jP2, M(jQi3, jD23_0))))
    jr32s = M(M(jMs, jh13), M(jSub(M(jP2, M(jMs, jQi5)), jw3), M(jD12, jD23_0)))
    jS2Q12 = jAdd(M(M(jD13, jMs2), M(jh12, jr33i)), M(jS2, jAdd(jAdd(M(M(js36, M(jh13, M(jMs, jS))), M(jQi2, M(jD12_2, jD23i))), M(M(jh13, M(jMs, jS3)), M(jQi2, M(jD12_2, jD13)))), jAdd(jSub(M(M(jh13, jQi2), M(jr23i, jr3b)), M(jQi2, M(jr23i, jr32s))), M(js34, M(jD13, jSub(M(jr32s, jw3), M(M(jms, jMs2), M(jr3b, jw3)))))))))
    jS2Q13 = M(jS2, jAdd(jAdd(jAdd(M(M(js36, M(jh12, jD12)), jr33i), M(M(js310, M(jh12, jMs2)), M(jQi, M(jD12, M(jD13_2, jD23i))))), jAdd(jNeg(M(M(js34, M(jh12, M(jMs2, jS2))), M(jQi, M(jD12, jD13_2)))), jNeg(M(M(js36, jh12), M(jr23i, jr3b))))), jAdd(jAdd(jNeg(M(M(js34, M(jms, jS2)), M(jD12, jr33i))), M(jr23i, jr31s)), jAdd(jSub(M(M(js310, M(jms, jS2)), M(jD12, M(jr3b, jw3))), M(M(js36, jD12), M(jr31s, jw3))), M(M(js34, M(jS2, jh12)), M(jP2, M(jQi, M(jD13_2, jD23i))))))))
    jqS = jAdd(M(jAdd(jS2, js36), jMs2), jS2)
    jqD = jAdd(M(jMs, jAdd(jAdd(jScaleNat(3, jdQi), jScaleNat(3, M(jw3, M(jdQi, jdQi)))), M(M(jw3, jw3), M(M(jdQi, jdQi), jdQi)))), jSub(jP3, one))
    D12t = pSubT(P2t, P_ONE)
    D12_2t = pSqT(D12t)
    D12_3t = pMulT(D12_2t, D12t)
    p2 = pScaleNat(2, P_ONE)
    p4 = pScaleNat(4, P_ONE)
    jA0 = M(jConst(pMulT(S7, D12_2t)), M(ju, jSub(jScaleNat(2, one), ju)))
    jA2 = jAdd(jConst(pNeg(pMulT(P2t, pMulT(S5, D12_3t)))), M(ju, jConst(pScaleNat(2, pMulT(P2t, pMulT(S5, pMulT(D12_2t, pSubT(P2t, p2))))))))
    cS4m2S2p4 = pAddT(pSubT(S4, pScaleNat(2, S2)), p4)
    A3_in = pAddT(pAddT(pMulT(P5t, cS4m2S2p4), pMulT(P3t, pSubT(pNeg(pScaleNat(3, S6)), cS4m2S2p4))), pAddT(pMulT(P2t, pSubT(pMulT(dQi, pAddT(pSubT(pScaleNat(3, S5), pScaleNat(6, S3)), pScaleNat(12, S))), cS4m2S2p4)), pAddT(pMulT(dQi, pSubT(pAddT(pNeg(S7), pSubT(pScaleNat(6, S3), pScaleNat(3, S5))), pScaleNat(12, S))), pAddT(pSubT(p4, S4), pNeg(pScaleNat(2, S2))))))
    jA3 = jConst(pMulT(D12_2t, A3_in))
    A5_in = pAddT(pAddT(pMulT(P5t, pAddT(pSubT(S4, S2), p2)), pMulT(P3t, pSubT(pAddT(pScaleNat(2, S4), S2), p2))), pAddT(pMulT(P2t, pAddT(pMulT(dQi, pSubT(pScaleNat(6, S), pAddT(pScaleNat(2, S5), S3))), pSubT(pScaleNat(3, S2), p2))), pAddT(pMulT(dQi, pSubT(pAddT(S5, S3), pScaleNat(6, S))), pSubT(p2, S2))))
    jA5 = jConst(pMulT(P2t, pMulT(D12_2t, A5_in)))
    jB3 = jConst(pNeg(pScaleNat(8, pMulT(S2, D12_3t))))
    jB5 = jConst(pNeg(pScaleNat(4, pMulT(P2t, pMulT(S2, D12_3t)))))
    qS_mult = jAdd(jAdd(jA0, M(jA2, jw2)), jAdd(M(jA3, jw3), M(jA5, jw5)))
    qD_mult = jAdd(M(jB3, jw3), M(jB5, jw5))
    res = jSub(jSub(M(jS, jSub(jS2Q12, jS2Q13)), M(qS_mult, jqS)), M(qD_mult, jqD))
    return (res[11], res[12], res[13])

def evalQ12dw(S, S2, S3, S4, Ms, Ms2, s32, s34, s36, a2, c23, h12, h13, ms, P, Wi, dQi):
    Wi2 = pSqT(Wi)
    Wi3 = pMulT(Wi2, Wi)
    P2 = pSqT(P)
    P3 = pMulT(P2, P)
    Qi = pAddT(P_ONE, pMulT(Wi3, dQi))
    Qi2 = pSqT(Qi)
    Qi3 = pMulT(Qi2, Qi)
    Qi5 = pMulT(Qi3, Qi2)
    D12 = pSubT(P2, P_ONE)
    D13 = pSubT(pMulT(P2, Qi2), P_ONE)
    D12_2 = pSqT(D12)
    D23_0 = pMulT(dQi, pAddT(Qi, P_ONE))
    r3b = pNeg(pMulT(Ms, pMulT(D12, D13)))
    r32s = pMulT(pMulT(Ms, h13), pMulT(pSubT(pMulT(P2, pMulT(Ms, Qi5)), Wi3), pMulT(D12, D23_0)))
    r23_w = pAddT(pMulT(pMulT(P2, s34), pAddT(s32, P_ONE)), pMulT(s34, pAddT(pMulT(pMulT(P3, pAddT(pAddT(pScaleNat(3, S2), pScaleNat(3, pMulT(S, c23))), pSqT(c23))), Qi), pMulT(S3, dQi))))
    S5 = pMulT(S4, S)
    h13r3b_m_r32 = pSubT(pMulT(h13, r3b), r32s)
    Q12_d = pSubT(pNeg(pMulT(pMulT(Ms, S5), pMulT(D12_2, pMulT(D13, a2)))), pMulT(pMulT(S5, Qi2), h13r3b_m_r32))
    t2S = pAddT(pScaleNat(2, S), c23)
    Q12_w = pAddT(pAddT(pMulT(pMulT(D13, Ms2), pMulT(pMulT(h12, pMulT(D12, D13)), pMulT(pMulT(s36, Ms2), pMulT(Qi3, D23_0)))), pMulT(pMulT(Ms, S3), pMulT(pMulT(D12, D13), pSubT(pAddT(pMulT(pMulT(S2, D12), pMulT(P3, t2S)), pMulT(pMulT(S2, h13), pMulT(D12, D23_0))), pAddT(pMulT(pMulT(P3, t2S), pMulT(h12, D13)), pMulT(pMulT(S2, h12), pMulT(P2, D23_0))))))), pMulT(S2, pAddT(pAddT(pMulT(pMulT(s36, pMulT(h13, pMulT(Ms, S))), pMulT(Qi2, pMulT(D12_2, D23_0))), pMulT(pMulT(Qi2, r23_w), h13r3b_m_r32)), pMulT(pMulT(s34, D13), pSubT(r32s, pMulT(pMulT(ms, Ms2), r3b))))))
    return (Q12_d, Q12_w)

def evalRdiffDual(g, P, Wi, dQi, wop2):
    M = lambda a, b: dMul(g['a2'], a, b)
    P2 = pSqT(P)
    dS = dConst(g['S'])
    dS2 = dConst(g['S2'])
    dS3 = dConst(g['S3'])
    dS6 = dConst(pSqT(g['S3']))
    ds32 = dConst(g['s32'])
    ds34 = dConst(g['s34'])
    ds36 = dConst(g['s36'])
    ds310 = dConst(g['s310'])
    dP2 = dConst(P2)
    ddQi = dConst(dQi)
    dOne = dConst(P_ONE)
    da2 = (P_ZERO, P_ONE)
    dc = (P_ZERO, g['a'])
    dWi3 = (P_ZERO, wop2)
    dMs = dAdd(dS, dc)
    dMs2 = M(dMs, dMs)
    dMs3 = M(dMs2, dMs)
    dh12 = dSub(dS2, M(da2, ds34))
    dh13 = dSub(dMs2, da2)
    dms = dAdd(dAdd(da2, ds32), dOne)
    dQi = dAdd(dOne, M(dWi3, ddQi))
    dQi2 = M(dQi, dQi)
    dQi3 = M(dQi2, dQi)
    dQi5 = M(dQi3, dQi2)
    dD12 = dSub(dP2, dOne)
    dD12_2 = M(dD12, dD12)
    dD13 = dSub(M(dP2, dQi2), dOne)
    dD13_2 = M(dD13, dD13)
    dD23_0 = M(ddQi, dAdd(dQi, dOne))
    dD23i = M(dWi3, dD23_0)
    dr23i = dAdd(dSub(M(M(da2, ds34), M(dAdd(ds32, dOne), dConst(Wi))), dS3), M(M(ds34, dMs3), dQi))
    dr33i = M(M(dD12, dD13), dSub(M(M(ds36, dMs2), M(dQi3, dD23i)), M(dMs, dS3)))
    dr3b = dNeg(M(dMs, M(dD12, dD13)))
    dr31s = M(M(dS2, M(dh12, dD13)), dSub(M(dMs, dD12), M(dP2, M(dQi3, dD23_0))))
    dr32s = M(M(dMs, dh13), M(dSub(M(dP2, M(dMs, dQi5)), dWi3), M(dD12, dD23_0)))
    dS2Q12 = dAdd(M(M(dD13, dMs2), M(dh12, dr33i)), M(dS2, dAdd(dAdd(M(M(ds36, M(dh13, M(dMs, dS))), M(dQi2, M(dD12_2, dD23i))), M(M(dh13, M(dMs, dS3)), M(dQi2, M(dD12_2, dD13)))), dAdd(dSub(M(M(dh13, dQi2), M(dr23i, dr3b)), M(dQi2, M(dr23i, dr32s))), M(ds34, M(dD13, dSub(M(dr32s, dWi3), M(M(dms, dMs2), M(dr3b, dWi3)))))))))
    dS2Q13 = M(dS2, dAdd(dAdd(dAdd(M(M(ds36, M(dh12, dD12)), dr33i), M(M(ds310, M(dh12, dMs2)), M(dQi, M(dD12, M(dD13_2, dD23i))))), dAdd(dNeg(M(M(ds34, M(dh12, M(dMs2, dS2))), M(dQi, M(dD12, dD13_2)))), dNeg(M(M(ds36, dh12), M(dr23i, dr3b))))), dAdd(dAdd(dNeg(M(M(ds34, M(dms, dS2)), M(dD12, dr33i))), M(dr23i, dr31s)), dAdd(dSub(M(M(ds310, M(dms, dS2)), M(dD12, M(dr3b, dWi3))), M(M(ds36, dD12), M(dr31s, dWi3))), M(M(ds34, M(dS2, dh12)), M(dP2, M(dQi, M(dD13_2, dD23i))))))))
    dqS = dAdd(M(dAdd(dS2, ds36), dMs2), dS2)
    dEI = dAdd(dSub(dS2Q12, dS2Q13), M(M(dS6, M(dD12_2, dSub(ds34, dOne))), dqS))
    return dEI[1]

def c0_val(a) -> complex:
    return complex(tp.getSlot(a.R, tp.SH0), tp.getSlot(a.I, tp.SH0)) / SCALE

def c_to_seed(z: complex, y: complex):
    z0r, z0i = tp.c_to_int(z)
    Y0r, Y0i = tp.c_to_int(y)
    return (z0r, z0i, Y0r, Y0i)

def s3QuadSeed_exact(dc: int):
    s34 = SCALE - dc
    x = SCALE - tdiv(dc, 4)
    for _ in range(10):
        x2 = tdiv(x * x, SCALE)
        x3 = tdiv(x2 * x, SCALE)
        x4 = tdiv(x3 * x, SCALE)
        den = 4 * x3
        step = 0 if den == 0 else tdiv((x4 - s34) * SCALE, den)
        x = x - step
    s0 = x
    s2 = tdiv(s0 * s0, SCALE)
    s3 = tdiv(s2 * s0, SCALE)
    den = 4 * s3
    y0 = 0 if den == 0 else tdiv(SCALE * SCALE, den)
    return (s0, y0)

def pBuildMainL_exact(lo0: int, hi0: int, lo1: int, hi1: int):
    s2m = boxMid(lo0, hi0)
    s2r = boxRad(lo0, hi0)
    s3m = boxMid(lo1, hi1)
    s3r = boxRad(lo1, hi1)
    s2 = tp.pVar1(s2m, s2r)
    s3 = tp.pVar2(s3m, s3r)
    s22 = pSqT(s2)
    s23 = pMulT(s22, s2)
    s32 = pSqT(s3)
    s33 = pMulT(s32, s3)
    s34 = pSqT(s32)
    s36 = pSqT(s33)
    s38 = pSqT(s34)
    s310 = pMulT(s36, s34)
    s312 = pSqT(s36)
    a = pMulT(s2, s3)
    a2 = pMulT(s22, s32)
    c23 = pMulT(s23, s33)
    c23_2 = pSqT(c23)
    sr, si, yr, yi = gmh.sQuartSeed_exact(s2m, s3m)
    k0 = pMulT(s36, c23_2)
    k1 = pScaleNat(2, pMulT(s36, c23))
    k2 = pAddT(pAddT(c23_2, s36), P_ONE)
    k3 = pScaleNat(2, c23)
    S, oS = pRootQuadT([k0, k1, k2, k3, P_ONE], sr, si, yr, yi)
    Ms = pAddT(S, c23)
    S2 = pSqT(S)
    S3 = pMulT(S2, S)
    S4 = pSqT(S2)
    Ms2 = pSqT(Ms)
    Ms3 = pMulT(Ms2, Ms)
    h12 = pSubT(S2, pMulT(s22, s36))
    h13 = pSubT(Ms2, a2)
    h23 = pAddT(pMulT(pSubT(s34, P_ONE), S2), pMulT(pMulT(c23, s34), pAddT(pScaleNat(2, S), c23)))
    ms = pAddT(pAddT(a2, s32), P_ONE)
    mfac = pAddT(pMulT(pAddT(s22, P_ONE), Ms2), s22)
    okZoneL = pReHi(s2) <= 63 * SCALE // 64 + 100 or pReHi(s3) <= 31 * SCALE // 32 + 100
    okS = oS and pImLo(S) > 0 and (pLo(S) > SCALE or (okZoneL and pLo(S) > 31 * SCALE // 32))
    ok = okS and s2.ok and s3.ok and s22.ok and s23.ok and s32.ok and s33.ok and s34.ok and s36.ok and s38.ok and s310.ok and s312.ok and a.ok and a2.ok and c23.ok and S.ok and Ms.ok and S2.ok and S3.ok and S4.ok and Ms2.ok and Ms3.ok and h12.ok and h13.ok and h23.ok and ms.ok and mfac.ok
    if not ok:
        return None
    return {'s2': s2, 's3': s3, 's22': s22, 's23': s23, 's32': s32, 's33': s33, 's34': s34, 's36': s36, 's38': s38, 's310': s310, 's312': s312, 'a': a, 'a2': a2, 'c23': c23, 'S': S, 'Ms': Ms, 'S2': S2, 'S3': S3, 'S4': S4, 'Ms2': Ms2, 'Ms3': Ms3, 'h12': h12, 'h13': h13, 'h23': h23, 'ms': ms, 'mfac': mfac, 'ok': True}

def pBuildPi7_exact(wedge: int, lo0: int, hi0: int, lo1: int, hi1: int):
    m0 = boxMid(lo0, hi0)
    r0 = boxRad(lo0, hi0)
    m1 = boxMid(lo1, hi1)
    r1 = boxRad(lo1, hi1)
    x0 = tp.pVar1(m0, r0)
    x1 = tp.pVar2(m1, r1)
    x0_2 = pSqT(x0)
    x0_3 = pMulT(x0_2, x0)
    x1_2 = pSqT(x1)
    s2 = x0 if wedge == 1 else pMulT(x0, x1)
    if wedge == 1:
        d = pMulT(x0_3, x1)
    elif wedge == 2:
        d = x0_3
    elif wedge == 3:
        d = pMulT(x0_3, x1_2)
    elif wedge == 4:
        d = pMulT(x0_2, x1)
    else:
        d = x0
    s22 = pSqT(s2)
    s23 = pMulT(s22, s2)
    s34 = pSubT(P_ONE, d)
    dc = tp.getSlot(d.R, tp.SH0)
    s3s0, s3y0 = s3QuadSeed_exact(dc)
    s3, os3 = pRootQuadT([pNeg(s34), P_ZERO, P_ZERO, P_ZERO, P_ONE], s3s0, 0, s3y0, 0)
    s32 = pSqT(s3)
    s33 = pMulT(s32, s3)
    s35 = pMulT(s3, s34)
    s36 = pMulT(s34, s32)
    s37 = pMulT(s36, s3)
    s38 = pSqT(s34)
    s310 = pMulT(s36, s34)
    a2 = pMulT(s22, s32)
    c23 = pMulT(s23, s33)
    c23_2 = pSqT(c23)
    s2c = tp.getSlot(s2.R, tp.SH0)
    s3c = tp.getSlot(s3.R, tp.SH0)
    sr, si, yr, yi = gmh.sQuartSeed_exact(s2c, s3c)
    k0 = pMulT(s36, c23_2)
    k1 = pScaleNat(2, pMulT(s36, c23))
    k2 = pAddT(pAddT(c23_2, s36), P_ONE)
    k3 = pScaleNat(2, c23)
    S, oS = pRootQuadT([k0, k1, k2, k3, P_ONE], sr, si, yr, yi)
    Ms = pAddT(S, c23)
    S2 = pSqT(S)
    S3 = pMulT(S2, S)
    Ms2 = pSqT(Ms)
    Ms3 = pMulT(Ms2, Ms)
    h12 = pSubT(S2, pMulT(s22, s36))
    h13 = pSubT(Ms2, a2)
    ms = pAddT(pAddT(a2, s32), P_ONE)
    ok = x0.ok and x1.ok and s2.ok and s22.ok and s23.ok and d.ok and os3 and (pReLo(s3) > 0) and s32.ok and s33.ok and s34.ok and s35.ok and s36.ok and s37.ok and s38.ok and s310.ok and a2.ok and c23.ok and oS and (pImLo(S) > 0) and (pLo(S) > SCALE) and Ms.ok and S2.ok and S3.ok and Ms2.ok and Ms3.ok and h12.ok and h13.ok and ms.ok
    if not ok:
        return None
    return {'x0': x0, 'x1': x1, 's2': s2, 's22': s22, 's23': s23, 'd': d, 's3': s3, 's32': s32, 's33': s33, 's34': s34, 's35': s35, 's36': s36, 's37': s37, 's38': s38, 's310': s310, 'a2': a2, 'c23': c23, 'S': S, 'Ms': Ms, 'S2': S2, 'S3': S3, 'Ms2': Ms2, 'Ms3': Ms3, 'h12': h12, 'h13': h13, 'ms': ms, 'ok': True}

def checkInBall20MainL_exact(g, W, Qt) -> bool:
    ps2, os2 = pInvQuadT(g['s2'])
    ps3, os3 = pInvQuadT(g['s3'])
    if not (g['ok'] and os2 and os3 and W.ok and Qt.ok):
        return False
    u = pMulT(g['S'], pMulT(ps2, pPow3T(ps3)))
    P = pMulT(g['a'], W)
    Q = pMulT(g['a'], Qt)
    dQ = pSubT(Q, tp.pConst(P20_RE_B, -P20_IM_B))
    return u.ok and P.ok and Q.ok and dQ.ok and (U20_RE_B - RHO20_IN <= pReLo(u)) and (pReHi(u) <= U20_RE_B + RHO20_IN) and (U20_IM_B - RHO20_IN <= pImLo(u)) and (pImHi(u) <= U20_IM_B + RHO20_IN) and (P20_RE_B - RHO20_IN <= pReLo(P)) and (pReHi(P) <= P20_RE_B + RHO20_IN) and (P20_IM_B - RHO20_IN <= pImLo(P)) and (pImHi(P) <= P20_IM_B + RHO20_IN) and (8 * pHi(dQ) <= SCALE)

def checkInBall21MainL_exact(g, W, Qt) -> bool:
    ps2, os2 = pInvQuadT(g['s2'])
    ps3, os3 = pInvQuadT(g['s3'])
    if not (g['ok'] and os2 and os3 and W.ok and Qt.ok):
        return False
    u = pMulT(g['S'], pMulT(ps2, pPow3T(ps3)))
    P = pMulT(g['a'], W)
    Q = pMulT(g['a'], Qt)
    dQ = pSubT(Q, tp.pConst(P21_RE_B, -P21_IM_B))
    return u.ok and P.ok and Q.ok and dQ.ok and (U21_RE_B - RHO21_IN <= pReLo(u)) and (pReHi(u) <= U21_RE_B + RHO21_IN) and (U21_IM_B - RHO21_IN <= pImLo(u)) and (pImHi(u) <= U21_IM_B + RHO21_IN) and (P21_RE_B - RHO21_IN <= pReLo(P)) and (pReHi(P) <= P21_RE_B + RHO21_IN) and (P21_IM_B - RHO21_IN <= pImLo(P)) and (pImHi(P) <= P21_IM_B + RHO21_IN) and (8 * pHi(dQ) <= SCALE)

def seed_Del_Pi(Msc: complex, c23c: complex, Pic: complex):
    if abs(Msc) < 1e-18:
        return None
    d = (Pic ** 3 - 1.0) / (3.0 * Msc)
    for _ in range(15):
        f = Msc * (3 * d + 3 * c23c * d * d + c23c ** 2 * d ** 3) - (Pic ** 3 - 1.0)
        fp = Msc * (3 + 6 * c23c * d + 3 * c23c ** 2 * d * d)
        if abs(fp) < 1e-18:
            return None
        d -= f / fp
    fp = Msc * (3 + 6 * c23c * d + 3 * c23c ** 2 * d * d)
    if abs(fp) < 1e-18:
        return None
    return c_to_seed(d, 1.0 / fp)

def seed_de_P1(Msc: complex, c23c: complex, epc: complex):
    if abs(Msc) < 1e-18:
        return None
    rhs = 3.0 - 3.0 * epc + epc * epc
    ce = c23c * epc
    de = -rhs / (3.0 * Msc)
    for _ in range(15):
        f = rhs + 3 * Msc * de + 3 * ce * Msc * de * de + ce ** 2 * Msc * de ** 3
        fp = 3 * Msc + 6 * ce * Msc * de + 3 * ce ** 2 * Msc * de * de
        if abs(fp) < 1e-18:
            return None
        de -= f / fp
    fp = 3 * Msc + 6 * ce * Msc * de + 3 * ce ** 2 * Msc * de * de
    if abs(fp) < 1e-18:
        return None
    return c_to_seed(de, 1.0 / fp)

def seed_dQi_PW(Msc: complex, Pc: complex, Wic: complex):
    if abs(Msc) < 1e-18:
        return None
    w3 = Wic ** 3
    p3 = Pc ** 3
    d = (1.0 - p3) / (3.0 * Msc)
    for _ in range(15):
        f = p3 - 1.0 + 3 * Msc * d + 3 * Msc * w3 * d * d + Msc * w3 ** 2 * d ** 3
        fp = 3 * Msc + 6 * Msc * w3 * d + 3 * Msc * w3 ** 2 * d * d
        if abs(fp) < 1e-18:
            return None
        d -= f / fp
    fp = 3 * Msc + 6 * Msc * w3 * d + 3 * Msc * w3 ** 2 * d * d
    if abs(fp) < 1e-18:
        return None
    return c_to_seed(d, 1.0 / fp)

def seed_cbrt(sec: int, c3, rhs):
    c3c = c0_val(c3)
    rhsc = c0_val(rhs)
    if abs(c3c) < 1e-18 or abs(rhsc) < 1e-18:
        return None
    res = gc.pick_cbrt_in_sector(sec, c3c, rhsc)
    return res

def _kill_LPi_branch(g, lo0, hi0, lo1, hi1, Pi, Pi2, Pi3, Pi5, rqPi, Del, Qi, isB0: bool, allow_pre=True, allow_m5=True):
    D12 = pSubT(P_ONE, Pi2)
    t1 = pMulT(g['c23'], g['s34'])
    Qi2 = pSqT(Qi)
    D13 = pSubT(Qi2, Pi2)
    D23_0 = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), Del)
    D23 = pMulT(g['c23'], D23_0) if isB0 else pSubT(Qi2, P_ONE)
    r21 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12, Pi))
    r22 = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13), Pi)
    r2b = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13), Pi)
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    s2s33 = pMulT(g['s2'], g['s33'])
    if isB0:
        r23 = pMulT(Qi2, pAddT(pMulT(g['S'], g['h23']), pMulT(t1, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
        m12 = pMulT(g['s22'], pMulT(pMulT(g['ms'], Pi), pAddT(pNeg(pMulT(pMulT(g['s32'], g['h23']), D12)), pMulT(pMulT(s2s33, D23_0), pSubT(pMulT(g['h12'], g['Ms2']), pMulT(pMulT(g['h13'], g['S2']), D12))))))
        m1b = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12, pAddT(pAddT(pMulT(g['s32'], g['S2']), g['s38']), g['s36']))), pMulT(pMulT(s2s33, D23_0), pAddT(g['h12'], pMulT(m1b_c, D12))))))
        m2b_s = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12, pAddT(pAddT(g['s32'], P_ONE), g['Ms2']))), pMulT(pMulT(s2s33, D23_0), pAddT(pMulT(g['h13'], D12), m2b_c)))))
    else:
        r23 = pMulT(Qi2, pAddT(pSubT(pMulT(pMulT(t1, pAddT(g['s32'], P_ONE)), Pi), g['S3']), pMulT(pMulT(g['s34'], g['Ms3']), Qi)))
        m12 = pSubT(pMulT(g['h12'], r22), pMulT(g['h13'], r21))
        m1b = pMulT(pAddT(pMulT(pMulT(m1b_c, Qi2), D12), pMulT(g['h12'], D13)), Pi)
        m2b_s = pMulT(pAddT(pMulT(pMulT(g['h13'], Qi2), D12), pMulT(m2b_c, D13)), Pi)
    m2b = pMulT(g['s32'], m2b_s)
    m3b = pSubT(r23, pMulT(t1, r2b))
    m13 = pSubT(pMulT(g['h12'], r23), pMulT(t1, r21))
    m23 = pSubT(pMulT(g['h13'], r23), pMulT(t1, r22))
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1s36Pi3 = pMulT(t1, pMulT(g['s36'], Pi3))
    S2h12 = pMulT(g['S2'], g['h12'])
    S2h12Pi3 = pMulT(S2h12, Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], m2b_s))
    tB = pSubT(pSubT(pMulT(s34S3, m1b), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC = pSubT(pMulT(s36Pi3, m12), pMulT(S2h12Pi3, m2b))
    P23_s6 = pAddT(pAddT(pMulT(pMulT(g['S2'], pMulT(rqPi, D13)), pMulT(pNeg(g['h12']), tA_s6)), pMulT(pMulT(g['Ms2'], D12), pMulT(r32_core, tB))), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, pMulT(D12, D13))), tC))
    if isB0:
        Q12_e = pSubT(pMulT(D13, pSubT(pNeg(pMulT(Pi3, m23)), pMulT(r33_0s, m2b_s))), pMulT(D23_0, pMulT(r32_core, m3b)))
        Q13_e = pSubT(pMulT(pMulT(g['Ms2'], D12), pMulT(m1b, pAddT(r33_0, t1s36Pi3))), pMulT(pMulT(S2h12, m3b), pAddT(pMulT(D12, Pi3), pMulT(rqPi, D23_0))))
    else:
        Q12_e = pSubT(pMulT(pMulT(g['c23'], D13), pSubT(pNeg(pMulT(Pi3, m23)), pMulT(r33_0s, m2b_s))), pMulT(D23, pMulT(r32_core, m3b)))
        Q13_e = pSubT(pMulT(pMulT(g['c23'], pMulT(g['Ms2'], D12)), pMulT(m1b, pAddT(r33_0, t1s36Pi3))), pMulT(pMulT(S2h12, m3b), pAddT(pMulT(g['c23'], pMulT(D12, Pi3)), pMulT(rqPi, D23))))
    D23_t = D23_0 if isB0 else D23
    if not (P23_s6.ok and Q12_e.ok and Q13_e.ok and D12.ok and D13.ok and D23_t.ok):
        return None
    if allow_pre:
        _rec_objs((Q12_e, Q13_e, P23_s6))
    s2l = natMax0(lo0)
    s2h = natMax0(hi0)
    s3l = natMax0(lo1)
    s3h = natMax0(hi1)
    L12n = natPow(pLo(g['S2']), 2) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 5) * natPow(pLo(Q12_e), 2)
    U12n = natPow(pHi(g['S2']), 2) * natPow(pHi(g['Ms2']), 2) * natPow(pHi(rqPi), 2) * natPow(pHi(g['h12']), 3) * natPow(pHi(D12), 5) * natPow(pHi(Q12_e), 2)
    L13 = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 5) * natPow(pLo(Q13_e), 2)
    U13 = natPow(pHi(g['S2']), 3) * natPow(pHi(g['h13']), 3) * natPow(pHi(D13), 5) * natPow(pHi(Q13_e), 2)
    s3l8 = natPow(s3l, 8)
    s3h8 = natPow(s3h, 8)
    kexp = 15 if isB0 else 6
    L23n = natPow(s2l, kexp) * natPow(s3l, kexp) * pLo(g['h23']) * natPow(pLo(D23_t), 5) * natPow(pLo(P23_s6), 2)
    U23n = natPow(s2h, kexp) * natPow(s3h, kexp) * pHi(g['h23']) * natPow(pHi(D23_t), 5) * natPow(pHi(P23_s6), 2)
    sh12 = scPow(22) if isB0 else scPow(4)
    sh13 = scPow(33) if isB0 else scPow(15)
    if U12n * s3h8 < L13 * scPow(11) or U13 * scPow(11) < L12n * s3l8 or U12n * sh12 < L23n or (U23n < L12n * sh12) or (U13 * sh13 < L23n * s3l8) or (U23n * s3h8 < L13 * sh13):
        return (1, 0, 0, 0, 0)
    if isB0:
        s2s35 = pMulT(g['a'], g['s34'])
        m1b_s2 = pMulT(Pi, pAddT(pNeg(pMulT(D12, g['h23'])), pMulT(pMulT(g['a'], g['Ms2']), pMulT(D23_0, pAddT(g['h12'], pMulT(m1b_c, D12))))))
        m2b_s2 = pMulT(Pi, pAddT(pMulT(D12, g['h23']), pMulT(pMulT(g['a'], g['S2']), pMulT(D23_0, pAddT(pMulT(g['h13'], D12), m2b_c)))))
        Q12_r = pSubT(pSubT(pAddT(pMulT(pMulT(g['S2'], pMulT(g['h13'], Pi3)), pSubT(pNeg(pMulT(pMulT(D12, s2s35), r2b)), pMulT(pMulT(g['a'], D23_0), r23))), pMulT(pMulT(g['S2'], pMulT(D13, Pi3)), pMulT(s2s35, r22))), pMulT(pMulT(pMulT(g['S2'], D23_0), pMulT(g['h13'], m3b)), pMulT(g['a'], pSubT(pMulT(rqPi, D23_0), Pi5)))), pMulT(pMulT(D13, r33_0s), m2b_s2))
        Q13_r = pMulT(pMulT(D12, m1b_s2), pAddT(r33_0, t1s36Pi3))
        E_el = pSubT(pMulT(g['h12'], Q12_r), pMulT(g['h13'], Q13_r))
        if E_el.ok:
            L12b = natPow(pLo(g['S2']), 2) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 5)
            L13b = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 5)
            U23b = pHi(g['h23']) * natPow(pHi(D23_0), 5) * natPow(pHi(P23_s6), 2)
            E2 = natPow(pLo(E_el), 2)
            if 4 * natPow(pHi(g['h12']), 2) * natPow(pHi(g['S2']), 2) * natPow(s2h, 11) * natPow(s3h, 11) * U23b < L12b * E2 * scPow(18) and 4 * natPow(pHi(g['h13']), 2) * natPow(s2h, 11) * natPow(s3h, 19) * U23b < L13b * E2 * scPow(27):
                return (2, 0, 0, 0, 0)
    K12n = pMulT(pMulT(pMulT(g['S4'], pSqT(g['Ms2'])), pMulT(pSqT(rqPi), pMulT(pPow3T(g['h12']), pPow5T(D12)))), pSqT(Q12_e))
    K12 = pMulT(g['s38'], K12n)
    K13 = pMulT(pMulT(pPow3T(g['S2']), pMulT(pPow3T(g['h13']), pPow5T(D13))), pSqT(Q13_e))
    if isB0:
        K23n = pMulT(pMulT(pMulT(pPow3T(g['c23']), pMulT(pPow3T(g['s22']), g['s36'])), pMulT(g['h23'], pPow5T(D23_0))), pSqT(P23_s6))
    else:
        K23n = pMulT(pMulT(pMulT(pSqT(g['s23']), g['s36']), pMulT(g['h23'], pPow5T(D23))), pSqT(P23_s6))
    K23 = pMulT(g['s38'], K23n)
    F = pSubT(K12, K13)
    G = pSubT(K12n, K23n)
    H = pSubT(K13, K23)
    if not (K12.ok and K13.ok and K23n.ok and F.ok and G.ok and H.ok):
        return None
    if pNz(F) or pNz(G) or pNz(H):
        return (3, 0, 0, 0, 0)
    if allow_m5 and (not isB0):
        r21_0 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), D12)
        r22_0 = pMulT(pMulT(g['ms'], g['Ms2']), D13)
        m12_0 = pSubT(pMulT(g['h12'], r22_0), pMulT(g['h13'], r21_0))
        m1b_0 = pAddT(pMulT(pMulT(m1b_c, Qi2), D12), pMulT(g['h12'], D13))
        m2b_0 = pAddT(pMulT(pMulT(g['h13'], Qi2), D12), pMulT(m2b_c, D13))
        A12 = pMulT(pMulT(g['c23'], D13), pSubT(pNeg(pMulT(Pi2, m23)), pMulT(r33_0s, m2b_0)))
        B12 = pNeg(pMulT(D23, r32_core))
        A13 = pMulT(pMulT(g['c23'], pMulT(g['Ms2'], D12)), pMulT(m1b_0, pAddT(r33_0, t1s36Pi3)))
        B13 = pNeg(pMulT(S2h12, pAddT(pMulT(g['c23'], pMulT(D12, Pi3)), pMulT(rqPi, D23))))
        tA_p = pSubT(pMulT(Pi2, m23), pMulT(g['S3'], m2b_0))
        tB_p = pSubT(pSubT(pMulT(s34S3, m1b_0), pMulT(pMulT(g['s36'], Pi2), m13)), pMulT(pMulT(S2h12, Pi2), m3b))
        tC_p = pMulT(Pi2, pSubT(pMulT(pMulT(g['s36'], Pi), m12_0), pMulT(pMulT(S2h12, Pi), pMulT(g['s32'], m2b_0))))
        P23_p = pAddT(pAddT(pMulT(pMulT(g['S2'], pMulT(rqPi, D13)), pMulT(pNeg(g['h12']), tA_p)), pMulT(pMulT(g['Ms2'], D12), pMulT(r32_core, tB_p))), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, pMulT(D12, D13))), tC_p))
        C12_0 = pMulT(pMulT(g['S4'], pSqT(g['Ms2'])), pMulT(pSqT(rqPi), pMulT(pPow3T(g['h12']), pPow5T(D12))))
        C12 = pMulT(g['s38'], C12_0)
        C13 = pMulT(pPow3T(g['S2']), pMulT(pPow3T(g['h13']), pPow5T(D13)))
        C23 = pMulT(pMulT(pSqT(g['s23']), g['s36']), pMulT(g['h23'], pPow5T(D23)))
        q2 = pSubT(pMulT(C12, pSqT(B12)), pMulT(C13, pSqT(B13)))
        q1 = pScaleNat(2, pSubT(pMulT(C12, pMulT(A12, B12)), pMulT(C13, pMulT(A13, B13))))
        q0 = pSubT(pMulT(C12, pSqT(A12)), pMulT(C13, pSqT(A13)))
        if q2.ok and q1.ok and q0.ok and C12_0.ok and C23.ok and P23_p.ok and A12.ok and B12.ok and (pLo(q2) > 2 * pHi(q1) + 4 * pHi(q0)) and (pHi(C12_0) * natPow(2 * pHi(A12) + pHi(B12), 2) < 4 * pLo(C23) * natPow(pLo(P23_p), 2)):
            return (5, 0, 0, 0, 0)
    if allow_pre:
        _rec_objs((F, G, H))
        w = tp.find_precond4d(F, G)
        if w is not None:
            return (4, w[0], w[1], w[2], w[3])
    return None

def try_leaf_LPiMain(sec: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or (sec == 0 and (boxInDiskAt(lo2, hi2, lo3, hi3, SCALE, 0, 1, 8) or boxInDiskAt(lo2, hi2, lo3, hi3, -SCALE, 0, 1, 8) or (hi0 <= SCALE // 8 and 63 * SCALE // 64 <= lo1))):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Pi = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    Pi5 = pMulT(Pi3, Pi2)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    sd = seed_Del_Pi(c0_val(g['Ms']), c0_val(g['c23']), c0_val(Pi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Del, oD = pRootQuadT([pNeg(pSubT(Pi3, P_ONE)), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['c23'], g['Ms'])), pMulT(pSqT(g['c23']), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Q0 = pAddT(P_ONE, pMulT(g['c23'], Del))
    Q1 = pMulW3(Q0)
    Q2 = pMulW3Sq(Q0)
    if not (Q0.ok and Q1.ok and Q2.ok):
        return None

    def ks(Qx, isB0):
        if pNotInSector(sec, Qx):
            return True
        return _kill_LPi_branch(g, lo0, hi0, lo1, hi1, Pi, Pi2, Pi3, Pi5, rqPi, Del, Qx, isB0, allow_pre=False, allow_m5=False) is not None
    if sec == 0:
        if not (ks(Q1, False) and ks(Q2, False)):
            return None
        Qi = Q0
    elif sec == 1:
        if not (ks(Q0, True) and ks(Q2, False)):
            return None
        Qi = Q1
    else:
        if not (ks(Q0, True) and ks(Q1, False)):
            return None
        Qi = Q2
    if pNotInSector(sec, Qi):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    res = _kill_LPi_branch(g, lo0, hi0, lo1, hi1, Pi, Pi2, Pi3, Pi5, rqPi, Del, Qi, sec == 0, allow_pre=True, allow_m5=True)
    if res is None:
        return None
    m, w0, w1, w2, w3 = res
    return (m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)

def try_leaf_LPiP1(g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 8) or boxInCorner01(hi0, lo1):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    ep = boxZ2TM2P(lo2, hi2, lo3, hi3)
    ep2 = pSqT(ep)
    ep3 = pMulT(ep2, ep)
    Pi = pSubT(P_ONE, ep)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    rhs_e = pAddT(pSubT(P_THREE, pScaleNat(3, ep)), ep2)
    c23ep = pMulT(g['c23'], ep)
    sd = seed_de_P1(c0_val(g['Ms']), c0_val(g['c23']), c0_val(ep))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    de, oD = pRootQuadT([rhs_e, pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(c23ep, g['Ms'])), pMulT(pSqT(c23ep), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rhs_e.ok and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Del = pMulT(ep, de)
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12_e = pSubT(P_TWO, ep)
    D23_0e = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), de)
    D13_e = pAddT(D12_e, pMulT(g['c23'], D23_0e))
    D12 = pMulT(ep, D12_e)
    D23_0 = pMulT(ep, D23_0e)
    D23 = pMulT(g['c23'], D23_0)
    de2 = pSqT(de)
    de3 = pMulT(de2, de)
    c23Msde2 = pMulT(pMulT(g['c23'], g['Ms']), de2)
    Mde_1 = pMulT(P_THIRD, pSubT(pSubT(pSubT(P_THREE, ep), pScaleNat(3, c23Msde2)), pMulT(pMulT(g['c23'], c23ep), pMulT(g['Ms'], de3))))
    poly_ep = pAddT(pSubT(pAddT(pNeg(P_SEVEN), pScaleNat(9, ep)), pScaleNat(5, ep2)), ep3)
    B_A_e = pSubT(pAddT(pAddT(pScaleNat(2, Mde_1), poly_ep), c23Msde2), pMulT(pMulT(g['c23'], rhs_e), D23_0e))
    t1 = pMulT(g['c23'], g['s34'])
    s2s33 = pMulT(g['s2'], g['s33'])
    r22_e = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13_e), Pi)
    r2b_e = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12_e), D13_e), Pi)
    r23 = pMulT(Qi2, pAddT(pMulT(g['S'], g['h23']), pMulT(t1, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    m3b = pSubT(r23, pMulT(t1, pMulT(ep, r2b_e)))
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    m1b_e = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12_e, pAddT(pAddT(pMulT(g['s32'], g['S2']), g['s38']), g['s36']))), pMulT(pMulT(s2s33, D23_0e), pAddT(g['h12'], pMulT(m1b_c, D12))))))
    m2b_se = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12_e, pAddT(pAddT(g['s32'], P_ONE), g['Ms2']))), pMulT(pMulT(s2s33, D23_0e), pAddT(pMulT(g['h13'], D12), m2b_c)))))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1s36Pi3 = pMulT(t1, pMulT(g['s36'], Pi3))
    Q12_e2 = pSubT(pNeg(pMulT(pMulT(g['h13'], m3b), pMulT(Qi2, B_A_e))), pMulT(D13_e, pAddT(pMulT(pMulT(Pi3, t1), pSubT(pMulT(g['h13'], r2b_e), r22_e)), pMulT(r33_0s, m2b_se))))
    Q13_e2 = pSubT(pMulT(pMulT(g['Ms2'], D12_e), pMulT(m1b_e, pAddT(r33_0, t1s36Pi3))), pMulT(pMulT(pMulT(g['S2'], g['h12']), m3b), B_A_e))
    K12_9 = pMulT(pMulT(pMulT(g['s38'], pMulT(g['S4'], pSqT(g['Ms2']))), pMulT(pSqT(rqPi), pMulT(pPow3T(g['h12']), pPow5T(D12_e)))), pSqT(Q12_e2))
    K13_9 = pMulT(pMulT(pPow3T(g['S2']), pMulT(pPow3T(g['h13']), pPow5T(D13_e))), pSqT(Q13_e2))
    if not (K12_9.ok and K13_9.ok):
        return None
    s3l = natMax0(lo1)
    s3h = natMax0(hi1)
    L12 = natPow(s3l, 8) * natPow(pLo(g['S2']), 2) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12_e), 5) * natPow(pLo(Q12_e2), 2)
    U12 = natPow(s3h, 8) * natPow(pHi(g['S2']), 2) * natPow(pHi(g['Ms2']), 2) * natPow(pHi(rqPi), 2) * natPow(pHi(g['h12']), 3) * natPow(pHi(D12_e), 5) * natPow(pHi(Q12_e2), 2)
    L13 = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13_e), 5) * natPow(pLo(Q13_e2), 2)
    U13 = natPow(pHi(g['S2']), 3) * natPow(pHi(g['h13']), 3) * natPow(pHi(D13_e), 5) * natPow(pHi(Q13_e2), 2)
    if U12 < L13 * scPow(11) or U13 * scPow(11) < L12:
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    F = pSubT(K12_9, K13_9)
    if pNz(F):
        return (2, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    Pi5 = pMulT(Pi3, Pi2)
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r21_e = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12_e, Pi))
    m12_e = pMulT(g['s22'], pMulT(pMulT(g['ms'], Pi), pAddT(pNeg(pMulT(pMulT(g['s32'], g['h23']), D12_e)), pMulT(pMulT(s2s33, D23_0e), pSubT(pMulT(g['h12'], g['Ms2']), pMulT(pMulT(g['h13'], g['S2']), D12))))))
    m13 = pSubT(pMulT(g['h12'], r23), pMulT(t1, pMulT(ep, r21_e)))
    m23 = pSubT(pMulT(g['h13'], r23), pMulT(t1, pMulT(ep, r22_e)))
    m2b_e = pMulT(g['s32'], m2b_se)
    S2h12Pi3 = pMulT(pMulT(g['S2'], g['h12']), Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], pMulT(ep, m2b_se)))
    tB = pSubT(pSubT(pMulT(s34S3, pMulT(ep, m1b_e)), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC_e = pSubT(pMulT(s36Pi3, m12_e), pMulT(S2h12Pi3, m2b_e))
    P23_e1 = pAddT(pAddT(pMulT(pMulT(g['S2'], pMulT(rqPi, D13_e)), pMulT(pNeg(g['h12']), tA_s6)), pMulT(pMulT(g['Ms2'], D12_e), pMulT(r32_core, tB))), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, pMulT(D12, pMulT(D13_e, ep)))), tC_e))
    if not P23_e1.ok:
        return None
    K23_7n = pMulT(pMulT(pMulT(pPow3T(g['c23']), pMulT(pPow3T(g['s22']), g['s36'])), pMulT(g['h23'], pPow5T(D23_0e))), pSqT(P23_e1))
    K12_7n = pMulT(ep2, pMulT(pMulT(pMulT(g['S4'], pSqT(g['Ms2'])), pMulT(pSqT(rqPi), pMulT(pPow3T(g['h12']), pPow5T(D12_e)))), pSqT(Q12_e2)))
    G = pSubT(K12_7n, K23_7n)
    if K12_7n.ok and K23_7n.ok:
        if pNz(G):
            return (3, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        w = tp.find_precond4d(F, G)
        if w is not None:
            return (3, z0r, z0i, Y0r, Y0i, w[0], w[1], w[2], w[3])
    return None

def try_leaf_LPiM1(g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 8) or boxInCorner01(hi0, lo1):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    ep = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Pi = pSubT(ep, P_ONE)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    Pi5 = pMulT(Pi3, Pi2)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    sd = seed_Del_Pi(c0_val(g['Ms']), c0_val(g['c23']), c0_val(Pi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Del, oD = pRootQuadT([pNeg(pSubT(Pi3, P_ONE)), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['c23'], g['Ms'])), pMulT(pSqT(g['c23']), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12 = pSubT(P_ONE, Pi2)
    D13 = pSubT(Qi2, Pi2)
    D23_0 = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), Del)
    D23 = pMulT(g['c23'], D23_0)
    t1 = pMulT(g['c23'], g['s34'])
    s2s33 = pMulT(g['s2'], g['s33'])
    r21 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12, Pi))
    r22 = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13), Pi)
    r23 = pMulT(Qi2, pAddT(pMulT(g['S'], g['h23']), pMulT(t1, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    r2b = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13), Pi)
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    m12 = pMulT(g['s22'], pMulT(pMulT(g['ms'], Pi), pAddT(pNeg(pMulT(pMulT(g['s32'], g['h23']), D12)), pMulT(pMulT(s2s33, D23_0), pSubT(pMulT(g['h12'], g['Ms2']), pMulT(pMulT(g['h13'], g['S2']), D12))))))
    m1b = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12, pAddT(pAddT(pMulT(g['s32'], g['S2']), g['s38']), g['s36']))), pMulT(pMulT(s2s33, D23_0), pAddT(g['h12'], pMulT(m1b_c, D12))))))
    m2b_s = pMulT(g['s22'], pMulT(Pi, pAddT(pNeg(pMulT(D12, pAddT(pAddT(g['s32'], P_ONE), g['Ms2']))), pMulT(pMulT(s2s33, D23_0), pAddT(pMulT(g['h13'], D12), m2b_c)))))
    m2b = pMulT(g['s32'], m2b_s)
    m3b = pSubT(r23, pMulT(t1, r2b))
    m13 = pSubT(pMulT(g['h12'], r23), pMulT(t1, r21))
    m23 = pSubT(pMulT(g['h13'], r23), pMulT(t1, r22))
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1s36Pi3 = pMulT(t1, pMulT(g['s36'], Pi3))
    S2h12 = pMulT(g['S2'], g['h12'])
    S2h12Pi3 = pMulT(S2h12, Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], m2b_s))
    tB = pSubT(pSubT(pMulT(s34S3, m1b), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC = pSubT(pMulT(s36Pi3, m12), pMulT(S2h12Pi3, m2b))
    P23_A = pMulT(pMulT(g['S2'], rqPi), pMulT(pNeg(g['h12']), tA_s6))
    P23_B = pAddT(pMulT(g['Ms2'], pMulT(r32_core, tB)), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, D13)), tC))
    Q12_e = pSubT(pMulT(D13, pSubT(pNeg(pMulT(Pi3, m23)), pMulT(r33_0s, m2b_s))), pMulT(D23_0, pMulT(r32_core, m3b)))
    Q13_e = pSubT(pMulT(pMulT(g['Ms2'], D12), pMulT(m1b, pAddT(r33_0, t1s36Pi3))), pMulT(pMulT(S2h12, m3b), pAddT(pMulT(D12, Pi3), pMulT(rqPi, D23_0))))
    two_m_ep = pSubT(P_TWO, ep)
    Qi_m_Pi = pSubT(Qi, Pi)
    den_t = pMulT(pMulT(Qi_m_Pi, two_m_ep), Del)
    if not (P23_A.ok and P23_B.ok and Q12_e.ok and Q13_e.ok and two_m_ep.ok and Qi_m_Pi.ok and den_t.ok):
        return None
    nAl = pHi(two_m_ep) + pHi(Qi_m_Pi)
    dAl = pLo(den_t)
    c23h = pHi(g['c23'])
    s3h = natMax0(hi1)
    L12c = natPow(pLo(g['S2']), 2) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(Q12_e), 2)
    L13c = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(Q13_e), 2)
    U23c = pHi(g['h23']) * natPow(pHi(D23_0), 5) * natPow(pHi(P23_A) + pHi(P23_B), 2)
    fac = natPow(c23h, 2) * natPow(nAl, 3) * U23c
    d3 = natPow(dAl, 3)
    if dAl > 0 and fac * SCALE < L12c * d3 and (natPow(s3h, 8) * fac < L13c * d3 * scPow(10)):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    res = _kill_LPi_branch(g, lo0, hi0, lo1, hi1, Pi, Pi2, Pi3, Pi5, rqPi, Del, Qi, isB0=True, allow_pre=True, allow_m5=False)
    if res is not None:
        m, w0, w1, w2, w3 = res
        return (m + 1, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)
    return None

def try_leaf_LPiZero1Out(wedge: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if pi7OutDomain(wedge, lo0, lo1) or boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or boxInDiskAt(lo2, hi2, lo3, hi3, SCALE, 0, 1, 8) or boxInDiskAt(lo2, hi2, lo3, hi3, -SCALE, 0, 1, 8) or boxInDiskAt(lo2, hi2, lo3, hi3, BA_RE_I, BA_IM_I, 1, 16) or boxInDiskAt(lo2, hi2, lo3, hi3, BA_RE_I, -BA_IM_I, 1, 16):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Pi = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    Pi5 = pMulT(Pi3, Pi2)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    sd = seed_Del_Pi(c0_val(g['Ms']), c0_val(g['c23']), c0_val(Pi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Del, oD = pRootQuadT([pNeg(pSubT(Pi3, P_ONE)), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['c23'], g['Ms'])), pMulT(pSqT(g['c23']), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12 = pSubT(P_ONE, Pi2)
    D13 = pSubT(Qi2, Pi2)
    D23_0 = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), Del)
    D23 = pMulT(g['c23'], D23_0)
    r2b = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13), Pi)
    r22 = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13), Pi)
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    c_fac = P_ONE if wedge == 1 else pPow3T(g['x1'])
    scale_s = g['s23'] if wedge == 1 else g['d']
    hX23_k = pAddT(pNeg(pMulT(g['x1'], g['S2'])), pMulT(g['s37'], pAddT(pScaleNat(2, g['S']), g['c23']))) if wedge == 1 else pAddT(pNeg(g['S2']), pMulT(pMulT(c_fac, g['s37']), pAddT(pScaleNat(2, g['S']), g['c23'])))
    cfs37 = pMulT(c_fac, g['s37'])
    r23_k = pMulT(Qi2, pAddT(pMulT(g['S'], hX23_k), pMulT(cfs37, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    m3b_k = pSubT(r23_k, pMulT(cfs37, r2b))
    m23_k = pSubT(pMulT(g['h13'], r23_k), pMulT(cfs37, r22))
    Ms2m1b_k = pMulT(Pi, pAddT(pNeg(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12)), hX23_k)), pMulT(c_fac, pMulT(pMulT(g['s33'], g['Ms2']), pMulT(D23_0, pAddT(g['h12'], pMulT(m1b_c, D12)))))))
    S2m2bs_k = pMulT(Pi, pAddT(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12)), hX23_k), pMulT(c_fac, pMulT(pMulT(g['s33'], g['S2']), pMulT(D23_0, pAddT(pMulT(g['h13'], D12), m2b_c))))))
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1 = pMulT(g['c23'], g['s34'])
    t1s36Pi3 = pMulT(t1, pMulT(g['s36'], Pi3))
    S2Q12_k = pSubT(pMulT(D13, pSubT(pNeg(pMulT(pMulT(g['S2'], Pi3), m23_k)), pMulT(r33_0s, S2m2bs_k))), pMulT(g['S2'], pMulT(D23_0, pMulT(r32_core, m3b_k))))
    Q13_k = pSubT(pMulT(pMulT(D12, Ms2m1b_k), pAddT(r33_0, t1s36Pi3)), pMulT(pMulT(g['S2'], pMulT(g['h12'], m3b_k)), pAddT(pMulT(D12, Pi3), pMulT(rqPi, D23_0))))
    r21 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12, Pi))
    m12 = pSubT(pMulT(g['h12'], r22), pMulT(g['h13'], r21))
    m13 = pSubT(pMulT(g['h12'], pMulT(scale_s, r23_k)), pMulT(t1, r21))
    m1b = pMulT(pAddT(pMulT(pMulT(m1b_c, Qi2), D12), pMulT(g['h12'], D13)), Pi)
    m2b_s = pMulT(pAddT(pMulT(pMulT(g['h13'], Qi2), D12), pMulT(m2b_c, D13)), Pi)
    m2b = pMulT(g['s32'], m2b_s)
    m3b = pMulT(scale_s, m3b_k)
    m23 = pMulT(scale_s, m23_k)
    S2h12Pi3 = pMulT(pMulT(g['S2'], g['h12']), Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], m2b_s))
    tB = pSubT(pSubT(pMulT(s34S3, m1b), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC = pSubT(pMulT(s36Pi3, m12), pMulT(S2h12Pi3, m2b))
    P23_s6 = pAddT(pAddT(pMulT(pMulT(g['S2'], pMulT(rqPi, D13)), pMulT(pNeg(g['h12']), tA_s6)), pMulT(pMulT(g['Ms2'], D12), pMulT(r32_core, tB))), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, pMulT(D12, D13))), tC))
    if not (S2Q12_k.ok and Q13_k.ok and P23_s6.ok and hX23_k.ok and D12.ok and D13.ok and D23_0.ok):
        return None
    s3l = pLo(g['s3'])
    L12 = natPow(s3l, 8) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 5) * natPow(pLo(S2Q12_k), 2)
    L13 = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 5) * natPow(pLo(Q13_k), 2)
    U23_core = pHi(hX23_k) * natPow(pHi(D23_0), 5) * natPow(pHi(P23_s6), 2)
    if wedge == 1:
        s2h12 = natPow(natMax0(hi0), 12)
        ok = s2h12 * natPow(pHi(g['S2']), 2) * U23_core < L12 or s2h12 * U23_core < L13 * scPow(7)
    else:
        d13h12 = natPow(natMax0(hi0), 12)
        vh15 = natPow(natMax0(hi1), 15)
        ok = d13h12 * vh15 * natPow(pHi(g['S2']), 2) * U23_core < L12 * scPow(15) or d13h12 * vh15 * U23_core < L13 * scPow(22)
    if ok:
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def try_leaf_LPiZero1BA(wedge: int, signIm: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    cR = BA_RE_I
    cI = signIm * BA_IM_I
    dx = minAbs1(lo2 - cR, hi2 - cR)
    dy = minAbs1(lo3 - cI, hi3 - cI)
    if pi7OutDomain(wedge, lo0, lo1) or boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or 256 * (dx * dx + dy * dy) > SCALE * SCALE:
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Pi = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    Pi5 = pMulT(Pi3, Pi2)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    sd = seed_Del_Pi(c0_val(g['Ms']), c0_val(g['c23']), c0_val(Pi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Del, oD = pRootQuadT([pNeg(pSubT(Pi3, P_ONE)), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['c23'], g['Ms'])), pMulT(pSqT(g['c23']), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12 = pSubT(P_ONE, Pi2)
    D23_0 = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), Del)
    D23 = pMulT(g['c23'], D23_0)
    D13 = pAddT(D12, D23)
    twoS = pAddT(pScaleNat(2, g['S']), g['c23'])
    h23 = pAddT(pNeg(pMulT(g['d'], g['S2'])), pMulT(pMulT(g['c23'], g['s34']), twoS))
    r21 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12, Pi))
    r22 = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13), Pi)
    r2b = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13), Pi)
    t1 = pMulT(g['c23'], g['s34'])
    r23 = pMulT(Qi2, pAddT(pMulT(g['S'], h23), pMulT(t1, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    m12 = pSubT(pMulT(g['h12'], r22), pMulT(g['h13'], r21))
    m13 = pSubT(pMulT(g['h12'], r23), pMulT(t1, r21))
    m23 = pSubT(pMulT(g['h13'], r23), pMulT(t1, r22))
    m1b = pMulT(pAddT(pMulT(pMulT(m1b_c, Qi2), D12), pMulT(g['h12'], D13)), Pi)
    m2b_s = pMulT(pAddT(pMulT(pMulT(g['h13'], Qi2), D12), pMulT(m2b_c, D13)), Pi)
    m2b = pMulT(g['s32'], m2b_s)
    m3b = pSubT(r23, pMulT(t1, r2b))
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    S2h12Pi3 = pMulT(pMulT(g['S2'], g['h12']), Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], m2b_s))
    tB = pSubT(pSubT(pMulT(s34S3, m1b), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC = pSubT(pMulT(s36Pi3, m12), pMulT(S2h12Pi3, m2b))
    P23_s6 = pAddT(pAddT(pMulT(pMulT(g['S2'], pMulT(rqPi, D13)), pMulT(pNeg(g['h12']), tA_s6)), pMulT(pMulT(g['Ms2'], D12), pMulT(r32_core, tB))), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, pMulT(D12, D13))), tC))
    D12_2 = pSqT(D12)
    s32p1 = pAddT(g['s32'], P_ONE)
    qS0 = pAddT(g['S2'], s32p1)
    F0 = pMulT(pMulT(Pi, g['s32']), pMulT(D12_2, qS0))
    F_t = pMulT(pMulT(Pi, g['s33']), pAddT(pMulT(pMulT(g['a2'], D12_2), twoS), pMulT(D23_0, pSubT(pAddT(pMulT(pAddT(D12, D13), pMulT(s32p1, g['Ms2'])), pMulT(g['a2'], pMulT(g['Ms2'], pAddT(D12, D13)))), pMulT(pMulT(g['h13'], D12), pAddT(pMulT(g['s32'], D12), P_ONE))))))
    M0_d0 = pMulT(g['S2'], pSubT(pMulT(qS0, pSubT(pMulT(Pi2, g['s32']), s32p1)), pMulT(g['d'], D12)))
    M0_d = pMulT(g['S2'], pAddT(pSubT(pNeg(pMulT(g['d'], D12)), pScaleNat(2, Pi2)), pAddT(g['s32'], P_TWO)))
    M_t = pMulT(pMulT(g['s22'], g['s33']), pMulT(twoS, pAddT(pSubT(pMulT(Pi2, pAddT(pMulT(g['S2'], g['s32']), g['s38'])), pMulT(pAddT(g['S2'], P_ONE), s32p1)), pMulT(g['d'], pSubT(pAddT(g['s32'], P_TWO), g['d'])))))
    S4 = pSqT(g['S2'])
    S6 = pMulT(S4, g['S2'])
    Pi3m1 = pSubT(Pi3, P_ONE)
    A_1 = pMulT(pMulT(Pi, pMulT(g['s3'], D12)), pAddT(pScaleNat(3, pMulT(pMulT(g['S2'], Pi3), pMulT(g['s32'], D12))), pScaleNat(2, pMulT(pMulT(S4, Pi3m1), pSubT(pMulT(Pi2, g['s32']), s32p1)))))
    B_1 = pScaleNat(2, pMulT(pMulT(Pi, pMulT(S4, g['s3'])), pMulT(D12, M0_d0)))
    qS_s3 = pMulT(g['s33'], pMulT(twoS, pAddT(g['S2'], g['s36'])))
    qD_s3 = pMulT(g['s33'], pAddT(pAddT(pScaleNat(3, Del), pScaleNat(3, pMulT(g['Ms'], pSqT(Del)))), pMulT(pMulT(g['c23'], g['Ms']), pPow3T(Del))))
    r23_d = pNeg(pMulT(Qi2, g['S3']))
    r23_s3 = pMulT(Qi2, pMulT(pMulT(g['s33'], g['s34']), pAddT(pAddT(pMulT(g['S'], twoS), pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del)))), pMulT(s32p1, Pi))))
    m3b_s3 = pSubT(r23_s3, pMulT(pMulT(g['s33'], g['s34']), r2b))
    t2_fac = pNeg(pScaleNat(3, pMulT(pMulT(g['h12'], g['S2']), pMulT(g['s3'], pMulT(D23_0, g['h13'])))))
    t2_m = pSubT(pMulT(rqPi, D23_0), Pi5)
    T2_sd = pMulT(t2_fac, pAddT(pMulT(Pi3, r23_d), pMulT(r23_d, t2_m)))
    T2_s4 = pMulT(t2_fac, pAddT(pMulT(Pi3, r23_s3), pMulT(m3b_s3, t2_m)))
    h23_s3 = pMulT(pMulT(g['s33'], g['s34']), twoS)
    hd_d = pMulT(D12, pAddT(g['h12'], pMulT(g['a2'], g['s34'])))
    hd_s3 = pMulT(g['s33'], pSubT(pMulT(g['h12'], D23_0), pMulT(twoS, pMulT(D12, g['s34']))))
    T3h_d2 = pScaleNat(3, pMulT(pMulT(Pi, D12), pMulT(pMulT(r33_0s, g['S2']), hd_d)))
    T3h_sd = pNeg(pScaleNat(3, pMulT(pMulT(Pi, D12), pMulT(g['s22'], pAddT(pMulT(r33_0s, pSubT(pMulT(h23_s3, hd_d), pMulT(g['S2'], hd_s3))), pMulT(pMulT(g['h13'], D12), pMulT(pMulT(g['s33'], g['s310']), pMulT(Pi3, g['S2']))))))))
    T3h_s4 = pScaleNat(3, pMulT(pMulT(Pi, D12), pMulT(pMulT(g['s22'], h23_s3), pAddT(pNeg(pMulT(r33_0s, hd_s3)), pMulT(pMulT(g['h13'], D12), pMulT(pMulT(g['s33'], g['s310']), Pi3))))))
    r33_s3 = pMulT(pMulT(g['s33'], g['s36']), pMulT(rqPi, D23_0))
    D23_s3 = pMulT(g['s33'], pSqT(Del))
    hdr_s2 = pAddT(pNeg(pMulT(pMulT(g['s36'], r33_0s), D23_0)), pMulT(pMulT(g['S2'], g['s2']), pSubT(pMulT(r33_s3, D23_0), pMulT(g['S3'], D23_s3))))
    R_sd = pSubT(pSubT(pAddT(pNeg(pScaleNat(2, pMulT(pMulT(Pi, S6), pMulT(pMulT(g['s3'], D12_2), pMulT(Pi3m1, g['s22']))))), pMulT(A_1, pMulT(g['s32'], pMulT(g['S2'], g['s22'])))), pScaleNat(3, pMulT(pMulT(S4, Pi3), pMulT(pMulT(g['s3'], F0), g['s22'])))), pScaleNat(3, pMulT(pMulT(g['s3'], Pi), pMulT(D23_0, pSubT(pMulT(pMulT(g['h12'], D12), pMulT(pMulT(r33_0s, g['s22']), M0_d)), pMulT(pMulT(hd_d, r33_0s), pMulT(g['Ms2'], pAddT(g['h12'], pMulT(m1b_c, D12)))))))))
    R_s4 = pSubT(pSubT(pSubT(pScaleNat(3, pMulT(pMulT(g['S2'], Pi3), pMulT(g['s35'], pSubT(pMulT(g['h12'], F_t), pMulT(pMulT(g['s2'], g['s36']), F0))))), pScaleNat(3, pMulT(pMulT(g['s3'], Pi), pAddT(pMulT(pMulT(D12, g['s2']), pMulT(hdr_s2, M0_d0)), pMulT(pMulT(g['h12'], D12), pMulT(pMulT(r33_0s, D23_0), M_t)))))), pScaleNat(3, pMulT(pMulT(g['s3'], Pi), pMulT(D23_0, pAddT(pMulT(pMulT(g['h12'], g['s33']), pMulT(pMulT(D23_0, r33_0s), pMulT(g['S2'], pAddT(pMulT(g['h13'], D12), m2b_c)))), pMulT(D12, pMulT(pAddT(pMulT(pMulT(g['s33'], twoS), pMulT(g['s34'], r33_0s)), pMulT(pMulT(g['h13'], g['s33']), pMulT(g['s310'], Pi3))), pMulT(g['Ms2'], pAddT(g['h12'], pMulT(m1b_c, D12)))))))))), pMulT(g['s22'], pAddT(pMulT(A_1, qS_s3), pMulT(B_1, qD_s3))))
    E3_d2 = T3h_d2
    E3_sd = pAddT(pAddT(T2_sd, T3h_sd), R_sd)
    E3_s4 = pAddT(pAddT(T2_s4, T3h_s4), R_s4)
    x0_2 = pSqT(g['x0'])
    x1_2 = pSqT(g['x1'])
    if wedge == 1:
        E_norm = pAddT(pAddT(E3_s4, pMulT(g['x1'], E3_sd)), pMulT(pMulT(x0_2, x1_2), E3_d2))
        h23_n = pAddT(pNeg(pMulT(g['x1'], g['S2'])), pMulT(g['s37'], twoS))
    elif wedge == 3:
        E_norm = pAddT(pAddT(E3_sd, pMulT(g['x1'], E3_s4)), pMulT(pMulT(x0_2, g['x1']), E3_d2))
        h23_n = pAddT(pNeg(g['S2']), pMulT(pMulT(g['x1'], g['s37']), twoS))
    elif wedge == 4:
        E_norm = pAddT(pAddT(E3_sd, pMulT(g['x0'], E3_d2)), pMulT(pMulT(g['x0'], x1_2), E3_s4))
        h23_n = pAddT(pNeg(g['S2']), pMulT(pMulT(pMulT(g['x0'], x1_2), g['s37']), twoS))
    else:
        E_norm = pAddT(pAddT(E3_d2, pMulT(g['x1'], E3_sd)), pMulT(pMulT(x0_2, pSqT(x1_2)), E3_s4))
        h23_n = pAddT(pNeg(g['S2']), pMulT(pMulT(pMulT(x0_2, pPow3T(g['x1'])), g['s37']), twoS))
    if not (E_norm.ok and h23_n.ok and P23_s6.ok and D12.ok and D13.ok and D23_0.ok):
        return None
    x0h = natMax0(hi0)
    x1h = natMax0(hi1)
    s3l4 = natPow(pLo(g['s3']), 4)
    L12b = natPow(pLo(g['S2']), 2) * natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 5)
    L13b = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 5)
    U23n = pHi(h23_n) * natPow(pHi(D23_0), 5) * natPow(pHi(P23_s6), 2)
    E2 = natPow(pLo(E_norm), 2) * s3l4
    if wedge == 1:
        rFac = natPow(x0h, 6)
    elif wedge == 3:
        rFac = natPow(x0h, 6) * natPow(x1h, 7)
    elif wedge == 4:
        rFac = natPow(x0h, 7) * natPow(x1h, 8)
    else:
        rFac = natPow(x0h, 8) * natPow(x1h, 11)
    lhs1 = 36 * natPow(pHi(g['h12']), 2) * natPow(pHi(g['S2']), 2) * rFac * U23n
    lhs2 = 36 * natPow(pHi(g['h13']), 2) * rFac * U23n
    rhs1 = L12b * E2
    rhs2 = L13b * E2
    if wedge == 1:
        ok = lhs1 * scPow(2) < rhs1 and lhs2 * SCALE < rhs2
    elif wedge == 3:
        ok = lhs1 < rhs1 * scPow(5) and lhs2 < rhs2 * scPow(6)
    elif wedge == 4:
        ok = lhs1 < rhs1 * scPow(7) and lhs2 < rhs2 * scPow(8)
    else:
        ok = lhs1 < rhs1 * scPow(11) and lhs2 < rhs2 * scPow(12)
    if ok:
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def try_leaf_LPiZero1P1(wedge: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if pi7OutDomain(wedge, lo0, lo1) or boxOutDisk(lo2, hi2, lo3, hi3, 1, 8):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    ep = boxZ2TM2P(lo2, hi2, lo3, hi3)
    ep2 = pSqT(ep)
    ep3 = pMulT(ep2, ep)
    Pi = pSubT(P_ONE, ep)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    rhs_e = pAddT(pSubT(P_THREE, pScaleNat(3, ep)), ep2)
    c23ep = pMulT(g['c23'], ep)
    sd = seed_de_P1(c0_val(g['Ms']), c0_val(g['c23']), c0_val(ep))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    de, oD = pRootQuadT([rhs_e, pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(c23ep, g['Ms'])), pMulT(pSqT(c23ep), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rhs_e.ok and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Del = pMulT(ep, de)
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12_e = pSubT(P_TWO, ep)
    D23_0e = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), de)
    D13_e = pAddT(D12_e, pMulT(g['c23'], D23_0e))
    D12 = pMulT(ep, D12_e)
    D23_0 = pMulT(ep, D23_0e)
    D23 = pMulT(g['c23'], D23_0)
    de2 = pSqT(de)
    de3 = pMulT(de2, de)
    c23Msde2 = pMulT(pMulT(g['c23'], g['Ms']), de2)
    Mde_1 = pMulT(P_THIRD, pSubT(pSubT(pSubT(P_THREE, ep), pScaleNat(3, c23Msde2)), pMulT(pMulT(g['c23'], c23ep), pMulT(g['Ms'], de3))))
    poly_ep = pAddT(pSubT(pAddT(pNeg(P_SEVEN), pScaleNat(9, ep)), pScaleNat(5, ep2)), ep3)
    B_A_e = pSubT(pAddT(pAddT(pScaleNat(2, Mde_1), poly_ep), c23Msde2), pMulT(pMulT(g['c23'], rhs_e), D23_0e))
    c_fac = P_ONE if wedge == 1 else pPow3T(g['x1'])
    d_k = g['x1'] if wedge == 1 else P_ONE
    c_k = pMulT(c_fac, g['s33'])
    t1_k = pMulT(c_fac, g['s37'])
    hX23_k = pAddT(pNeg(pMulT(d_k, g['S2'])), pMulT(t1_k, pAddT(pScaleNat(2, g['S']), g['c23'])))
    r22_e = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13_e), Pi)
    r2b_e = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12_e), D13_e), Pi)
    r23_k = pMulT(Qi2, pAddT(pMulT(g['S'], hX23_k), pMulT(t1_k, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    m3b_k = pSubT(r23_k, pMulT(t1_k, pMulT(ep, r2b_e)))
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    Ms2m1b_ek = pMulT(Pi, pAddT(pNeg(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12_e)), hX23_k)), pMulT(c_fac, pMulT(pMulT(g['s33'], g['Ms2']), pMulT(D23_0e, pAddT(g['h12'], pMulT(m1b_c, D12)))))))
    S2m2bs_ek = pMulT(Pi, pAddT(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12_e)), hX23_k), pMulT(c_fac, pMulT(pMulT(g['s33'], g['S2']), pMulT(D23_0e, pAddT(pMulT(g['h13'], D12), m2b_c))))))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1 = pMulT(g['c23'], g['s34'])
    S2Q12_ek = pSubT(pNeg(pMulT(pMulT(g['S2'], pMulT(g['h13'], m3b_k)), pMulT(Qi2, B_A_e))), pMulT(D13_e, pAddT(pMulT(pMulT(g['S2'], pMulT(Pi3, t1_k)), pSubT(pMulT(g['h13'], r2b_e), r22_e)), pMulT(r33_0s, S2m2bs_ek))))
    Q13_ek = pSubT(pMulT(pMulT(D12_e, Ms2m1b_ek), pAddT(r33_0, pMulT(t1, pMulT(g['s36'], Pi3)))), pMulT(pMulT(g['S2'], pMulT(g['h12'], m3b_k)), B_A_e))
    S2_r2b_r22_k = pAddT(pMulT(pMulT(g['a2'], pMulT(D12_e, Pi)), pMulT(g['s32'], hX23_k)), pMulT(pMulT(g['S2'], pMulT(Pi, c_k)), pSubT(pMulT(pMulT(g['Ms2'], g['s32']), pSubT(pMulT(D23_0, D12_e), D23_0e)), pMulT(g['a2'], pAddT(pMulT(g['Ms2'], D23_0e), pAddT(pMulT(g['s32'], pMulT(D23_0, D12_e)), D23_0e))))))
    h12_m_h13_k = pSubT(pMulT(d_k, g['a2']), pMulT(c_k, pAddT(pScaleNat(2, g['S']), g['c23'])))
    diffQ_k = pAddT(pMulT(pMulT(g['S2'], pMulT(m3b_k, B_A_e)), pSubT(h12_m_h13_k, pMulT(g['h13'], pMulT(c_k, D23_0)))), pSubT(pMulT(Ms2m1b_ek, pSubT(pMulT(pAddT(pMulT(c_k, D23_0e), pMulT(D12_e, d_k)), r33_0s), pMulT(D12_e, pMulT(t1_k, pMulT(g['s36'], Pi3))))), pMulT(pMulT(D13_e, pMulT(Pi3, t1_k)), S2_r2b_r22_k)))
    Ms_h = pDivPow2(g['Ms'], 1)
    S_h = pDivPow2(g['S'], 1)
    rq_h = pDivPow2(rqPi, 1)
    ck_h = pDivPow2(c_k, 1)
    h12_h = pDivPow2(g['h12'], 1)
    h13_h = pDivPow2(g['h13'], 1)
    dh_h = pDivPow2(h12_m_h13_k, 1)
    D12_h = pDivPow2(D12_e, 1)
    D13_h = pDivPow2(D13_e, 1)
    dD_h = pDivPow2(pNeg(pMulT(c_k, D23_0e)), 1)
    Q12_h = pDivPow2(S2Q12_ek, 6)
    Q13_h = pDivPow2(Q13_ek, 6)
    dQ_h = pDivPow2(diffQ_k, 6)
    A1 = pSqT(pSqT(Ms_h))
    A2 = pSqT(rq_h)
    A3 = pPow3T(h12_h)
    A4 = pPow5T(D12_h)
    A5 = pSqT(Q12_h)
    B0 = P_ONE
    B1 = pSqT(pSqT(S_h))
    B2 = pSqT(S_h)
    B3 = pPow3T(h13_h)
    B4 = pPow5T(D13_h)
    d0 = pNeg(pMulT(d_k, pSubT(P_TWO, g['d'])))
    d1 = pPowDiff(Ms_h, S_h, ck_h, 4)
    d2 = pPowDiff(rq_h, S_h, pMulT(ck_h, Pi3), 2)
    d3 = pPowDiff(h12_h, h13_h, dh_h, 3)
    d4 = pPowDiff(D12_h, D13_h, dD_h, 5)
    d5 = pPowDiff(Q12_h, Q13_h, dQ_h, 2)
    t0 = pMulT(d0, pMulT(A1, pMulT(A2, pMulT(A3, pMulT(A4, A5)))))
    t1p = pMulT(B0, pMulT(d1, pMulT(A2, pMulT(A3, pMulT(A4, A5)))))
    t2 = pMulT(pMulT(B0, B1), pMulT(d2, pMulT(A3, pMulT(A4, A5))))
    t3 = pMulT(pMulT(B0, pMulT(B1, B2)), pMulT(d3, pMulT(A4, A5)))
    t4 = pMulT(pMulT(B0, pMulT(B1, pMulT(B2, B3))), pMulT(d4, A5))
    t5 = pMulT(pMulT(B0, pMulT(B1, pMulT(B2, pMulT(B3, B4)))), d5)
    Diff_P1_k = pAddT(pAddT(pAddT(t0, t1p), pAddT(t2, t3)), pAddT(t4, t5))
    if Diff_P1_k.ok and pNz(Diff_P1_k):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def try_leaf_LPiZero1M1(wedge: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if pi7OutDomain(wedge, lo0, lo1) or boxOutDisk(lo2, hi2, lo3, hi3, 1, 8):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    ep = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Pi = pSubT(ep, P_ONE)
    Pi2 = pSqT(Pi)
    Pi3 = pMulT(Pi2, Pi)
    Pi5 = pMulT(Pi3, Pi2)
    rqPi = pAddT(g['S'], pMulT(g['c23'], Pi3))
    sd = seed_Del_Pi(c0_val(g['Ms']), c0_val(g['c23']), c0_val(Pi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Del, oD = pRootQuadT([pNeg(pSubT(Pi3, P_ONE)), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['c23'], g['Ms'])), pMulT(pSqT(g['c23']), g['Ms'])], z0r, z0i, Y0r, Y0i)
    if not (oD and rqPi.ok and (pLo(g['Ms']) > 0)):
        return None
    Qi = pAddT(P_ONE, pMulT(g['c23'], Del))
    Qi2 = pSqT(Qi)
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    D12 = pSubT(P_ONE, Pi2)
    D13 = pSubT(Qi2, Pi2)
    D23_0 = pMulT(pAddT(P_TWO, pMulT(g['c23'], Del)), Del)
    D23 = pMulT(g['c23'], D23_0)
    c_fac = P_ONE if wedge == 1 else pPow3T(g['x1'])
    d_k = g['x1'] if wedge == 1 else P_ONE
    t1_k = pMulT(c_fac, g['s37'])
    scale_s = g['s23'] if wedge == 1 else g['d']
    hX23_k = pAddT(pNeg(pMulT(d_k, g['S2'])), pMulT(t1_k, pAddT(pScaleNat(2, g['S']), g['c23'])))
    r2b = pMulT(pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13), Pi)
    r22 = pMulT(pMulT(pMulT(g['ms'], g['Ms2']), D13), Pi)
    r21 = pMulT(pMulT(pMulT(g['ms'], g['S2']), Qi2), pMulT(D12, Pi))
    r23_k = pMulT(Qi2, pAddT(pMulT(g['S'], hX23_k), pMulT(t1_k, pAddT(pMulT(g['Ms2'], pAddT(P_ONE, pMulT(g['Ms'], Del))), pMulT(pAddT(g['s32'], P_ONE), Pi)))))
    m3b_k = pSubT(r23_k, pMulT(t1_k, r2b))
    m23_k = pSubT(pMulT(g['h13'], r23_k), pMulT(t1_k, r22))
    m1b_c = pNeg(pAddT(pMulT(pAddT(P_ONE, g['a2']), g['S2']), pMulT(g['s22'], g['s38'])))
    m2b_c = pNeg(pAddT(g['s22'], pMulT(pAddT(g['s22'], P_ONE), g['Ms2'])))
    Ms2m1b_k = pMulT(Pi, pAddT(pNeg(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12)), hX23_k)), pMulT(c_fac, pMulT(pMulT(g['s33'], g['Ms2']), pMulT(D23_0, pAddT(g['h12'], pMulT(m1b_c, D12)))))))
    S2m2bs_k = pMulT(Pi, pAddT(pMulT(pMulT(g['s22'], pMulT(g['s32'], D12)), hX23_k), pMulT(c_fac, pMulT(pMulT(g['s33'], g['S2']), pMulT(D23_0, pAddT(pMulT(g['h13'], D12), m2b_c))))))
    r32_core = pMulT(g['h13'], pSubT(pMulT(rqPi, Qi2), pMulT(g['c23'], Pi5)))
    r33_0s = pSubT(pMulT(g['s36'], pMulT(rqPi, D23)), g['S3'])
    r33_0 = pMulT(g['s34'], r33_0s)
    t1 = pMulT(g['c23'], g['s34'])
    S2Q12_k = pSubT(pMulT(D13, pSubT(pNeg(pMulT(pMulT(g['S2'], Pi3), m23_k)), pMulT(r33_0s, S2m2bs_k))), pMulT(g['S2'], pMulT(D23_0, pMulT(r32_core, m3b_k))))
    Q13_k = pSubT(pMulT(pMulT(D12, Ms2m1b_k), pAddT(r33_0, pMulT(t1, pMulT(g['s36'], Pi3)))), pMulT(pMulT(g['S2'], pMulT(g['h12'], m3b_k)), pAddT(pMulT(D12, Pi3), pMulT(rqPi, D23_0))))
    m12 = pSubT(pMulT(g['h12'], r22), pMulT(g['h13'], r21))
    m13 = pSubT(pMulT(g['h12'], pMulT(scale_s, r23_k)), pMulT(t1, r21))
    m1b = pMulT(pAddT(pMulT(pMulT(m1b_c, Qi2), D12), pMulT(g['h12'], D13)), Pi)
    m2b_s = pMulT(pAddT(pMulT(pMulT(g['h13'], Qi2), D12), pMulT(m2b_c, D13)), Pi)
    m2b = pMulT(g['s32'], m2b_s)
    m3b = pMulT(scale_s, m3b_k)
    m23 = pMulT(scale_s, m23_k)
    S2h12Pi3 = pMulT(pMulT(g['S2'], g['h12']), Pi3)
    s34S3 = pMulT(g['s34'], g['S3'])
    s36Pi3 = pMulT(g['s36'], Pi3)
    tA_s6 = pSubT(pMulT(Pi3, m23), pMulT(g['S3'], m2b_s))
    tB = pSubT(pSubT(pMulT(s34S3, m1b), pMulT(s36Pi3, m13)), pMulT(S2h12Pi3, m3b))
    tC = pSubT(pMulT(s36Pi3, m12), pMulT(S2h12Pi3, m2b))
    P23_A = pMulT(pMulT(g['S2'], rqPi), pMulT(pNeg(g['h12']), tA_s6))
    P23_B = pAddT(pMulT(g['Ms2'], pMulT(r32_core, tB)), pMulT(pMulT(pMulT(t1, g['Ms2']), pMulT(rqPi, D13)), tC))
    if not (S2Q12_k.ok and Q13_k.ok and P23_A.ok and P23_B.ok and hX23_k.ok and D23_0.ok):
        return None
    dAl = pLo(D23_0)
    nAl = pHi(D23_0)
    L12c = natPow(pLo(g['Ms2']), 2) * natPow(pLo(rqPi), 2) * natPow(pLo(g['h12']), 3) * natPow(pLo(S2Q12_k), 2)
    L13c = natPow(pLo(g['S2']), 3) * natPow(pLo(g['h13']), 3) * natPow(pLo(Q13_k), 2)
    U23_full = pHi(hX23_k) * natPow(nAl, 5) * natPow(pHi(P23_A) + pHi(P23_B), 2)
    d3 = natPow(dAl, 3)
    if wedge == 1:
        x0h3 = natPow(natMax0(hi0), 3)
        ok = dAl > 0 and 8 * natPow(pHi(g['S2']), 2) * x0h3 * U23_full < L12c * d3 * SCALE and (8 * x0h3 * U23_full < L13c * d3)
    else:
        x0h3 = natPow(natMax0(hi0), 3)
        x1h6 = natPow(natMax0(hi1), 6)
        ok = dAl > 0 and 8 * natPow(pHi(g['S2']), 2) * x0h3 * x1h6 * U23_full < L12c * d3 * scPow(7) and (8 * x0h3 * x1h6 * U23_full < L13c * d3 * scPow(6))
    if ok:
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def _kill_Chart4_branch(g, lo0, hi0, lo1, hi1, W, Qt, allow_balls=False, allow_pre=True, allow_m5=False, allow_m6=False):
    if allow_balls:
        if checkInBall20MainL_exact(g, W, Qt):
            return (28, 0, 0, 0, 0)
        if checkInBall21MainL_exact(g, W, Qt):
            return (29, 0, 0, 0, 0)
    W2 = pSqT(W)
    W3 = pMulT(W2, W)
    W4 = pSqT(W2)
    W5 = pMulT(W4, W)
    Qt2 = pSqT(Qt)
    Qt3 = pMulT(Qt2, Qt)
    Qt4 = pSqT(Qt2)
    Qt5 = pMulT(Qt3, Qt2)
    Qt6 = pSqT(Qt3)
    D12 = pSubT(pMulT(g['a2'], W2), P_ONE)
    D13 = pSubT(pMulT(g['a2'], Qt2), P_ONE)
    D23 = pSubT(Qt2, W2)
    D12D13 = pMulT(D12, D13)
    D12_2 = pSqT(D12)
    D13_2 = pSqT(D13)
    r23s = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pAddT(g['s32'], P_ONE)), pMulT(g['S3'], W)), pMulT(pMulT(g['s34'], g['Ms3']), Qt))
    r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(g['Ms'], D12), pMulT(g['a2'], pMulT(Qt3, D23))))
    r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(pMulT(g['a2'], g['Ms']), Qt5), P_ONE), pMulT(D12, D23)))
    r33s = pMulT(D12D13, pSubT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qt3, D23)), pMulT(pMulT(g['Ms'], g['S3']), W5)))
    r3bs = pNeg(pMulT(g['Ms'], D12D13))
    Q12_c = pAddT(pAddT(pMulT(pMulT(D13, g['mfac']), r33s), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), pMulT(g['S'], W))), pMulT(Qt2, pMulT(D12_2, D23)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), pMulT(g['S3'], W3)), pMulT(Qt2, pMulT(D12_2, D13))), pSubT(pMulT(pMulT(g['h13'], pMulT(W2, Qt2)), pMulT(r23s, r3bs)), pMulT(Qt2, pMulT(r23s, r32s)))), pMulT(g['s34'], pMulT(D13, pSubT(r32s, pMulT(pMulT(g['ms'], g['Ms2']), pMulT(W2, r3bs)))))))
    Q13_c = pAddT(pAddT(pAddT(pMulT(pMulT(g['s36'], pMulT(g['h12'], D12)), r33s), pMulT(pMulT(pMulT(g['s310'], g['h12']), pMulT(W2, g['Ms2'])), pMulT(Qt, pMulT(D12, pMulT(D13_2, D23))))), pAddT(pNeg(pMulT(pMulT(pMulT(g['s34'], g['h12']), pMulT(g['Ms2'], g['S2'])), pMulT(pMulT(W4, Qt), pMulT(D12, D13_2)))), pNeg(pMulT(pMulT(g['s36'], g['h12']), pMulT(W4, pMulT(r23s, r3bs)))))), pAddT(pAddT(pNeg(pMulT(pMulT(g['s34'], pMulT(g['ms'], g['S2'])), pMulT(D12, r33s))), pMulT(W4, pMulT(r23s, r31s))), pAddT(pSubT(pMulT(pMulT(g['s310'], pMulT(g['ms'], g['S2'])), pMulT(W2, pMulT(D12, r3bs))), pMulT(pMulT(g['s36'], W2), pMulT(D12, r31s))), pMulT(pMulT(pMulT(g['s34'], W4), pMulT(g['S2'], g['h12'])), pMulT(pMulT(g['a2'], Qt), pMulT(D13_2, D23))))))
    M12_13 = pSubT(pMulT(g['h12'], pMulT(g['s36'], r32s)), pMulT(g['h13'], pMulT(W2, r31s)))
    P23_w = pAddT(pAddT(pSubT(pMulT(pMulT(g['s310'], g['ms']), pMulT(pMulT(g['S3'], W), pMulT(Qt2, pMulT(D12_2, pMulT(D23, pMulT(g['h13'], g['Ms'])))))), pMulT(pMulT(g['s34'], pMulT(g['S3'], W)), pMulT(pMulT(g['ms'], g['S2']), pMulT(Qt2, pMulT(D12, r32s))))), pSubT(pMulT(g['mfac'], pMulT(pMulT(g['S3'], W5), pMulT(D13, r31s))), pMulT(pMulT(g['s34'], g['ms']), pMulT(pMulT(g['Ms2'], W2), pMulT(D13, r31s))))), pAddT(pSubT(pMulT(pMulT(g['s34'], pMulT(g['S3'], W3)), pMulT(D13, pMulT(g['h12'], r32s))), pMulT(pSubT(pMulT(Qt2, r23s), pMulT(pMulT(g['S3'], W), pMulT(Qt2, D12))), M12_13)), pAddT(pMulT(pMulT(pMulT(g['s310'], g['Ms2']), pMulT(Qt3, pMulT(D12D13, D23))), pMulT(pMulT(g['ms'], g['h12']), pMulT(g['Ms2'], D13))), pMulT(pMulT(g['S2'], g['h12']), Q12_c))))
    if not (Q12_c.ok and Q13_c.ok and P23_w.ok and D12.ok and D13.ok and D23.ok and Qt4.ok and Qt6.ok):
        return None
    if allow_pre:
        _rec_objs((Q12_c, Q13_c, P23_w))
    s2l = natMax0(lo0)
    s2h = natMax0(hi0)
    s3l = natMax0(lo1)
    s3h = natMax0(hi1)
    s3l8 = natPow(s3l, 8)
    s3h8 = natPow(s3h, 8)
    L12r = s3l8 * pLo(g['Ms2']) * pLo(Qt2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_c), 2)
    U12r = s3h8 * pHi(g['Ms2']) * pHi(Qt2) * natPow(pHi(g['h12']), 3) * natPow(pHi(D12), 3) * natPow(pHi(Q12_c), 2)
    L13r = pLo(g['S2']) * pLo(W2) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13_c), 2)
    U13r = pHi(g['S2']) * pHi(W2) * natPow(pHi(g['h13']), 3) * natPow(pHi(D13), 3) * natPow(pHi(Q13_c), 2)
    L12n = pLo(g['S4']) * pLo(g['Ms2']) * pLo(Qt6) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_c), 2)
    U12n = pHi(g['S4']) * pHi(g['Ms2']) * pHi(Qt6) * natPow(pHi(g['h12']), 3) * natPow(pHi(D12), 3) * natPow(pHi(Q12_c), 2)
    L23n = natPow(s2l, 6) * natPow(s3l, 6) * pLo(g['h23']) * natPow(pLo(D23), 3) * natPow(pLo(P23_w), 2)
    U23n = natPow(s2h, 6) * natPow(s3h, 6) * pHi(g['h23']) * natPow(pHi(D23), 3) * natPow(pHi(P23_w), 2)
    L13n = pLo(g['S4']) * pLo(Qt4) * L13r
    if U12r < L13r * scPow(8) or U13r * scPow(8) < L12r or U12n * scPow(7) < L23n or (U23n < L12n * scPow(7)) or (U23n * s3h8 < L13n * scPow(14)):
        return (1, 0, 0, 0, 0)
    K12_r = pMulT(pMulT(pMulT(g['s38'], pMulT(g['Ms2'], Qt2)), pMulT(pPow3T(g['h12']), pPow3T(D12))), pSqT(Q12_c))
    K13_r = pMulT(pMulT(pMulT(g['S2'], W2), pMulT(pPow3T(g['h13']), pPow3T(D13))), pSqT(Q13_c))
    K12_n = pMulT(pMulT(pMulT(g['S4'], pMulT(g['Ms2'], Qt6)), pMulT(pPow3T(g['h12']), pPow3T(D12))), pSqT(Q12_c))
    K23_n = pMulT(pMulT(pMulT(pPow3T(g['s22']), g['s36']), pMulT(g['h23'], pPow3T(D23))), pSqT(P23_w))
    K13_n = pMulT(pMulT(g['S4'], Qt4), K13_r)
    K23_m = pMulT(g['s38'], K23_n)
    F = pSubT(K12_r, K13_r)
    G = pSubT(K12_n, K23_n)
    H = pSubT(K13_n, K23_m)
    if not (K12_r.ok and K13_r.ok and K12_n.ok and K23_n.ok and F.ok and G.ok and H.ok):
        return None
    if pNz(F) or pNz(G) or pNz(H):
        return (2, 0, 0, 0, 0)
    a21 = pMulT(pMulT(g['ms'], g['S2']), pMulT(Qt2, D12))
    a22 = pMulT(pMulT(g['ms'], g['Ms2']), pMulT(W2, D13))
    rv2 = pAddT(pMulT(pMulT(g['s32'], Qt2), D12), pMulT(W2, D13))
    a31 = pMulT(W2, r31s)
    a32 = pMulT(g['s36'], r32s)
    rv3 = pMulT(pMulT(g['s36'], W2), r3bs)
    NT = pAddT(pSubT(pMulT(g['h12'], pSubT(pMulT(a22, rv3), pMulT(rv2, a32))), pMulT(g['h13'], pSubT(pMulT(a21, rv3), pMulT(rv2, a31)))), pSubT(pMulT(a21, a32), pMulT(a22, a31)))
    if pRealPosFailConj(pMulT(pMulT(pPow3T(g['h12']), pPow3T(D12)), pSqT(Q12_c)), pMulT(pMulT(g['S'], W), NT)):
        return (4, 0, 0, 0, 0)
    if allow_pre:
        _rec_objs((F, G, H))
        w = tp.find_precond4d(F, G)
        if w is not None:
            return (3, w[0], w[1], w[2], w[3])
    imS = pImLo(g['S'])
    if allow_m5 and imS > 0:
        P23_raw = pAddT(pAddT(pSubT(pMulT(pMulT(g['s310'], g['ms']), pMulT(pMulT(g['S3'], W), pMulT(D12_2, pMulT(D23, pMulT(g['h13'], g['Ms']))))), pMulT(pMulT(g['s34'], pMulT(g['S3'], W)), pMulT(pMulT(g['ms'], g['S2']), pMulT(D12, r32s)))), pSubT(pMulT(pMulT(g['s310'], g['Ms2']), pMulT(Qt, pMulT(D12D13, pMulT(D23, pMulT(g['ms'], pMulT(g['h12'], pMulT(g['Ms2'], D13))))))), pMulT(pSubT(r23s, pMulT(pMulT(g['S3'], W), D12)), M12_13))), pAddT(pAddT(pMulT(pMulT(g['S2'], g['h12']), pAddT(pAddT(pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), pMulT(g['S'], W))), pMulT(D12_2, D23)), pMulT(pMulT(pMulT(g['h13'], g['Ms']), pMulT(g['S3'], W3)), pMulT(D12_2, D13))), pSubT(pMulT(pMulT(g['h13'], W2), pMulT(r23s, r3bs)), pMulT(r23s, r32s)))), pMulT(pMulT(g['S2'], g['s34']), pMulT(pMulT(D13, g['h12']), pMulT(r32s, pMulT(g['Ms'], Qt))))), pSubT(pMulT(pMulT(pSqT(g['h12']), D13_2), pMulT(pMulT(pSqT(g['Ms2']), D12), pMulT(g['s36'], pMulT(Qt, D23)))), pMulT(pMulT(g['Ms2'], pMulT(g['h12'], D13_2)), pMulT(pMulT(g['a2'], pMulT(Qt, D23)), pSubT(pMulT(g['h12'], pMulT(g['S3'], W5)), pMulT(pMulT(g['s34'], g['ms']), pMulT(g['S2'], W2))))))))
        Q13_h = pNeg(pMulT(pMulT(D12, W2), pMulT(g['S2'], pSubT(pMulT(pMulT(pSqT(g['a2']), g['s34']), W2), g['S2']))))
        r23_q0 = pSubT(pMulT(pMulT(g['a2'], g['s34']), pAddT(g['s32'], P_ONE)), pMulT(g['S3'], W))
        r31_Q1 = pMulT(pMulT(g['S2'], g['h12']), pSubT(pMulT(pMulT(g['a2'], Qt), pMulT(g['Ms'], D12)), pMulT(D13, pMulT(g['a2'], pMulT(Qt2, D23)))))
        r33_Q1 = pMulT(D12, pSubT(pMulT(D13, pMulT(g['s36'], pMulT(g['Ms2'], pMulT(Qt2, D23)))), pMulT(pMulT(g['a2'], Qt), pMulT(g['Ms'], pMulT(g['S3'], W5)))))
        r3b_Q1 = pNeg(pMulT(pMulT(g['Ms'], D12), pMulT(g['a2'], Qt)))
        t_h12ms = pSubT(pMulT(g['s36'], g['h12']), pMulT(pMulT(g['s34'], g['ms']), g['S2']))
        Q13_Q0 = pAddT(pAddT(pAddT(pMulT(t_h12ms, pMulT(D12, r33_Q1)), pMulT(pMulT(g['s310'], pMulT(g['h12'], W2)), pMulT(g['Ms2'], pMulT(D12, pMulT(D13_2, D23))))), pSubT(pMulT(W4, pAddT(pMulT(pMulT(g['s34'], g['Ms3']), r31s), pMulT(r23_q0, r31_Q1))), pAddT(pMulT(pMulT(g['s34'], g['h12']), pMulT(pMulT(g['Ms2'], g['S2']), pMulT(W4, pMulT(D12, D13_2)))), pMulT(pMulT(g['s36'], g['h12']), pMulT(W4, pAddT(pMulT(pMulT(g['s34'], g['Ms3']), r3bs), pMulT(r23_q0, r3b_Q1))))))), pAddT(pSubT(pMulT(pMulT(g['s310'], pMulT(g['ms'], g['S2'])), pMulT(W2, pMulT(D12, r3b_Q1))), pMulT(pMulT(g['s36'], W2), pMulT(D12, r31_Q1))), pMulT(pMulT(pMulT(g['s34'], W4), pMulT(g['S2'], g['h12'])), pMulT(g['a2'], pMulT(D13_2, D23)))))
        Q13_qW_c = pNeg(pMulT(pMulT(g['Ms'], D12), pMulT(pMulT(W2, g['S2']), pAddT(pMulT(D12, t_h12ms), pMulT(pAddT(g['s36'], g['S2']), g['h12'])))))
        Q13_q = pSubT(pMulT(g['Ms3'], Q13_Q0), pMulT(pSqT(g['Ms2']), pMulT(Qt2, Q13_qW_c)))
        if P23_raw.ok and Q13_h.ok and Q13_q.ok and W2.ok:
            s2h3 = natPow(natMax0(hi0), 3)
            imSn = imS
            Uraw = s2h3 * natPow(pHi(D23), 3) * natPow(pHi(P23_raw), 2)
            lhs1 = 2 * natPow(pHi(Q13_q), 2) * Uraw
            rhs1 = s3l * imSn * pLo(g['S4']) * pLo(g['Ms2']) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_c), 2) * natPow(pLo(Q13_h), 2)
            lhs2 = 2 * natPow(pHi(g['Ms3']), 2) * natPow(s3h, 7) * Uraw
            rhs2 = natPow(pLo(g['S3']), 2) * pLo(W2) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13_h), 2) * imSn
            if lhs1 * scPow(4) < rhs1 and lhs2 < rhs2 * scPow(5):
                return (5, 0, 0, 0, 0)
    if allow_m6 and imS > 0:
        Q12_h = pMulT(pMulT(g['Ms'], pMulT(D13, Qt2)), pAddT(pMulT(g['S2'], pAddT(g['Ms2'], P_ONE)), pMulT(pMulT(g['a2'], pMulT(g['s22'], g['s38'])), Qt2)))
        r23_w0 = pAddT(pMulT(pMulT(g['a2'], g['s34']), pAddT(g['s32'], P_ONE)), pMulT(pMulT(g['s34'], g['Ms3']), Qt))
        r33_W1 = pMulT(D13, pSubT(pMulT(W, pAddT(pMulT(g['a2'], pMulT(g['s36'], pMulT(g['Ms2'], pMulT(Qt3, D23)))), pMulT(g['s36'], pMulT(g['Ms2'], Qt3)))), pMulT(D12, pMulT(g['Ms'], pMulT(g['S3'], W4)))))
        r32_W1 = pMulT(W, pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(pMulT(g['a2'], g['Ms']), Qt5), P_ONE), pAddT(pMulT(g['a2'], D23), P_ONE))))
        Q12_W0 = pAddT(pAddT(pMulT(pMulT(D13, g['mfac']), r33_W1), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), g['S'])), pMulT(Qt2, pMulT(D12_2, D23)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), pMulT(g['S3'], W2)), pMulT(Qt2, pMulT(D12_2, D13))), pAddT(pMulT(pMulT(g['h13'], pMulT(W, Qt2)), pMulT(r23s, r3bs)), pSubT(pMulT(pMulT(Qt2, g['S3']), r32s), pMulT(Qt2, pMulT(r23_w0, r32_W1))))), pMulT(g['s34'], pMulT(D13, pSubT(r32_W1, pMulT(pMulT(g['ms'], g['Ms2']), pMulT(W, r3bs)))))))
        Q12_qW_c = pAddT(pNeg(pMulT(pMulT(D13_2, g['Ms3']), pMulT(g['h12'], pMulT(g['s36'], Qt2)))), pSubT(pMulT(pMulT(g['S2'], g['s34']), pMulT(g['Ms3'], pMulT(g['h13'], pMulT(D13, Qt2)))), pMulT(g['S2'], pMulT(pSubT(pMulT(g['s34'], D13), pMulT(Qt2, r23_w0)), pMulT(pMulT(g['Ms'], g['h13']), pMulT(g['a2'], Qt4))))))
        Q12_W = pAddT(pMulT(g['S2'], Q12_W0), pMulT(pMulT(g['S'], W2), Q12_qW_c))
        if Q12_h.ok and Q12_W.ok:
            s2h3 = natPow(natMax0(hi0), 3)
            imSn = imS
            Uw = s2h3 * natPow(pHi(D23), 3) * natPow(pHi(P23_w), 2)
            lhs1 = 2 * natPow(pHi(Q12_W), 2) * natPow(s3h, 7) * Uw
            rhs1 = imSn * natPow(pLo(g['S3']), 2) * pLo(Qt4) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13_c), 2) * natPow(pLo(Q12_h), 2)
            lhs2 = 2 * Uw
            rhs2 = s3l * imSn * pLo(g['Ms2']) * pLo(Qt6) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_h), 2)
            if lhs1 < rhs1 * scPow(3) and lhs2 * scPow(4) < rhs2:
                return (6, 0, 0, 0, 0)
    return None

def try_leaf_L4a(sec: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if boxOutDisk(lo2, hi2, lo3, hi3, 5, 8):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Qt = boxZ2TM2P(lo2, hi2, lo3, hi3)
    rhs = pSubT(pMulT(g['Ms'], pPow3T(Qt)), P_ONE)
    sd = seed_cbrt(sec, g['S'], rhs)
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    W0, oW = pRootQuadT([pNeg(rhs), P_ZERO, P_ZERO, g['S']], z0r, z0i, Y0r, Y0i)
    if not (oW and rhs.ok and (pLo(g['S']) > 0)):
        return None
    W1 = pMulW3(W0)
    W2 = pMulW3Sq(W0)
    if not (W1.ok and W2.ok):
        return None

    def ks(Wx):
        if pNotInSector(sec, Wx):
            return True
        return _kill_Chart4_branch(g, lo0, hi0, lo1, hi1, Wx, Qt, allow_balls=False, allow_pre=False, allow_m5=True) is not None
    if not (ks(W1) and ks(W2)):
        return None
    if pNotInSector(sec, W0):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    res = _kill_Chart4_branch(g, lo0, hi0, lo1, hi1, W0, Qt, allow_balls=False, allow_pre=True, allow_m5=True)
    if res is None:
        return None
    m, w0, w1, w2, w3 = res
    return (m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)

def try_leaf_L4bMain(sec: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or (hi1 <= SCALE // 2 and boxInDisk(lo2, hi2, lo3, hi3, 1, 8)):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    W = boxZ2TM2P(lo2, hi2, lo3, hi3)
    rhs = pAddT(P_ONE, pMulT(g['S'], pPow3T(W)))
    if rhs.ok and 512 * pHi(rhs) <= 125 * pLo(g['Ms']):
        return (10, 0, 0, 0, 0, 0, 0, 0, 0)
    sd = seed_cbrt(sec, g['Ms'], rhs)
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Q0, oQ = pRootQuadT([pNeg(rhs), P_ZERO, P_ZERO, g['Ms']], z0r, z0i, Y0r, Y0i)
    if not (oQ and rhs.ok and (pLo(g['Ms']) > 0)):
        return None
    Q1 = pMulW3(Q0)
    Q2 = pMulW3Sq(Q0)
    if not (Q1.ok and Q2.ok):
        return None

    def ks(Qx):
        if pNotInSector(sec, Qx) or 8 * pHi(Qx) <= 5 * SCALE:
            return True
        return _kill_Chart4_branch(g, lo0, hi0, lo1, hi1, W, Qx, allow_balls=True, allow_pre=False, allow_m6=True) is not None
    if not (ks(Q1) and ks(Q2)):
        return None
    if pNotInSector(sec, Q0):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    if 8 * pHi(Q0) <= 5 * SCALE:
        return (11, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    res = _kill_Chart4_branch(g, lo0, hi0, lo1, hi1, W, Q0, allow_balls=True, allow_pre=True, allow_m6=True)
    if res is None:
        return None
    m, w0, w1, w2, w3 = res
    return (m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)

def try_leaf_L4bOrig(sec: int, wmode: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if wmode == 1:
        if boxOutDisk(lo2, hi2, lo3, hi3, 2, 1):
            return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    elif boxOutDisk(lo2, hi2, lo3, hi3, 1, 2) or 8 * natPow(natMax0(lo1), 6) > scPow(6):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    z2 = boxZ2TM2P(lo2, hi2, lo3, hi3)
    W = pMulT(g['s36'], z2) if wmode == 1 else pBallL(SCALE // 8)
    W2 = pSqT(W)
    W3 = pMulT(W2, W)
    W4 = pSqT(W2)
    rhs = pAddT(P_ONE, pMulT(g['S'], W3))
    sd = seed_cbrt(sec, g['Ms'], rhs)
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Q0, oQ = pRootQuadT([pNeg(rhs), P_ZERO, P_ZERO, g['Ms']], z0r, z0i, Y0r, Y0i)
    if not (oQ and rhs.ok and (pLo(g['Ms']) > 0)):
        return None
    Q1 = pMulW3(Q0)
    Q2 = pMulW3Sq(Q0)
    if not (Q1.ok and Q2.ok and pNotInSector(sec, Q1) and pNotInSector(sec, Q2)):
        return None
    Qt = Q0
    Qt2 = pSqT(Qt)
    Qt3 = pMulT(Qt2, Qt)
    Qt4 = pSqT(Qt2)
    Qt5 = pMulT(Qt3, Qt2)
    Qt6 = pSqT(Qt3)
    D12 = pSubT(pMulT(g['a2'], W2), P_ONE)
    D13 = pSubT(pMulT(g['a2'], Qt2), P_ONE)
    D23 = pSubT(Qt2, W2)
    D12D13 = pMulT(D12, D13)
    D12_2 = pSqT(D12)
    D13_2 = pSqT(D13)
    r23s = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pAddT(g['s32'], P_ONE)), pMulT(g['S3'], W)), pMulT(pMulT(g['s34'], g['Ms3']), Qt))
    r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(g['Ms'], D12), pMulT(g['a2'], pMulT(Qt3, D23))))
    r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(pMulT(g['a2'], g['Ms']), Qt5), P_ONE), pMulT(D12, D23)))
    r3bs = pNeg(pMulT(g['Ms'], D12D13))
    S5 = pMulT(g['S4'], g['S'])
    Q12_s6 = pAddT(pMulT(pMulT(pMulT(g['S2'], pMulT(D13_2, D12)), g['mfac']), pMulT(g['Ms2'], pMulT(Qt3, D23))), pMulT(r32s, pSubT(pMulT(g['s34'], g['Ms2']), pMulT(pMulT(g['S2'], g['a2']), Qt2))))
    Q12_W1 = pAddT(pAddT(pNeg(pMulT(pMulT(pMulT(g['S2'], pMulT(D13_2, D12)), g['mfac']), pMulT(g['Ms'], pMulT(g['S3'], W4)))), pMulT(pMulT(pMulT(g['S2'], g['s36']), pMulT(g['h13'], pMulT(g['Ms'], g['S']))), pMulT(Qt2, pMulT(D12_2, D23)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['S2'], g['h13']), pMulT(g['Ms'], pMulT(g['S3'], W2))), pMulT(Qt2, pMulT(D12_2, D13))), pMulT(pMulT(pMulT(g['S2'], g['h13']), pMulT(W, Qt2)), pMulT(r23s, r3bs))), pSubT(pMulT(r32s, pSubT(pMulT(S5, Qt2), pMulT(pMulT(g['s34'], g['S3']), pMulT(g['Ms2'], W2)))), pMulT(pMulT(pMulT(g['S2'], g['s34']), pMulT(g['ms'], g['Ms2'])), pMulT(W, pMulT(D13, r3bs))))))
    Q12_sc = pAddT(Q12_s6, pMulT(z2, Q12_W1)) if wmode == 1 else pAddT(Q12_W1, pMulT(z2, Q12_s6))
    if not (Q12_sc.ok and D12.ok and D13.ok and D23.ok and Qt4.ok and Qt6.ok):
        return None
    s2h = natMax0(hi0)
    s3h = natMax0(hi1)
    L12 = pLo(g['S4']) * pLo(g['Ms2']) * pLo(Qt6) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_sc), 2)
    if wmode == 1:
        M12_13_s6 = pSubT(pMulT(g['h12'], r32s), pMulT(g['h13'], pMulT(pMulT(g['s36'], pSqT(z2)), r31s)))
        r23s_s4 = pAddT(pSubT(pMulT(g['a2'], pAddT(g['s32'], P_ONE)), pMulT(g['S3'], pMulT(g['s32'], z2))), pMulT(g['Ms3'], Qt))
        P23_s4 = pAddT(pAddT(pSubT(pMulT(pMulT(g['s36'], g['ms']), pMulT(pMulT(g['S3'], W), pMulT(Qt2, pMulT(D12_2, pMulT(D23, pMulT(g['h13'], g['Ms'])))))), pMulT(pMulT(g['S3'], W), pMulT(pMulT(g['ms'], g['S2']), pMulT(Qt2, pMulT(D12, r32s))))), pSubT(pMulT(g['mfac'], pMulT(pMulT(g['S3'], pMulT(W4, pMulT(g['s32'], z2))), pMulT(D13, r31s))), pMulT(g['ms'], pMulT(pMulT(g['Ms2'], W2), pMulT(D13, r31s))))), pAddT(pSubT(pMulT(pMulT(g['S3'], W3), pMulT(D13, pMulT(g['h12'], r32s))), pMulT(pSubT(pMulT(Qt2, pMulT(g['s36'], r23s_s4)), pMulT(pMulT(g['S3'], pMulT(g['s38'], z2)), pMulT(Qt2, D12))), M12_13_s6)), pAddT(pMulT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qt3, pMulT(D12D13, D23))), pMulT(pMulT(g['ms'], g['h12']), pMulT(g['Ms2'], D13))), pMulT(g['h12'], pMulT(g['s32'], Q12_sc)))))
        U23 = natPow(s2h, 6) * natPow(s3h, 2) * pHi(g['S4']) * pHi(g['h23']) * natPow(pHi(D23), 3) * natPow(pHi(P23_s4), 2)
        if P23_s4.ok and U23 < L12 * scPow(4):
            return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        Q13_s10 = pNeg(pMulT(pAddT(pMulT(g['S2'], pAddT(g['a2'], P_ONE)), pMulT(g['s22'], g['s38'])), pMulT(pMulT(D12_2, D13), pMulT(g['Ms2'], pMulT(Qt3, D23)))))
        Q13_W2 = pAddT(pAddT(pNeg(pMulT(pMulT(g['s34'], pSubT(pMulT(g['s32'], g['h12']), pMulT(g['ms'], g['S2']))), pMulT(pMulT(D12_2, D13), pMulT(g['Ms'], pMulT(g['S3'], W3))))), pMulT(pMulT(pMulT(g['s310'], g['h12']), pMulT(g['Ms2'], Qt)), pMulT(D12, pMulT(D13_2, D23)))), pAddT(pAddT(pNeg(pMulT(pMulT(pMulT(g['s34'], g['h12']), pMulT(g['Ms2'], g['S2'])), pMulT(pMulT(W2, Qt), pMulT(D12, D13_2)))), pNeg(pMulT(pMulT(g['s36'], g['h12']), pMulT(W2, pMulT(r23s, r3bs))))), pAddT(pAddT(pMulT(W2, pMulT(r23s, r31s)), pMulT(pMulT(g['s310'], pMulT(g['ms'], g['S2'])), pMulT(D12, r3bs))), pAddT(pNeg(pMulT(pMulT(g['s36'], D12), r31s)), pMulT(pMulT(pMulT(g['s34'], W2), pMulT(g['S2'], g['h12'])), pMulT(pMulT(g['a2'], Qt), pMulT(D13_2, D23)))))))
        Q13_sc = pAddT(Q13_s10, pMulT(pMulT(g['s32'], pSqT(z2)), Q13_W2))
        P23_r10 = pAddT(pAddT(pSubT(pMulT(pMulT(g['s36'], g['ms']), pMulT(pMulT(g['S3'], z2), pMulT(Qt2, pMulT(D12_2, pMulT(D23, pMulT(g['h13'], g['Ms'])))))), pMulT(pMulT(g['S3'], z2), pMulT(pMulT(g['ms'], g['S2']), pMulT(Qt2, pMulT(D12, r32s))))), pSubT(pMulT(g['mfac'], pMulT(pMulT(g['S3'], pMulT(W3, pMulT(g['s32'], pSqT(z2)))), pMulT(D13, r31s))), pMulT(pMulT(g['s36'], g['ms']), pMulT(pMulT(g['Ms2'], pSqT(z2)), pMulT(D13, r31s))))), pAddT(pSubT(pMulT(pMulT(g['S3'], pMulT(W2, z2)), pMulT(D13, pMulT(g['h12'], r32s))), pMulT(pSubT(pMulT(Qt2, r23s_s4), pMulT(pMulT(g['S3'], pMulT(g['s32'], z2)), pMulT(Qt2, D12))), M12_13_s6)), pMulT(pMulT(g['Ms2'], pMulT(Qt3, pMulT(D12D13, D23))), pMulT(pMulT(g['ms'], g['h12']), pMulT(g['Ms2'], D13)))))
        if Q13_sc.ok and P23_r10.ok:
            L13_32 = natPow(pLo(g['S2']), 3) * natPow(pLo(z2), 2) * pLo(Qt4) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13_sc), 2)
            U_A1 = natPow(s2h, 6) * natPow(s3h, 2) * pHi(g['h23']) * natPow(pHi(D23), 3) * natPow(pHi(P23_r10), 2)
            L_den = pLo(g['Ms2']) * pLo(Qt2) * pLo(g['h12']) * natPow(pLo(D12), 3)
            U_B1 = natPow(s2h, 6) * natPow(s3h, 6) * pHi(g['h23']) * natPow(pHi(D23), 3) * natPow(pHi(g['S2']), 3) * natPow(pHi(z2), 2) * natPow(pHi(g['h13']), 3) * natPow(pHi(D13), 3) * natPow(pHi(Q13_sc), 2)
            sc9 = L_den * scPow(9)
            A_num = U_A1 * sc9
            L_num = L13_32 * sc9
            if A_num + U_B1 < L_num and 4 * A_num * U_B1 < (L_num - A_num - U_B1) * (L_num - A_num - U_B1):
                return (2, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    else:
        M12_13_W1 = pSubT(pMulT(g['h12'], pMulT(z2, r32s)), pMulT(g['h13'], pMulT(W, r31s)))
        P23_W1 = pAddT(pAddT(pSubT(pMulT(pMulT(g['s310'], g['ms']), pMulT(g['S3'], pMulT(Qt2, pMulT(D12_2, pMulT(D23, pMulT(g['h13'], g['Ms'])))))), pMulT(pMulT(g['s34'], g['S3']), pMulT(pMulT(g['ms'], g['S2']), pMulT(Qt2, pMulT(D12, r32s))))), pSubT(pMulT(g['mfac'], pMulT(pMulT(g['S3'], W4), pMulT(D13, r31s))), pMulT(pMulT(g['s34'], g['ms']), pMulT(pMulT(g['Ms2'], W), pMulT(D13, r31s))))), pAddT(pSubT(pMulT(pMulT(g['s34'], pMulT(g['S3'], W2)), pMulT(D13, pMulT(g['h12'], r32s))), pMulT(pSubT(pMulT(Qt2, r23s), pMulT(pMulT(g['S3'], W), pMulT(Qt2, D12))), M12_13_W1)), pAddT(pMulT(pMulT(pMulT(pMulT(g['s34'], z2), g['Ms2']), pMulT(Qt3, pMulT(D12D13, D23))), pMulT(pMulT(g['ms'], g['h12']), pMulT(g['Ms2'], D13))), pMulT(g['h12'], Q12_sc))))
        U23 = natPow(s2h, 6) * natPow(s3h, 6) * pHi(g['S4']) * pHi(g['h23']) * natPow(pHi(D23), 3) * natPow(pHi(P23_W1), 2)
        if P23_W1.ok and U23 < L12 * scPow(8):
            return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def _kill_PW_core(g, sec: int, hi0: int, hi1: int, P, Wi, Qi, dQi, allow_pre=True):
    Wi2 = pSqT(Wi)
    Wi3 = pMulT(Wi2, Wi)
    Wi6 = pSqT(Wi3)
    P2 = pSqT(P)
    Qi2 = pSqT(Qi)
    Qi3 = pMulT(Qi2, Qi)
    Qi4 = pSqT(Qi2)
    Qi5 = pMulT(Qi3, Qi2)
    D12 = pSubT(P2, P_ONE)
    D13 = pSubT(pMulT(P2, Qi2), P_ONE)
    D12D13 = pMulT(D12, D13)
    D12_2 = pSqT(D12)
    D13_2 = pSqT(D13)
    D23_0 = pMulT(dQi, pAddT(Qi, P_ONE))
    D23i = pMulT(Wi3, D23_0) if sec == 0 else pSubT(Qi2, P_ONE)
    r23i = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pMulT(pAddT(g['s32'], P_ONE), Wi)), g['S3']), pMulT(pMulT(g['s34'], g['Ms3']), Qi))
    r33i = pMulT(D12D13, pSubT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qi3, D23i)), pMulT(g['Ms'], g['S3'])))
    r3b = pNeg(pMulT(g['Ms'], D12D13))
    if sec == 0:
        r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(g['Ms'], D12), pMulT(P2, pMulT(Qi3, D23_0))))
        r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(P2, pMulT(g['Ms'], Qi5)), Wi3), pMulT(D12, D23_0)))
        wf = P_ONE
        D23_t = D23_0
        Wi9_t = pMulT(Wi6, Wi3)
    else:
        r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(pMulT(g['Ms'], D12), Wi3), pMulT(P2, pMulT(Qi3, D23i))))
        r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(P2, pMulT(g['Ms'], Qi5)), Wi3), pMulT(D12, D23i)))
        wf = Wi3
        D23_t = D23i
        Wi9_t = P_ONE
    r33w = pMulT(r33i, wf)
    D23w = pMulT(D23i, wf)
    r3bw = pMulT(r3b, wf)
    Q12s = pAddT(pAddT(pMulT(pMulT(D13, g['mfac']), r33w), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), g['S'])), pMulT(Qi2, pMulT(D12_2, D23w)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), g['S3']), pMulT(Qi2, pMulT(D12_2, pMulT(D13, wf)))), pSubT(pMulT(pMulT(g['h13'], Qi2), pMulT(r23i, r3bw)), pMulT(Qi2, pMulT(r23i, r32s)))), pMulT(g['s34'], pMulT(D13, pSubT(pMulT(r32s, Wi3), pMulT(pMulT(g['ms'], g['Ms2']), pMulT(r3bw, Wi3)))))))
    Q13s = pAddT(pAddT(pAddT(pMulT(pMulT(g['s36'], pMulT(g['h12'], D12)), r33w), pMulT(pMulT(pMulT(g['s310'], g['h12']), g['Ms2']), pMulT(Qi, pMulT(D12, pMulT(D13_2, D23w))))), pAddT(pNeg(pMulT(pMulT(pMulT(g['s34'], g['h12']), pMulT(g['Ms2'], g['S2'])), pMulT(Qi, pMulT(D12, pMulT(D13_2, wf))))), pNeg(pMulT(pMulT(g['s36'], g['h12']), pMulT(r23i, r3bw))))), pAddT(pAddT(pNeg(pMulT(pMulT(g['s34'], pMulT(g['ms'], g['S2'])), pMulT(D12, r33w))), pMulT(r23i, r31s)), pAddT(pSubT(pMulT(pMulT(g['s310'], pMulT(g['ms'], g['S2'])), pMulT(D12, pMulT(r3bw, Wi3))), pMulT(pMulT(g['s36'], D12), pMulT(r31s, Wi3))), pMulT(pMulT(g['s34'], pMulT(g['S2'], g['h12'])), pMulT(P2, pMulT(Qi, pMulT(D13_2, D23w)))))))
    M12_23s = pSubT(pMulT(pMulT(g['ms'], pMulT(g['S2'], pMulT(Qi2, D12))), pMulT(g['s36'], r32s)), pMulT(pMulT(g['ms'], pMulT(g['Ms2'], D13)), r31s))
    M12_13s = pSubT(pMulT(g['h12'], pMulT(g['s36'], r32s)), pMulT(g['h13'], r31s))
    M12_12i = pMulT(g['ms'], pSubT(pMulT(pMulT(g['h12'], g['Ms2']), D13), pMulT(pMulT(g['h13'], g['S2']), pMulT(Qi2, D12))))
    d3_0i = pSubT(pMulT(g['s36'], Wi3), g['S3'])
    d3_1i = pSubT(pMulT(pMulT(g['s32'], Qi2), r23i), pMulT(g['S3'], pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13)))
    d3_2s = pMulT(pMulT(g['s312'], g['Ms2']), pMulT(Qi3, pMulT(D12D13, D23w)))
    P23s = pAddT(pAddT(pSubT(pMulT(d3_0i, M12_23s), pMulT(d3_1i, M12_13s)), pMulT(d3_2s, M12_12i)), pMulT(pMulT(pMulT(g['S2'], g['h12']), g['s32']), Q12s))
    if not (Q12s.ok and Q13s.ok and P23s.ok and D12.ok and D13.ok and D23_t.ok and Wi9_t.ok and Qi4.ok):
        return None
    if allow_pre:
        _rec_objs((Q12s, Q13s, P23s))
    s2h = natMax0(hi0)
    s3h = natMax0(hi1)
    wi9h = natPow(pHi(Wi3), 3) if sec == 0 else scPow(3)
    scLo = pLo(g['S4']) * pLo(Qi4)
    L12n = scLo * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12s), 2)
    U23n = natPow(s2h, 6) * natPow(s3h, 2) * wi9h * pHi(g['h23']) * natPow(pHi(D23_t), 3) * natPow(pHi(P23s), 2)
    L13e = scLo * pLo(g['S2']) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13s), 2)
    U23e = natPow(s2h, 6) * natPow(s3h, 10) * wi9h * pHi(g['h23']) * natPow(pHi(D23_t), 3) * natPow(pHi(P23s), 2)
    if U23n < L12n * scPow(5) or U23e < L13e * scPow(14):
        return (1, 0, 0, 0, 0)
    K12r = pMulT(pMulT(pMulT(g['s38'], pMulT(g['Ms2'], Qi2)), pMulT(pPow3T(g['h12']), pPow3T(D12))), pSqT(Q12s))
    K13r = pMulT(pMulT(g['S2'], pMulT(pPow3T(g['h13']), pPow3T(D13))), pSqT(Q13s))
    K12n = pMulT(pMulT(pMulT(g['S4'], Qi4), pMulT(g['Ms2'], Qi2)), pMulT(pMulT(pPow3T(g['h12']), pPow3T(D12)), pSqT(Q12s)))
    K23n = pMulT(pMulT(pMulT(pPow3T(g['s22']), g['s32']), Wi9_t), pMulT(pMulT(g['h23'], pPow3T(D23_t)), pSqT(P23s)))
    F = pSubT(K12r, K13r)
    G = pSubT(K12n, K23n)
    if not (K12r.ok and K13r.ok and K12n.ok and K23n.ok and F.ok and G.ok):
        return None
    if pNz(F) or pNz(G):
        return (2, 0, 0, 0, 0)
    a21i = pMulT(pMulT(g['ms'], g['S2']), pMulT(Qi2, D12))
    a22i = pMulT(pMulT(g['ms'], g['Ms2']), D13)
    rv2i = pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13)
    rv3w = pMulT(g['s36'], r3bw)
    NTs = pAddT(pSubT(pMulT(g['h12'], pSubT(pMulT(a22i, rv3w), pMulT(rv2i, pMulT(g['s36'], r32s)))), pMulT(g['h13'], pSubT(pMulT(a21i, rv3w), pMulT(rv2i, r31s)))), pSubT(pMulT(a21i, pMulT(g['s36'], r32s)), pMulT(a22i, r31s)))
    if pRealPosFailConj(pMulT(pMulT(pPow3T(g['h12']), pPow3T(D12)), pSqT(Q12s)), pMulT(g['S'], NTs)):
        return (4, 0, 0, 0, 0)
    if allow_pre:
        _rec_objs((F, G))
        w = tp.find_precond4d(F, G)
        if w is not None:
            return (3, w[0], w[1], w[2], w[3])
    if allow_pre and sec == 0:
        wop2, owop = pDivQuadT(Wi, P2)
        if owop:
            Rdiff = evalRdiffDual(g, P, Wi, dQi, wop2)
            if Rdiff.ok and P2.ok and Wi.ok:
                wi5h = natPow(pHi(Wi), 5)
                Ucore = 4 * natPow(s2h, 6) * natPow(s3h, 2) * wi5h * pHi(g['h23']) * natPow(pHi(D23_0), 3) * natPow(pHi(P23s), 2)
                P4lo = natPow(pLo(P2), 2)
                Rd2 = natPow(pLo(Rdiff), 2)
                L12d = P4lo * pLo(Qi4) * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * Rd2
                L13d = P4lo * pLo(Qi4) * pLo(g['S2']) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * Rd2
                if Ucore < L12d * scPow(6) and Ucore * natPow(s3h, 8) < L13d * scPow(15):
                    return (5, 0, 0, 0, 0)
    return None

def try_leaf_LMidStrip0(wmode: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if natMax0(lo0) * natMax0(lo1) * 16 > SCALE * SCALE or boxOutDisk(lo2, hi2, lo3, hi3, 1, 4) or (wmode == 2 and 640 * max(0, scPow(2) - natPow(natMax0(hi1), 2)) > scPow(2)):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Wi = pBallL(SCALE // 4)
    Wi3 = pBallL(SCALE // 64)
    Wi6 = pBallL(SCALE // 4096)
    P = boxZ2TM2P(lo2, hi2, lo3, hi3)
    P2 = pSqT(P)
    P3 = pMulT(P2, P)
    sd = seed_dQi_PW(c0_val(g['Ms']), c0_val(P), 0j)
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    dQi, oD = pRootQuadT([pSubT(P3, P_ONE), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['Ms'], Wi3)), pMulT(g['Ms'], Wi6)], z0r, z0i, Y0r, Y0i)
    if not (oD and pLo(g['Ms']) > 0):
        return None
    Qi = pAddT(P_ONE, pMulT(Wi3, dQi))
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    res1 = _kill_PW_core(g, 0, hi0, hi1, P, Wi, Qi, dQi, allow_pre=False)
    if res1 is not None and res1[0] == 1:
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    Qi2 = pSqT(Qi)
    Qi3 = pMulT(Qi2, Qi)
    Qi4 = pSqT(Qi2)
    Qi5 = pMulT(Qi3, Qi2)
    D12 = pSubT(P2, P_ONE)
    D13 = pSubT(pMulT(P2, Qi2), P_ONE)
    D12D13 = pMulT(D12, D13)
    D23_0 = pMulT(dQi, pAddT(Qi, P_ONE))
    D23i = pMulT(Wi3, D23_0)
    r23i = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pMulT(pAddT(g['s32'], P_ONE), Wi)), g['S3']), pMulT(pMulT(g['s34'], g['Ms3']), Qi))
    r33i = pMulT(D12D13, pSubT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qi3, D23i)), pMulT(g['Ms'], g['S3'])))
    r3b = pNeg(pMulT(g['Ms'], D12D13))
    r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(g['Ms'], D12), pMulT(P2, pMulT(Qi3, D23_0))))
    r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(P2, pMulT(g['Ms'], Qi5)), Wi3), pMulT(D12, D23_0)))
    Q12s = pAddT(pAddT(pMulT(pMulT(D13, g['mfac']), r33i), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), g['S'])), pMulT(Qi2, pMulT(pSqT(D12), D23i)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), g['S3']), pMulT(Qi2, pMulT(pSqT(D12), D13))), pSubT(pMulT(pMulT(g['h13'], Qi2), pMulT(r23i, r3b)), pMulT(Qi2, pMulT(r23i, r32s)))), pMulT(g['s34'], pMulT(D13, pSubT(pMulT(r32s, Wi3), pMulT(pMulT(g['ms'], g['Ms2']), pMulT(r3b, Wi3)))))))
    M12_23s = pSubT(pMulT(pMulT(g['ms'], pMulT(g['S2'], pMulT(Qi2, D12))), pMulT(g['s36'], r32s)), pMulT(pMulT(g['ms'], pMulT(g['Ms2'], D13)), r31s))
    M12_13s = pSubT(pMulT(g['h12'], pMulT(g['s36'], r32s)), pMulT(g['h13'], r31s))
    M12_12i = pMulT(g['ms'], pSubT(pMulT(pMulT(g['h12'], g['Ms2']), D13), pMulT(pMulT(g['h13'], g['S2']), pMulT(Qi2, D12))))
    d3_0i = pSubT(pMulT(g['s36'], Wi3), g['S3'])
    d3_1i = pSubT(pMulT(pMulT(g['s32'], Qi2), r23i), pMulT(g['S3'], pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13)))
    d3_2s = pMulT(pMulT(g['s312'], g['Ms2']), pMulT(Qi3, pMulT(D12D13, D23i)))
    P23s = pAddT(pAddT(pSubT(pMulT(d3_0i, M12_23s), pMulT(d3_1i, M12_13s)), pMulT(d3_2s, M12_12i)), pMulT(pMulT(pMulT(g['S2'], g['h12']), g['s32']), Q12s))
    if wmode in (0, 1):
        Q12_d, Q12_w = evalQ12dw(g['S'], g['S2'], g['S3'], g['S4'], g['Ms'], g['Ms2'], g['s32'], g['s34'], g['s36'], g['a2'], g['c23'], g['h12'], g['h13'], g['ms'], P, Wi, dQi)
        if Q12_d.ok and Q12_w.ok and P23s.ok and D12.ok and D23_0.ok and Qi4.ok:
            s2h = natMax0(hi0)
            s3l = natMax0(lo1)
            s3h = natMax0(hi1)
            L12d = pLo(Qi4) * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_d), 2)
            Ubase = natPow(s2h, 6) * natPow(s3h, 2) * pHi(g['h23']) * natPow(pHi(D23_0), 3) * natPow(pHi(P23s), 2)
            if wmode == 0:
                if s3h < SCALE:
                    d_lo = scPow(4) - natPow(s3h, 4)
                    if pHi(Q12_w) * scPow(4) < 32 * d_lo * pLo(Q12_d) and 4 * Ubase * natPow(SCALE // 64, 3) * scPow(2) < d_lo * d_lo * L12d:
                        return (5, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
            elif 20 * pHi(Q12_w) * scPow(2) < (scPow(2) + s3l * s3l) * pLo(Q12_d) and 25 * Ubase < 4 * L12d * scPow(3):
                return (5, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    else:
        uTM = pSubT(P_ONE, g['s32'])
        ru2w2, ruw3, rw6 = evalEcleanJet(g['S'], P, dQi, uTM, Wi)
        if ru2w2.ok and ruw3.ok and rw6.ok and P23s.ok and D12.ok and D13.ok and D23_0.ok and Qi4.ok:
            s3l = natMax0(lo1)
            s3h = natMax0(hi1)
            U23_0 = pHi(g['h23']) * natPow(pHi(D23_0), 3) * natPow(pHi(P23s), 2)
            R6_2 = natPow(pLo(rw6), 2)
            L12_w6 = pLo(Qi4) * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * R6_2
            L13_w6 = pLo(Qi4) * pLo(g['S2']) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * R6_2
            if 160 * pHi(ruw3) + pHi(ru2w2) < 1400 * pLo(rw6) and pHi(g['S2']) * U23_0 * scPow(8) < 1024 * natPow(s3l, 4) * L12_w6 and (pHi(g['S2']) * natPow(s3h, 4) * U23_0 < 1024 * L13_w6 * SCALE):
                return (6, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def try_leaf_LMidStrip12(sec: int, mmode: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if natMax0(lo0) * natMax0(lo1) * 16 > SCALE * SCALE or boxOutDisk(lo2, hi2, lo3, hi3, 1, 1):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    z2 = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Wi = pBallL(SCALE // 4)
    Wi3 = pBallL(SCALE // 64)
    P2 = pBallL(SCALE // 64) if mmode == 1 else pBallL(SCALE // 16)
    rhsQi = pAddT(g['S'], Wi3)
    sd = seed_cbrt(sec, g['Ms'], rhsQi)
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    Q0, oQ = pRootQuadT([pNeg(rhsQi), P_ZERO, P_ZERO, g['Ms']], z0r, z0i, Y0r, Y0i)
    if not (oQ and rhsQi.ok and (pLo(g['Ms']) > 0)):
        return None
    Q1 = pMulW3(Q0)
    Q2 = pMulW3Sq(Q0)
    if not (Q1.ok and Q2.ok and pNotInSector(sec, Q1) and pNotInSector(sec, Q2)):
        return None
    Qi = Q0
    Qi2 = pSqT(Qi)
    Qi3 = pMulT(Qi2, Qi)
    Qi4 = pSqT(Qi2)
    Qi5 = pMulT(Qi3, Qi2)
    D12 = pSubT(P2, P_ONE)
    D13 = pSubT(pMulT(P2, Qi2), P_ONE)
    D23i = pSubT(Qi2, P_ONE)
    D12D13 = pMulT(D12, D13)
    D12_2 = pSqT(D12)
    D13_2 = pSqT(D13)
    r23i = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pMulT(pAddT(g['s32'], P_ONE), Wi)), g['S3']), pMulT(pMulT(g['s34'], g['Ms3']), Qi))
    r33i = pMulT(D12D13, pSubT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qi3, D23i)), pMulT(g['Ms'], g['S3'])))
    r3b = pNeg(pMulT(g['Ms'], D12D13))
    ef = P_ONE if mmode == 1 else z2
    tf = z2 if mmode == 1 else P_ONE
    r31_s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(pMulT(g['Ms'], D12), ef), pMulT(tf, pMulT(Qi3, D23i))))
    r32_s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(tf, pMulT(g['Ms'], Qi5)), ef), pMulT(D12, D23i)))
    Q12_s = pAddT(pAddT(pMulT(pMulT(D13, g['mfac']), pMulT(r33i, ef)), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), g['S'])), pMulT(Qi2, pMulT(D12_2, pMulT(D23i, ef))))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), g['S3']), pMulT(Qi2, pMulT(D12_2, pMulT(D13, ef)))), pSubT(pMulT(pMulT(g['h13'], Qi2), pMulT(r23i, pMulT(r3b, ef))), pMulT(Qi2, pMulT(r23i, r32_s)))), pMulT(g['s34'], pMulT(D13, pSubT(pMulT(r32_s, Wi3), pMulT(pMulT(g['ms'], g['Ms2']), pMulT(r3b, pMulT(Wi3, ef))))))))
    last13 = pMulT(P2, pMulT(Qi, pMulT(D13_2, D23i))) if mmode == 1 else pMulT(Wi3, pMulT(Qi, pMulT(D13_2, D23i)))
    Q13_s = pAddT(pAddT(pAddT(pMulT(pMulT(g['s36'], pMulT(g['h12'], D12)), pMulT(r33i, ef)), pMulT(pMulT(pMulT(g['s310'], g['h12']), g['Ms2']), pMulT(Qi, pMulT(D12, pMulT(D13_2, pMulT(D23i, ef)))))), pAddT(pNeg(pMulT(pMulT(pMulT(g['s34'], g['h12']), pMulT(g['Ms2'], g['S2'])), pMulT(Qi, pMulT(D12, pMulT(D13_2, ef))))), pNeg(pMulT(pMulT(g['s36'], g['h12']), pMulT(r23i, pMulT(r3b, ef)))))), pAddT(pAddT(pNeg(pMulT(pMulT(g['s34'], pMulT(g['ms'], g['S2'])), pMulT(D12, pMulT(r33i, ef)))), pMulT(r23i, r31_s)), pAddT(pSubT(pMulT(pMulT(g['s310'], pMulT(g['ms'], g['S2'])), pMulT(D12, pMulT(r3b, pMulT(Wi3, ef)))), pMulT(pMulT(g['s36'], D12), pMulT(r31_s, Wi3))), pMulT(pMulT(g['s34'], pMulT(g['S2'], g['h12'])), last13))))
    M12_23_s = pSubT(pMulT(pMulT(g['ms'], pMulT(g['S2'], pMulT(Qi2, D12))), pMulT(g['s36'], r32_s)), pMulT(pMulT(g['ms'], pMulT(g['Ms2'], D13)), r31_s))
    M12_13_s = pSubT(pMulT(g['h12'], pMulT(g['s36'], r32_s)), pMulT(g['h13'], r31_s))
    M12_12i = pMulT(g['ms'], pSubT(pMulT(pMulT(g['h12'], g['Ms2']), D13), pMulT(pMulT(g['h13'], g['S2']), pMulT(Qi2, D12))))
    d3_0i = pSubT(pMulT(g['s36'], Wi3), g['S3'])
    d3_1i = pSubT(pMulT(pMulT(g['s32'], Qi2), r23i), pMulT(g['S3'], pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13)))
    d3_2_s = pMulT(pMulT(g['s312'], g['Ms2']), pMulT(Qi3, pMulT(D12D13, pMulT(D23i, ef))))
    P23_s = pAddT(pAddT(pSubT(pMulT(d3_0i, M12_23_s), pMulT(d3_1i, M12_13_s)), pMulT(d3_2_s, M12_12i)), pMulT(pMulT(pMulT(g['S2'], g['h12']), g['s32']), Q12_s))
    if not (Q12_s.ok and Q13_s.ok and P23_s.ok and D12.ok and D13.ok and D23i.ok and Qi4.ok):
        return None
    s2h = natMax0(hi0)
    s3h = natMax0(hi1)
    scLo = pLo(g['S4']) * pLo(Qi4)
    L12n = scLo * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_s), 2)
    U23n = natPow(s2h, 6) * natPow(s3h, 2) * pHi(g['h23']) * natPow(pHi(D23i), 3) * natPow(pHi(P23_s), 2)
    L13e = scLo * pLo(g['S2']) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * natPow(pLo(Q13_s), 2)
    U23e = natPow(s2h, 6) * natPow(s3h, 10) * pHi(g['h23']) * natPow(pHi(D23i), 3) * natPow(pHi(P23_s), 2)
    if U23n < L12n * scPow(2) or U23e < L13e * scPow(11):
        return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None

def _ann_dispatch_exact(g, sec: int, hi0: int, hi1: int, P, Wi, Wi3, rhsQi):
    P3 = pPow3T(P)
    if sec == 0:
        Wi6 = pSqT(Wi3)
        sd = seed_dQi_PW(c0_val(g['Ms']), c0_val(P), c0_val(Wi))
        if sd is None:
            return None
        z0r, z0i, Y0r, Y0i = sd
        dQi, oD = pRootQuadT([pSubT(P3, P_ONE), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['Ms'], Wi3)), pMulT(g['Ms'], Wi6)], z0r, z0i, Y0r, Y0i)
        if not (oD and pLo(g['Ms']) > 0):
            return None
        Qi = pAddT(P_ONE, pMulT(Wi3, dQi))
        Q1 = pMulW3(Qi)
        Q2 = pMulW3Sq(Qi)
        if not (Qi.ok and Q1.ok and Q2.ok):
            return None

        def ks(Qx):
            if pNotInSector(0, Qx) or 8 * pHi(Qx) <= 5 * pLo(Wi):
                return True
            return _kill_PW_core(g, 1, hi0, hi1, P, Wi, Qx, P_ZERO, allow_pre=False) is not None
        if not (ks(Q1) and ks(Q2)):
            return None
        if pNotInSector(0, Qi):
            return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        if 8 * pHi(Qi) <= 5 * pLo(Wi):
            return (11, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        res = _kill_PW_core(g, 0, hi0, hi1, P, Wi, Qi, dQi, allow_pre=True)
        if res is None:
            return None
        m, w0, w1, w2, w3 = res
        return (m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)
    else:
        sd = seed_cbrt(sec, g['Ms'], rhsQi)
        if sd is None:
            return None
        z0r, z0i, Y0r, Y0i = sd
        Q0, oQ = pRootQuadT([pNeg(rhsQi), P_ZERO, P_ZERO, g['Ms']], z0r, z0i, Y0r, Y0i)
        if not (oQ and rhsQi.ok and (pLo(g['Ms']) > 0)):
            return None
        Q1 = pMulW3(Q0)
        Q2 = pMulW3Sq(Q0)
        if not (Q1.ok and Q2.ok):
            return None

        def ks(Qx):
            if pNotInSector(sec, Qx) or 8 * pHi(Qx) <= 5 * pLo(Wi):
                return True
            return _kill_PW_core(g, sec, hi0, hi1, P, Wi, Qx, P_ZERO, allow_pre=False) is not None
        if not (ks(Q1) and ks(Q2)):
            return None
        if pNotInSector(sec, Q0):
            return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        if 8 * pHi(Q0) <= 5 * pLo(Wi):
            return (11, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
        res = _kill_PW_core(g, sec, hi0, hi1, P, Wi, Q0, P_ZERO, allow_pre=True)
        if res is None:
            return None
        m, w0, w1, w2, w3 = res
        return (m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3)

def try_leaf_LWAnn(sec: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    mR = maxAbs1(lo2, hi2)
    mI = maxAbs1(lo3, hi3)
    al = natMax0(lo0) * natMax0(lo1)
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or boxInDisk(lo2, hi2, lo3, hi3, 1, 4) or 16 * al * al > (mR * mR + mI * mI) * scPow(2):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    Wi = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Wi3 = pPow3T(Wi)
    rhsQi = pAddT(g['S'], Wi3)
    if rhsQi.ok and 512 * pHi(rhsQi) * scPow(3) <= 125 * pLo(g['Ms']) * natPow(pLo(Wi), 3):
        return (10, 0, 0, 0, 0, 0, 0, 0, 0)
    P, oP = pDivQuadT(g['a'], Wi)
    if not oP:
        return None
    return _ann_dispatch_exact(g, sec, hi0, hi1, P, Wi, Wi3, rhsQi)

def try_leaf_LPAnn(sec: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    mR = maxAbs1(lo2, hi2)
    mI = maxAbs1(lo3, hi3)
    al = natMax0(lo0) * natMax0(lo1)
    if boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or boxInDisk(lo2, hi2, lo3, hi3, 1, 4) or al * al > (mR * mR + mI * mI) * scPow(2) or (sec == 0 and (boxInDiskAt(lo2, hi2, lo3, hi3, SCALE, 0, 1, 9) or boxInDiskAt(lo2, hi2, lo3, hi3, -SCALE, 0, 1, 9) or boxInCorner01(hi0, lo1))):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    P = boxZ2TM2P(lo2, hi2, lo3, hi3)
    Wi, oW = pDivQuadT(g['a'], P)
    if not oW:
        return None
    Wi3 = pPow3T(Wi)
    rhsQi = pAddT(g['S'], Wi3)
    if rhsQi.ok and 512 * pHi(rhsQi) * scPow(3) <= 125 * pLo(g['Ms']) * natPow(pLo(Wi), 3):
        return (10, 0, 0, 0, 0, 0, 0, 0, 0)
    return _ann_dispatch_exact(g, sec, hi0, hi1, P, Wi, Wi3, rhsQi)

def try_leaf_LPAnnZero1(wedge: int, g, bx):
    lo0, hi0, lo1, hi1, lo2, hi2, lo3, hi3 = bx
    if pi7OutDomain(wedge, lo0, lo1) or boxOutDisk(lo2, hi2, lo3, hi3, 1, 1) or boxInDisk(lo2, hi2, lo3, hi3, 1, 4) or boxInDiskAt(lo2, hi2, lo3, hi3, SCALE, 0, 1, 9) or boxInDiskAt(lo2, hi2, lo3, hi3, -SCALE, 0, 1, 9):
        return (0, 0, 0, 0, 0, 0, 0, 0, 0)
    if g is None:
        return None
    P = boxZ2TM2P(lo2, hi2, lo3, hi3)
    P2 = pSqT(P)
    P3 = pMulT(P2, P)
    aTM = pMulT(g['s2'], g['s3'])
    Wi, oWi = pDivQuadT(aTM, P)
    s3oP, oS3 = pDivQuadT(g['s3'], P)
    if not (oWi and oS3):
        return None
    Wi3 = pPow3T(Wi)
    Wi6 = pSqT(Wi3)
    s3oP2 = pSqT(s3oP)
    s3oP3 = pMulT(s3oP2, s3oP)
    s3oP6 = pSqT(s3oP3)
    sd = seed_dQi_PW(c0_val(g['Ms']), c0_val(P), c0_val(Wi))
    if sd is None:
        return None
    z0r, z0i, Y0r, Y0i = sd
    dQi, oD = pRootQuadT([pSubT(P3, P_ONE), pScaleNat(3, g['Ms']), pScaleNat(3, pMulT(g['Ms'], Wi3)), pMulT(g['Ms'], Wi6)], z0r, z0i, Y0r, Y0i)
    if not (oD and pLo(g['Ms']) > 0):
        return None
    Qi = pAddT(P_ONE, pMulT(Wi3, dQi))
    Q1 = pMulW3(Qi)
    Q2 = pMulW3Sq(Qi)
    if not (Qi.ok and Q1.ok and Q2.ok and pNotInSector(0, Q1) and pNotInSector(0, Q2)):
        return None
    Qi2 = pSqT(Qi)
    Qi3 = pMulT(Qi2, Qi)
    Qi4 = pSqT(Qi2)
    Qi5 = pMulT(Qi3, Qi2)
    D12 = pSubT(P2, P_ONE)
    D13 = pSubT(pMulT(P2, Qi2), P_ONE)
    D12D13 = pMulT(D12, D13)
    D23_0 = pMulT(dQi, pAddT(Qi, P_ONE))
    D23i = pMulT(Wi3, D23_0)
    S4 = pSqT(g['S2'])
    Ms3 = pMulT(g['Ms2'], g['Ms'])
    s312 = pSqT(g['s36'])
    mfac = pAddT(pMulT(pAddT(g['s22'], P_ONE), g['Ms2']), g['s22'])
    h23 = pAddT(pNeg(pMulT(g['d'], g['S2'])), pMulT(pMulT(g['c23'], g['s34']), pAddT(pScaleNat(2, g['S']), g['c23'])))
    r23i = pAddT(pSubT(pMulT(pMulT(g['a2'], g['s34']), pMulT(pAddT(g['s32'], P_ONE), Wi)), g['S3']), pMulT(pMulT(g['s34'], Ms3), Qi))
    r33i = pMulT(D12D13, pSubT(pMulT(pMulT(g['s36'], g['Ms2']), pMulT(Qi3, D23i)), pMulT(g['Ms'], g['S3'])))
    r3b = pNeg(pMulT(g['Ms'], D12D13))
    r31s = pMulT(pMulT(g['S2'], pMulT(g['h12'], D13)), pSubT(pMulT(g['Ms'], D12), pMulT(P2, pMulT(Qi3, D23_0))))
    r32s = pMulT(pMulT(g['Ms'], g['h13']), pMulT(pSubT(pMulT(P2, pMulT(g['Ms'], Qi5)), Wi3), pMulT(D12, D23_0)))
    Q12s = pAddT(pAddT(pMulT(pMulT(D13, mfac), r33i), pMulT(pMulT(g['s36'], pMulT(pMulT(g['h13'], g['Ms']), g['S'])), pMulT(Qi2, pMulT(pSqT(D12), D23i)))), pAddT(pAddT(pMulT(pMulT(pMulT(g['h13'], g['Ms']), g['S3']), pMulT(Qi2, pMulT(pSqT(D12), D13))), pSubT(pMulT(pMulT(g['h13'], Qi2), pMulT(r23i, r3b)), pMulT(Qi2, pMulT(r23i, r32s)))), pMulT(g['s34'], pMulT(D13, pSubT(pMulT(r32s, Wi3), pMulT(pMulT(g['ms'], g['Ms2']), pMulT(r3b, Wi3)))))))
    M12_23s = pSubT(pMulT(pMulT(g['ms'], pMulT(g['S2'], pMulT(Qi2, D12))), pMulT(g['s36'], r32s)), pMulT(pMulT(g['ms'], pMulT(g['Ms2'], D13)), r31s))
    M12_13s = pSubT(pMulT(g['h12'], pMulT(g['s36'], r32s)), pMulT(g['h13'], r31s))
    M12_12i = pMulT(g['ms'], pSubT(pMulT(pMulT(g['h12'], g['Ms2']), D13), pMulT(pMulT(g['h13'], g['S2']), pMulT(Qi2, D12))))
    d3_0i = pSubT(pMulT(g['s36'], Wi3), g['S3'])
    d3_1i = pSubT(pMulT(pMulT(g['s32'], Qi2), r23i), pMulT(g['S3'], pAddT(pMulT(pMulT(g['s32'], Qi2), D12), D13)))
    d3_2s = pMulT(pMulT(s312, g['Ms2']), pMulT(Qi3, pMulT(D12D13, D23i)))
    P23s = pAddT(pAddT(pSubT(pMulT(d3_0i, M12_23s), pMulT(d3_1i, M12_13s)), pMulT(d3_2s, M12_12i)), pMulT(pMulT(pMulT(g['S2'], g['h12']), g['s32']), Q12s))
    if not (P23s.ok and h23.ok and D12.ok and D13.ok and D23_0.ok and Qi4.ok and P.ok):
        return None
    x0h = natMax0(hi0)
    x1h = natMax0(hi1)
    U23_0 = pHi(h23) * natPow(pHi(D23_0), 3) * natPow(pHi(P23s), 2)
    P9lo = natPow(pLo(P), 9)
    Q12_d, Q12_w = evalQ12dw(g['S'], g['S2'], g['S3'], S4, g['Ms'], g['Ms2'], g['s32'], g['s34'], g['s36'], g['a2'], g['c23'], g['h12'], g['h13'], g['ms'], P, Wi, dQi)
    x0_2 = pSqT(g['x0'])
    x1_2 = pSqT(g['x1'])
    x1_3 = pMulT(x1_2, g['x1'])
    if wedge == 1:
        Q12_n = pAddT(pMulT(g['x1'], Q12_d), pMulT(s3oP3, Q12_w))
    elif wedge == 3:
        Q12_n = pAddT(Q12_d, pMulT(pMulT(g['x1'], s3oP3), Q12_w))
    elif wedge == 4:
        Q12_n = pAddT(Q12_d, pMulT(pMulT(pMulT(g['x0'], x1_2), s3oP3), Q12_w))
    else:
        Q12_n = pAddT(Q12_d, pMulT(pMulT(pMulT(x0_2, x1_3), s3oP3), Q12_w))
    if Q12_n.ok:
        LHS = P9lo * pLo(Qi4) * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * natPow(pLo(Q12_n), 2)
        if wedge == 1:
            ok1 = natPow(x0h, 9) * U23_0 * scPow(5) < LHS
        elif wedge == 3:
            ok1 = natPow(x0h, 9) * natPow(x1h, 11) * U23_0 < LHS * scPow(6)
        elif wedge == 4:
            ok1 = natPow(x0h, 11) * natPow(x1h, 13) * U23_0 < LHS * scPow(10)
        else:
            ok1 = natPow(x0h, 13) * natPow(x1h, 15) * U23_0 < LHS * scPow(14)
        if ok1:
            return (1, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    if hi2 - lo2 <= SCALE // 32 and hi3 - lo3 <= SCALE // 32 and (not Q12_n.ok or pLo(Q12_n) == 0):
        inv2, oInv2 = pDivQuadT(P_ONE, pAddT(P_ONE, g['s32']))
        if oInv2:
            inv2_2 = pSqT(inv2)
            uTM = pSubT(P_ONE, g['s32'])
            ru2w2, ruw3, rw6 = evalEcleanJet(g['S'], P, dQi, uTM, Wi)
            T1 = pMulT(pMulT(inv2_2, s3oP2), ru2w2)
            T2 = pMulT(pMulT(inv2, s3oP3), ruw3)
            T3 = pMulT(s3oP6, rw6)
            if wedge == 1:
                En = pAddT(pAddT(pMulT(pMulT(x0_2, x1_2), T1), pMulT(g['x1'], T2)), T3)
            elif wedge == 3:
                En = pAddT(pAddT(pMulT(pMulT(x0_2, g['x1']), T1), T2), pMulT(g['x1'], T3))
            elif wedge == 4:
                En = pAddT(pAddT(pMulT(g['x0'], T1), T2), pMulT(pMulT(g['x0'], x1_2), T3))
            else:
                En = pAddT(pAddT(T1, pMulT(g['x1'], T2)), pMulT(pMulT(x0_2, pSqT(x1_2)), T3))
            if ru2w2.ok and ruw3.ok and rw6.ok and En.ok:
                En2 = natPow(pLo(En), 2)
                LHS1 = P9lo * pLo(Qi4) * pLo(g['Ms2']) * pLo(Qi2) * natPow(pLo(g['h12']), 3) * natPow(pLo(D12), 3) * En2
                LHS2 = P9lo * pLo(Qi4) * pLo(g['S2']) * natPow(pLo(g['h13']), 3) * natPow(pLo(D13), 3) * En2
                Rbase = 4 * pHi(g['S2']) * U23_0
                if wedge == 1:
                    rhs = Rbase * natPow(x0h, 3)
                    ok2 = rhs * scPow(10) < LHS1 and rhs * scPow(9) < LHS2
                elif wedge == 3:
                    rhs = Rbase * natPow(x0h, 3) * natPow(x1h, 5)
                    ok2 = rhs * scPow(5) < LHS1 and rhs * scPow(4) < LHS2
                elif wedge == 4:
                    rhs = Rbase * natPow(x0h, 5) * natPow(x1h, 7)
                    ok2 = rhs * SCALE < LHS1 and rhs < LHS2
                else:
                    rhs = Rbase * natPow(x0h, 7) * natPow(x1h, 11)
                    ok2 = rhs < LHS1 * scPow(5) and rhs < LHS2 * scPow(6)
                if ok2:
                    return (2, z0r, z0i, Y0r, Y0i, 0, 0, 0, 0)
    return None
_LAST_SENS = [None]
_USE_SENS_ACTIVE = [False]

def _rec_objs(objs):
    if not _USE_SENS_ACTIVE[0]:
        return
    s0 = s1 = s2 = 0.0
    for x in objs:
        if x is not None and x.ok:
            g0 = math.hypot(tp.getSlot(x.R, tp.SH1), tp.getSlot(x.I, tp.SH1))
            g1 = math.hypot(tp.getSlot(x.R, tp.SH2), tp.getSlot(x.I, tp.SH2))
            g2 = math.hypot(tp.getSlot(x.R, tp.SH3), tp.getSlot(x.I, tp.SH3))
            tot = g0 + g1 + g2
            if tot > 0:
                s0 += g0 / tot
                s1 += g1 / tot
                s2 += g2 / tot
    if s0 + s1 + s2 > 0:
        _LAST_SENS[0] = (s0, s1, s2)

def fn_expr_mainL(chart: str, p1: int, p2: int, bx) -> str:
    a0, b0, a1, b1, a2, b2, a3, b3 = bx
    if chart == 'LPiMain':
        return f'checkMainLPiMain ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3}) {p1}'
    if chart == 'LPiP1':
        return f'checkMainLPiP1 ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LPiM1':
        return f'checkMainLPiM1 ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LPiZero1Out':
        return f'checkMainLPiZero1Out {p1} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LPiZero1BA':
        return f'checkMainLPiZero1BA {p1} ({p2}) ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LPiZero1P1':
        return f'checkMainLPiZero1P1 {p1} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LPiZero1M1':
        return f'checkMainLPiZero1M1 {p1} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'L4a':
        return f'checkMainL4a ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3}) {p1}'
    if chart == 'L4bMain':
        return f'checkMainL4bMain ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3}) {p1}'
    if chart == 'L4bOrig':
        return f'checkMainL4bOrig {p1} {p2} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LMidStrip0':
        return f'checkMainLMidStrip0 {p1} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LMidStrip12':
        return f'checkMainLMidStrip12 {p1} {p2} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    if chart == 'LWAnn':
        return f'checkMainLWAnn ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3}) {p1}'
    if chart == 'LPAnn':
        return f'checkMainLPAnn ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3}) {p1}'
    if chart == 'LPAnnZero1':
        return f'checkMainLPAnnZero1 {p1} ({a0}) ({b0}) ({a1}) ({b1}) ({a2}) ({b2}) ({a3}) ({b3})'
    raise ValueError(f'Unknown chart {chart}')

def build_geom_mainL(chart: str, p1: int, lo0: int, hi0: int, lo1: int, hi1: int):
    if chart in ('LPiZero1Out', 'LPiZero1BA', 'LPiZero1P1', 'LPiZero1M1', 'LPAnnZero1'):
        return pBuildPi7_exact(p1, lo0, hi0, lo1, hi1)
    return pBuildMainL_exact(lo0, hi0, lo1, hi1)

def try_leaf_mainL(chart: str, p1: int, p2: int, g, bx):
    if chart == 'LPiMain':
        return try_leaf_LPiMain(p1, g, bx)
    if chart == 'LPiP1':
        return try_leaf_LPiP1(g, bx)
    if chart == 'LPiM1':
        return try_leaf_LPiM1(g, bx)
    if chart == 'LPiZero1Out':
        return try_leaf_LPiZero1Out(p1, g, bx)
    if chart == 'LPiZero1BA':
        return try_leaf_LPiZero1BA(p1, p2, g, bx)
    if chart == 'LPiZero1P1':
        return try_leaf_LPiZero1P1(p1, g, bx)
    if chart == 'LPiZero1M1':
        return try_leaf_LPiZero1M1(p1, g, bx)
    if chart == 'L4a':
        return try_leaf_L4a(p1, g, bx)
    if chart == 'L4bMain':
        return try_leaf_L4bMain(p1, g, bx)
    if chart == 'L4bOrig':
        return try_leaf_L4bOrig(p1, p2, g, bx)
    if chart == 'LMidStrip0':
        return try_leaf_LMidStrip0(p1, g, bx)
    if chart == 'LMidStrip12':
        return try_leaf_LMidStrip12(p1, p2, g, bx)
    if chart == 'LWAnn':
        return try_leaf_LWAnn(p1, g, bx)
    if chart == 'LPAnn':
        return try_leaf_LPAnn(p1, g, bx)
    if chart == 'LPAnnZero1':
        return try_leaf_LPAnnZero1(p1, g, bx)
    raise ValueError(f'Unknown chart {chart}')

def split_box(bx, ax: int):
    a0, b0, a1, b1, a2, b2, a3, b3 = bx
    if ax == 0:
        m = boxMid(a0, b0)
        return ((a0, m, a1, b1, a2, b2, a3, b3), (m, b0, a1, b1, a2, b2, a3, b3))
    if ax == 1:
        m = boxMid(a1, b1)
        return ((a0, b0, a1, m, a2, b2, a3, b3), (a0, b0, m, b1, a2, b2, a3, b3))
    if ax == 2:
        m = boxMid(a2, b2)
        return ((a0, b0, a1, b1, a2, m, a3, b3), (a0, b0, a1, b1, m, b2, a3, b3))
    m = boxMid(a3, b3)
    return ((a0, b0, a1, b1, a2, b2, a3, m), (a0, b0, a1, b1, a2, b2, m, b3))

def choose_split_axis(chart: str, bx, has_g: bool) -> int:
    a0, b0, a1, b1, a2, b2, a3, b3 = bx
    w0, w1, w2, w3 = (b0 - a0, b1 - a1, b2 - a2, b3 - a3)
    if not has_g:
        return 0 if w0 >= w1 else 1
    if chart in ('LPiP1', 'LPiM1'):
        s3w = 16.0 if a1 >= 31 * SCALE // 32 else 1.5
        ws = (w0 * 1.0, w1 * s3w, w2 * 4.0, w3 * 4.0)
    elif chart == 'LPiZero1BA':
        ws = (w0 * 1.0, w1 * 1.5, w2 * 4.0, w3 * 4.0)
    elif chart == 'LPiZero1Out':
        ws = (w0 * 2.0, w1 * 1.5, w2 * 1.0, w3 * 1.0)
    elif chart == 'LPAnnZero1':
        ws = (w0 * 1.5, w1 * 1.5, w2 * 1.0, w3 * 1.0)
    elif chart == 'LMidStrip0':
        ws = (w0 * 4.0, w1 * 2.0, w2 * 1.0, w3 * 1.0)
    elif chart in ('L4a', 'L4bMain', 'LWAnn', 'LPAnn', 'LPiMain'):
        s3w = 16.0 if a1 >= 31 * SCALE // 32 else 2.0
        ws = (w0 * 1.5, w1 * s3w, w2 * 1.0, w3 * 1.0)
    else:
        ws = (w0 * 1.2, w1 * 1.8, w2 * 1.0, w3 * 1.0)
    best = 0
    for i in (1, 2, 3):
        if ws[i] > ws[best]:
            best = i
    return best

def leaf_wt(lf, chart: str='') -> int:
    m = lf[0]
    if m == 0:
        return 1
    if m in (10, 11):
        return 6
    if m in (28, 29):
        return 12
    if chart == 'LMidStrip0' and m == 6 or (chart == 'LPAnnZero1' and m == 2):
        return 120
    if chart == 'LPAnn' and m == 5:
        return 45
    return 18

def tree_wt(nd, chart: str='') -> int:
    k = nd[0]
    if k == 'L':
        return leaf_wt(nd[2], chart)
    if k == 'B':
        return 6 + tree_wt(nd[2], chart)
    return tree_wt(nd[2], chart) + tree_wt(nd[3], chart)

def render_tree_expr(nd) -> str:
    k = nd[0]
    if k == 'L':
        m, z0r, z0i, Y0r, Y0i, w0, w1, w2, w3 = nd[2]
        return f'(.leaf {m} ({z0r}) ({z0i}) ({Y0r}) ({Y0i}) ({w0}) ({w1}) ({w2}) ({w3}))'
    if k == 'B':
        return f'(.runGeom 0 0 0 0 {render_tree_expr(nd[2])})'
    return f'(.split{nd[1]} {render_tree_expr(nd[2])} {render_tree_expr(nd[3])})'

def split_axis(chart, bx, has_g):
    a0, b0, a1, b1, a2, b2, a3, b3 = bx
    w0, w1, w2, w3 = (b0 - a0, b1 - a1, b2 - a2, b3 - a3)
    if not has_g:
        return 0 if w0 >= w1 else 1
    is_L2 = a1 >= 31 * SCALE // 32
    if _USE_SENS_ACTIVE[0] and chart in ('L4a', 'L4bMain', 'LWAnn', 'LPAnn', 'LPiMain'):
        if max(w0, w1) >= 64 * max(w2, w3, 1):
            return 0 if w0 >= w1 else 1
        zw = 1.0 if is_L2 else 1.35
        fb_zw = 1.5 if is_L2 else 1.8
        sens = _LAST_SENS[0]
        if sens is not None:
            g0, g1, g2 = sens
            if w2 != w3 and g2 * 1.5 >= max(g0, g1):
                return 2 if w2 > w3 else 3
            g2_eff = g2 * zw
            if w0 <= 2:
                g0 = -1.0
            if w1 <= 2:
                g1 = -1.0
            if max(w2, w3) <= 2:
                g2_eff = -1.0
            if g0 >= g1 and g0 >= g2_eff:
                return 0
            if g1 >= g0 and g1 >= g2_eff:
                return 1
            return 2 if w2 >= w3 else 3
        s3w = 3.0 if is_L2 else 1.5
        s2w = 2.0 if is_L2 else 1.2
        ws = (w0 * s2w, w1 * s3w, w2 * fb_zw, w3 * fb_zw)
        return max(range(4), key=lambda i: ws[i])
    if chart == 'L4bMain':
        s3w = 4.0 if is_L2 else 3.0
        ws = (w0 * 2.0, w1 * s3w, w2 * 1.0, w3 * 1.0)
        best = 0
        for i in (1, 2, 3):
            if ws[i] > ws[best]:
                best = i
        return best
    return choose_split_axis(chart, bx, has_g)

def certify_box(chart, p1, p2, box0, max_leaves=2000000, gaps=()):
    """the tree of cuts; gaps: the places that the search leaves out, each as the way from box0 (0 the lower half, 1 the upper one)"""
    g_cache = {}
    nleaves = [0]

    def get_g(lo0, hi0, lo1, hi1):
        key = (lo0, hi0, lo1, hi1)
        if key not in g_cache:
            g_cache[key] = build_geom_mainL(chart, p1, lo0, hi0, lo1, hi1)
        return g_cache[key]

    def rec(bx, cur_g, depth, way):
        if way in gaps:
            return ('H', bx)
        _LAST_SENS[0] = None
        lf0 = try_leaf_mainL(chart, p1, p2, None, bx)
        if lf0 is not None:
            nleaves[0] += 1
            return ('L', bx, lf0)
        built_here = False
        g = cur_g
        if g is None:
            g = get_g(bx[0], bx[1], bx[2], bx[3])
            if g is not None:
                built_here = True
        if g is not None:
            lf = try_leaf_mainL(chart, p1, p2, g, bx)
            if lf is not None:
                nleaves[0] += 1
                nd = ('L', bx, lf)
                return ('B', bx, nd) if built_here else nd
        if nleaves[0] >= max_leaves or depth >= 72:
            raise RuntimeError(f'Cert budget exceeded for {chart}({p1},{p2}) at bx={bx} depth={depth} leaves={nleaves[0]}')
        ax = split_axis(chart, bx, g is not None)
        bL, bR = split_box(bx, ax)
        next_g = g if ax >= 2 else None
        if built_here and ax >= 2:
            return ('B', bx, ('S', ax, rec(bL, next_g, depth + 1, way + '0'), rec(bR, next_g, depth + 1, way + '1')))
        return ('S', ax, rec(bL, next_g, depth + 1, way + '0'), rec(bR, next_g, depth + 1, way + '1'))
    return (rec(box0, None, 0, ''), nleaves[0])
SENS_SPECS = {'ML_L2_PiMain_b1_v1', 'ML_L2_PiMain_b2_v1', 'ML_L1_PiMain_b0_v1', 'ML_L1_PiMain_b1_v1', 'ML_L1_PiMain_b2_v1', 'ML_L2_4bMain_b0_v1', 'ML_L2_4bMain_b1_v1', 'ML_L1_PAnn_b0_v1', 'ML_L1_PAnn_b1_v1'}
