"""Enclosures by linear forms with whole numbers over 2^24: the functions from which the numbers of a leaf come (cut out of the program that searched the trees)."""
import math

import floats as F

S = 1 << 24
S2 = S * S
S4 = S2 * S2
S6 = S4 * S2
HALF_S = S >> 1
THREE_HALF_S = 3 * HALF_S
def fdiv(a, b=S):
    return a // b
def cdiv(a, b=S):
    return (a + b - 1) // b
def iabs(x):
    return -x if x < 0 else x
def isqrt_floor(n):
    if n <= 0:
        return 0
    x = math.isqrt(n)
    while (x + 1) * (x + 1) <= n:
        x += 1
    while x * x > n:
        x -= 1
    return x
def rowEpsIsPos(row, p):
    if row == 0 and p == 5:
        return False
    if row == 1 and p == 1:
        return False
    if row == 2 and p in (1, 5):
        return False
    if row == 5 and p in (1, 3):
        return False
    if row == 13 and p == 0:
        return False
    return True
def clampBox(row, b):
    x3, y3, x4, y4 = b
    y3p = (max(0, y3[0]), y3[1])
    y4p = (max(0, y4[0]), y4[1]) if row in (1, 2, 5) else y4
    return (x3, y3p, x4, y4p)
def tmConst(v):
    return (v, 0, 0, 0, 0, 0)
def tmVar(iv, ax):
    mid = fdiv(iv[0] + iv[1], 2)
    half = iv[1] - mid
    if ax == 0:
        return (mid, half, 0, 0, 0, 0)
    if ax == 1:
        return (mid, 0, half, 0, 0, 0)
    if ax == 2:
        return (mid, 0, 0, half, 0, 0)
    return (mid, 0, 0, 0, half, 0)
def tmGsum(a):
    return iabs(a[1]) + iabs(a[2]) + iabs(a[3]) + iabs(a[4])
def tmRad(a):
    return tmGsum(a) + a[5]
def tmLo(a):
    return a[0] - tmRad(a)
def tmHi(a):
    return a[0] + tmRad(a)
def tmMaxAbs(a):
    return iabs(a[0]) + tmRad(a)
def tmAdd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5])
def tmSub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3], a[4] - b[4], a[5] + b[5])
def tmNeg(a):
    return (-a[0], -a[1], -a[2], -a[3], -a[4], a[5])
def tmScaleInt(k, a):
    return (k * a[0], k * a[1], k * a[2], k * a[3], k * a[4], iabs(k) * a[5])
def tmScaleS(k, a):
    return (fdiv(k * a[0], S), fdiv(k * a[1], S), fdiv(k * a[2], S), fdiv(k * a[3], S), fdiv(k * a[4], S), cdiv(iabs(k) * a[5], S) + 5)
def tmMul(a, b):
    ac, ag0, ag1, ag2, ag3, ar = a
    bc, bg0, bg1, bg2, bg3, br = b
    ga = iabs(ag0) + iabs(ag1) + iabs(ag2) + iabs(ag3)
    gb = iabs(bg0) + iabs(bg1) + iabs(bg2) + iabs(bg3)
    rem = ga * gb + (iabs(ac) + ga) * br + (iabs(bc) + gb) * ar + ar * br
    return (fdiv(ac * bc, S), fdiv(ac * bg0 + bc * ag0, S), fdiv(ac * bg1 + bc * ag1, S), fdiv(ac * bg2 + bc * ag2, S), fdiv(ac * bg3 + bc * ag3, S), cdiv(rem, S) + 5)
def tmSq(a):
    return tmMul(a, a)
TM_ZERO = tmConst(0)
TM_ONE = tmConst(S)
CTM_ZERO = (TM_ZERO, TM_ZERO)
CTM_ONE = (TM_ONE, TM_ZERO)
def ctmReal(a):
    return (a, TM_ZERO)
def ctmAdd(a, b):
    return (tmAdd(a[0], b[0]), tmAdd(a[1], b[1]))
def ctmSub(a, b):
    return (tmSub(a[0], b[0]), tmSub(a[1], b[1]))
def ctmNeg(a):
    return (tmNeg(a[0]), tmNeg(a[1]))
def ctmConj(a):
    return (a[0], tmNeg(a[1]))
def ctmScaleS(k, a):
    return (tmScaleS(k, a[0]), tmScaleS(k, a[1]))
def ctmMul(a, b):
    return (tmSub(tmMul(a[0], b[0]), tmMul(a[1], b[1])), tmAdd(tmMul(a[0], b[1]), tmMul(a[1], b[0])))
def ctmNormLo(z):
    rlo, rhi = (tmLo(z[0]), tmHi(z[0]))
    ilo, ihi = (tmLo(z[1]), tmHi(z[1]))
    rx = rlo if rlo > 0 else -rhi if rhi < 0 else 0
    ry = ilo if ilo > 0 else -ihi if ihi < 0 else 0
    return max(rx, ry)
def ctmNormHi(z):
    return tmMaxAbs(z[0]) + tmMaxAbs(z[1])
PERMS = ((0, 1, 2, 3), (1, 0, 2, 3), (0, 2, 1, 3), (2, 3, 0, 1))
PAIR_IDX = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 2, (3, 0): 2, (1, 2): 3, (2, 1): 3, (1, 3): 4, (3, 1): 4, (2, 3): 5, (3, 2): 5}
def buildB8CTm(permTag, ms, qs, row, ilam, ir3, ir5, w1, w2, bns, cb):
    pL1, pL2, pH1, pH2 = PERMS[permTag] if permTag < 3 else PERMS[3]
    mL1 = ctmReal(ms[pL1])
    mL2 = ctmReal(ms[pL2])
    mH1 = ctmReal(ms[pH1])
    mH2 = ctmReal(ms[pH2])
    mL = ctmAdd(mL1, mL2)

    def kpq(a, b):
        pidx = PAIR_IDX[a, b]
        sgn = 1 if rowEpsIsPos(row, pidx) else -1
        kv = ctmReal(tmScaleS(sgn * HALF_S, tmMul(ir3[pidx], ilam)))
        fac5 = ctmReal(tmScaleS(sgn * THREE_HALF_S, tmMul(ir5[pidx], ilam)))
        dq = ctmSub(qs[a], qs[b])
        dq2 = ctmMul(dq, dq)
        return (kv, ctmMul(fac5, dq2), ctmMul(fac5, ctmConj(dq2)))
    cL1H1, aL1H1, gL1H1 = kpq(pL1, pH1)
    cL1H2, aL1H2, gL1H2 = kpq(pL1, pH2)
    cL2H1, aL2H1, gL2H1 = kpq(pL2, pH1)
    cL2H2, aL2H2, gL2H2 = kpq(pL2, pH2)
    cH1H2, aH1H2, gH1H2 = kpq(pH1, pH2)
    k12, p12, q12 = kpq(pL1, pL2)
    cL12 = ctmMul(mL, k12)
    aL12 = ctmMul(mL, p12)
    gL12 = ctmMul(mL, q12)
    S1 = ctmAdd(ctmMul(mH1, cL1H1), ctmMul(mH2, cL1H2))
    S2_ = ctmAdd(ctmMul(mH1, cL2H1), ctmMul(mH2, cL2H2))
    A1 = ctmAdd(ctmMul(mH1, aL1H1), ctmMul(mH2, aL1H2))
    A2 = ctmAdd(ctmMul(mH1, aL2H1), ctmMul(mH2, aL2H2))
    G1 = ctmAdd(ctmMul(mH1, gL1H1), ctmMul(mH2, gL1H2))
    G2 = ctmAdd(ctmMul(mH1, gL2H1), ctmMul(mH2, gL2H2))
    dS = ctmSub(S1, S2_)
    dA = ctmSub(A1, A2)
    dG = ctmSub(G1, G2)
    w12 = ctmMul(w1, w2)
    mH1mL = ctmMul(mH1, mL)
    mH2mL = ctmMul(mH2, mL)
    mH1mH2 = ctmMul(mH1, mH2)

    def mix(x1, x2):
        return ctmAdd(x1, ctmMul(w2, ctmSub(x2, x1)))
    c12m = mix(cL1H2, cL2H2)
    c11m = mix(cL1H1, cL2H1)
    a11m = mix(aL1H1, aL2H1)
    a12m = mix(aL1H2, aL2H2)
    g12m = mix(gL1H2, gL2H2)
    S1m = ctmSub(S1, ctmMul(w2, dS))
    A1m = ctmSub(A1, ctmMul(w2, dA))
    G1m = ctmSub(G1, ctmMul(w2, dG))
    bhL1 = bns[pL1]
    bhL2 = bns[pL2]
    bhH2 = bns[pH2]
    u4 = ctmScaleS(cb, ctmAdd(ctmMul(w1, bhL1), ctmMul(w2, bhL2)))
    u5 = ctmScaleS(cb, ctmSub(bhL1, bhL2))
    u6 = ctmScaleS(cb, ctmMul(mH2, bhH2))
    v0 = u4
    v1 = ctmScaleS(cb, ctmMul(w12, ctmSub(bhL1, bhL2)))
    v2 = u6
    return [[ctmAdd(CTM_ONE, S1m), ctmMul(w12, dS), ctmNeg(ctmMul(mH2mL, c12m)), A1m, ctmMul(w12, dA), ctmNeg(ctmMul(mH1, a11m)), ctmNeg(ctmMul(mH2, a12m)), CTM_ZERO], [dS, ctmAdd(CTM_ONE, ctmAdd(cL12, ctmSub(S1, ctmMul(w1, dS)))), ctmNeg(ctmMul(mH2mL, ctmSub(cL1H2, cL2H2))), dA, ctmAdd(aL12, ctmSub(A1, ctmMul(w1, dA))), ctmNeg(ctmMul(mH1, ctmSub(aL1H1, aL2H1))), ctmNeg(ctmMul(mH2, ctmSub(aL1H2, aL2H2))), CTM_ZERO], [ctmNeg(ctmMul(mH1mL, c11m)), ctmNeg(ctmMul(mH1mL, ctmMul(w12, ctmSub(cL1H1, cL2H1)))), ctmNeg(ctmMul(ctmMul(mH1mH2, mL), cH1H2)), ctmNeg(ctmMul(mH1mL, a11m)), ctmNeg(ctmMul(mH1mL, ctmMul(w12, ctmSub(aL1H1, aL2H1)))), ctmAdd(ctmMul(mH1mL, a11m), ctmMul(mH1mH2, aH1H2)), ctmNeg(ctmMul(mH1mH2, aH1H2)), CTM_ZERO], [ctmNeg(S1m), ctmNeg(ctmMul(w12, dS)), ctmAdd(mH2, ctmMul(mH2mL, c12m)), ctmNeg(A1m), ctmNeg(ctmMul(w12, dA)), ctmMul(mH1, a11m), ctmMul(mH2, a12m), CTM_ZERO], [G1m, ctmMul(w12, dG), ctmNeg(ctmMul(mH2mL, g12m)), ctmAdd(CTM_ONE, S1m), ctmMul(w12, dS), ctmNeg(ctmMul(mH1, c11m)), ctmNeg(ctmMul(mH2, c12m)), u4], [dG, ctmAdd(gL12, ctmSub(G1, ctmMul(w1, dG))), ctmNeg(ctmMul(mH2mL, ctmSub(gL1H2, gL2H2))), dS, ctmAdd(CTM_ONE, ctmAdd(cL12, ctmSub(S1, ctmMul(w1, dS)))), ctmNeg(ctmMul(mH1, ctmSub(cL1H1, cL2H1))), ctmNeg(ctmMul(mH2, ctmSub(cL1H2, cL2H2))), u5], [ctmNeg(ctmMul(mH2mL, g12m)), ctmNeg(ctmMul(mH2mL, ctmMul(w12, ctmSub(gL1H2, gL2H2)))), ctmMul(mH2mL, ctmAdd(ctmMul(mL, g12m), ctmMul(mH1, gH1H2))), ctmNeg(ctmMul(mH2mL, c12m)), ctmNeg(ctmMul(mH2mL, ctmMul(w12, ctmSub(cL1H2, cL2H2)))), ctmNeg(ctmMul(mH1mH2, cH1H2)), ctmAdd(mH2, ctmAdd(ctmMul(mH2mL, c12m), ctmMul(mH1mH2, cH1H2))), u6], [v0, v1, v2, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO]]
def boxCoordTms(b):
    return (tmVar(b[0], 0), tmVar(b[1], 1), tmVar(b[2], 2), tmVar(b[3], 3))
def boxR2Tms(x3, y3, x4, y4):
    omx3 = tmSub(TM_ONE, x3)
    omx4 = tmSub(TM_ONE, x4)
    return (TM_ONE, tmAdd(tmSq(x3), tmSq(y3)), tmAdd(tmSq(x4), tmSq(y4)), tmAdd(tmSq(omx3), tmSq(y3)), tmAdd(tmSq(omx4), tmSq(y4)), tmAdd(tmSq(tmSub(x3, x4)), tmSq(tmSub(y3, y4))))
def boxDTms(x3, y3, x4, y4):
    omx3 = tmSub(TM_ONE, x3)
    omx4 = tmSub(TM_ONE, x4)
    return (tmSub(tmMul(y3, omx4), tmMul(omx3, y4)), tmSub(tmMul(y3, x4), tmMul(x3, y4)), y4, tmNeg(y3))
def mkETms(row, w):
    return tuple((w[p] if rowEpsIsPos(row, p) else tmNeg(w[p]) for p in range(6)))
def mkDzDetTm(es):
    a0 = tmAdd(es[0], es[5])
    p0 = tmMul(es[0], es[5])
    a1 = tmAdd(es[1], es[4])
    p1 = tmMul(es[1], es[4])
    a2 = tmAdd(es[2], es[3])
    p2 = tmMul(es[2], es[3])
    return tmSub(tmMul(tmSub(a0, a1), tmSub(p0, p2)), tmMul(tmSub(a0, a2), tmSub(p0, p1)))
def checkContractAxis(oldIv, newIv, c, gAx, otherG, r):
    if not oldIv[0] <= newIv[0] <= newIv[1] <= oldIv[1]:
        return False
    mid = fdiv(oldIv[0] + oldIv[1], 2)
    half = oldIv[1] - mid
    if half <= 0:
        return oldIv == newIv
    bound = otherG + r
    okLo = newIv[0] == oldIv[0] or (0 < gAx and gAx * (newIv[0] - mid) <= (-c - bound) * half) or (gAx < 0 and -gAx * (newIv[0] - mid) <= (c - bound) * half)
    okHi = newIv[1] == oldIv[1] or (0 < gAx and (bound - c) * half <= gAx * (newIv[1] - mid)) or (gAx < 0 and (c + bound) * half <= -gAx * (newIv[1] - mid))
    return okLo and okHi
def checkContractZeroTm(oldBox, newBox, ztm):
    gsum = tmGsum(ztm)
    return checkContractAxis(oldBox[0], newBox[0], ztm[0], ztm[1], gsum - iabs(ztm[1]), ztm[5]) and checkContractAxis(oldBox[1], newBox[1], ztm[0], ztm[2], gsum - iabs(ztm[2]), ztm[5]) and checkContractAxis(oldBox[2], newBox[2], ztm[0], ztm[3], gsum - iabs(ztm[3]), ztm[5]) and checkContractAxis(oldBox[3], newBox[3], ztm[0], ztm[4], gsum - iabs(ztm[4]), ztm[5])
def mkPairIP10(mys):
    return (ctmMul(mys[0], ctmConj(mys[0])), ctmMul(mys[1], ctmConj(mys[1])), ctmMul(mys[2], ctmConj(mys[2])), ctmMul(mys[3], ctmConj(mys[3])), ctmMul(mys[0], ctmConj(mys[1])), ctmMul(mys[0], ctmConj(mys[2])), ctmMul(mys[0], ctmConj(mys[3])), ctmMul(mys[1], ctmConj(mys[2])), ctmMul(mys[1], ctmConj(mys[3])), ctmMul(mys[2], ctmConj(mys[3])))
COMBO_SIGNS = []
for _idx in range(128):
    _ma, _mb = (_idx // 16, _idx % 16)
    _a = (1, 1 if _ma & 1 else -1, 1 if _ma >> 1 & 1 else -1, 1 if _ma >> 2 & 1 else -1)
    _b = (1 if _mb & 1 else -1, 1 if _mb >> 1 & 1 else -1, 1 if _mb >> 2 & 1 else -1, 1 if _mb >> 3 & 1 else -1)
    COMBO_SIGNS.append((_a, _b))
def addS(s, t, acc):
    return acc if s == 0 else tmAdd(acc, tmScaleInt(s, t))
def comboQP(ip, idx):
    (a0, a1, a2, a3), (b0, b1, b2, b3) = COMBO_SIGNS[idx]
    re0 = tmAdd(tmAdd(tmScaleInt(b0 * a0, ip[0][0]), tmScaleInt(b1 * a1, ip[1][0])), tmAdd(tmScaleInt(b2 * a2, ip[2][0]), tmScaleInt(b3 * a3, ip[3][0])))
    re1 = addS(b0 * a1 + b1 * a0, ip[4][0], addS(b0 * a2 + b2 * a0, ip[5][0], addS(b0 * a3 + b3 * a0, ip[6][0], addS(b1 * a2 + b2 * a1, ip[7][0], addS(b1 * a3 + b3 * a1, ip[8][0], addS(b2 * a3 + b3 * a2, ip[9][0], re0))))))
    im1 = addS(b0 * a1 - b1 * a0, ip[4][1], addS(b0 * a2 - b2 * a0, ip[5][1], addS(b0 * a3 - b3 * a0, ip[6][1], addS(b1 * a2 - b2 * a1, ip[7][1], addS(b1 * a3 - b3 * a1, ip[8][1], addS(b2 * a3 - b3 * a2, ip[9][1], TM_ZERO))))))
    return (re1, im1)
def comboP2(ip, idx):
    (a0, a1, a2, a3), _ = COMBO_SIGNS[idx]
    d = tmAdd(tmAdd(ip[0][0], ip[1][0]), tmAdd(ip[2][0], ip[3][0]))
    return tmAdd(d, tmScaleInt(2, tmAdd(tmAdd(tmAdd(tmScaleInt(a0 * a1, ip[4][0]), tmScaleInt(a0 * a2, ip[5][0])), tmAdd(tmScaleInt(a0 * a3, ip[6][0]), tmScaleInt(a1 * a2, ip[7][0]))), tmAdd(tmScaleInt(a1 * a3, ip[8][0]), tmScaleInt(a2 * a3, ip[9][0])))))
INV_S = 1.0 / S
def synthDivTm(num, den):
    dlo = tmLo(den) if tmLo(den) > 0 else -tmHi(den) if tmHi(den) < 0 else 0
    if dlo <= 0:
        return None
    dc = den[0] * INV_S
    if abs(dc) < 1e-12:
        return None
    nc = num[0] * INV_S
    wc = nc / dc
    wl = (int(round(wc * S)), int(round((num[1] * INV_S - wc * (den[1] * INV_S)) / dc * S)), int(round((num[2] * INV_S - wc * (den[2] * INV_S)) / dc * S)), int(round((num[3] * INV_S - wc * (den[3] * INV_S)) / dc * S)), int(round((num[4] * INV_S - wc * (den[4] * INV_S)) / dc * S)), 0)
    res = tmSub(num, tmMul(den, wl))
    r = cdiv(tmMaxAbs(res) * S, dlo)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)
def synthInvTm(a):
    return synthDivTm(TM_ONE, a)
def synthPowNeg32(r2):
    r2lo = tmLo(r2)
    if r2lo <= 0:
        return None
    c0 = r2[0] * INV_S
    if c0 <= 1e-12:
        return None
    yc = F.power(c0, 3)
    dy = -1.5 * F.power(c0, 5)
    wl = (int(round(yc * S)), int(round(dy * r2[1])), int(round(dy * r2[2])), int(round(dy * r2[3])), int(round(dy * r2[4])), 0)
    ylo = tmLo(wl)
    if ylo <= 0:
        return None
    res = tmSub(TM_ONE, tmMul(tmSq(tmMul(wl, r2)), r2))
    rhs = tmMaxAbs(res) * S4
    d = r2lo * r2lo * r2lo
    if rhs <= ylo * ylo * d:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, d))
        while r * (2 * ylo - r) * d < rhs:
            r += 1
    else:
        r = cdiv(rhs, ylo * d)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)
def synthPowNeg52(r2):
    r2lo = tmLo(r2)
    if r2lo <= 0:
        return None
    c0 = r2[0] * INV_S
    if c0 <= 1e-12:
        return None
    yc = F.power(c0, 5)
    dy = -2.5 * F.power(c0, 7)
    wl = (int(round(yc * S)), int(round(dy * r2[1])), int(round(dy * r2[2])), int(round(dy * r2[3])), int(round(dy * r2[4])), 0)
    ylo = tmLo(wl)
    if ylo <= 0:
        return None
    res = tmSub(TM_ONE, tmMul(tmSq(tmMul(wl, tmSq(r2))), r2))
    rhs = tmMaxAbs(res) * S6
    d = r2lo ** 5
    if rhs <= ylo * ylo * d:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, d))
        while r * (2 * ylo - r) * d < rhs:
            r += 1
    else:
        r = cdiv(rhs, ylo * d)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)
def synthCTmInvSqrt(zt):
    zlo = ctmNormLo(zt)
    if zlo <= 0:
        return None
    zc = (zt[0][0] * INV_S, zt[1][0] * INV_S)
    if F.length(*zc) < 1e-12:
        return None
    yc = F.over((1.0, 0.0), F.root(zc))
    dy = F.over((-0.5 * yc[0], -0.5 * yc[1]), zc)
    d = [F.times(dy, (zt[0][k] * INV_S, zt[1][k] * INV_S)) for k in range(1, 5)]
    wl = tuple((round(yc[j] * S), *(round(x[j] * S) for x in d), 0) for j in (0, 1))
    ylo = ctmNormLo(wl)
    if ylo <= 0:
        return None
    res = ctmSub(CTM_ONE, ctmMul(wl, ctmMul(wl, zt)))
    rhs = ctmNormHi(res) * S2
    if rhs <= ylo * ylo * zlo:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, zlo))
        while r * (2 * ylo - r) * zlo < rhs:
            r += 1
    else:
        r = cdiv(rhs, ylo * zlo)
    return (wl[0][:5] + (r,), wl[1][:5] + (r,))
def synthCTmDiv(num, den):
    dlo = ctmNormLo(den)
    if dlo <= 0:
        return None
    dc = (den[0][0] * INV_S, den[1][0] * INV_S)
    if F.length(*dc) < 1e-12:
        return None
    wc = F.over((num[0][0] * INV_S, num[1][0] * INV_S), dc)
    g = []
    for k in range(1, 5):
        a, b = F.times(wc, (den[0][k] * INV_S, den[1][k] * INV_S))
        g.append(F.over((num[0][k] * INV_S - a, num[1][k] * INV_S - b), dc))
    wl = tuple((round(wc[j] * S), *(round(x[j] * S) for x in g), 0) for j in (0, 1))
    res = ctmSub(num, ctmMul(den, wl))
    r = cdiv(ctmNormHi(res) * S, dlo)
    return (wl[0][:5] + (r,), wl[1][:5] + (r,))

def synthContractBox(oldBox, ztm):
    gsum = tmGsum(ztm)
    c = ztm[0]
    r = ztm[5]
    newBox = []
    for ax in range(4):
        oldIv = oldBox[ax]
        gAx = ztm[ax + 1]
        otherG = gsum - iabs(gAx)
        bound = otherG + r
        mid = fdiv(oldIv[0] + oldIv[1], 2)
        half = oldIv[1] - mid
        lo, hi = oldIv
        if half > 0 and gAx != 0:
            if gAx > 0:
                nlo = mid + fdiv((-c - bound) * half, gAx)
                nhi = mid + cdiv((bound - c) * half, gAx)
            else:
                ga = -gAx
                nlo = mid + fdiv((c - bound) * half, ga)
                nhi = mid + cdiv((c + bound) * half, ga)
            lo = max(oldIv[0], nlo)
            hi = min(oldIv[1], nhi)
            if lo > hi:
                return 'EMPTY'
        newBox.append((lo, hi))
    nb = tuple(newBox)
    vol_old = 1
    vol_new = 1
    for a in range(4):
        vol_old *= max(1, oldBox[a][1] - oldBox[a][0])
        vol_new *= max(1, nb[a][1] - nb[a][0])
    if vol_new * 100 > vol_old * 85:
        return None
    return nb if checkContractZeroTm(oldBox, nb, ztm) else None
def synthIr3(r2s):
    ws = []
    for p in range(6):
        w = synthPowNeg32(r2s[p])
        if w is None:
            return None
        ws.append(w)
    return tuple(ws)
def synthIr5(r2s):
    ws = []
    for p in range(6):
        w = synthPowNeg52(r2s[p])
        if w is None:
            return None
        ws.append(w)
    return tuple(ws)
