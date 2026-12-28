# The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
"""the numbers that prove one box empty, computed from the box alone. All of them are whole numbers at scale 2^24; first order Taylor forms in the four coordinates are kept as
(centre, four slopes, remainder). leaf_of_box(row, box) returns the first test that the box passes with its numbers, or a smaller box, or nothing.
Floating point is used only for guesses (approximate roots, quotients and an inverse of an 8 x 8 matrix), which are rounded to 24 binary places and then tested in whole numbers."""
import math
from fractions import Fraction

# Length of a complex number: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), with the last digits of the GNU C Library 2.43; other C libraries give other ones here.
fma = getattr(math, 'fma', None) or (lambda x, y, z: float(Fraction(x) * Fraction(y) + Fraction(z)))


def length(z):
    z = complex(z)
    a, b = max(abs(z.real), abs(z.imag)), min(abs(z.real), abs(z.imag))
    if b <= a * 2.0 ** -54:
        return a + b
    s, d = b + b, a - b
    return math.sqrt(fma(s, a, d * d)) if s >= a else math.sqrt(fma(a, a, b * b))


def root(z):
    """the square root of a complex number by the steps of Python's cmath.sqrt, the length with fixed last digits"""
    z = complex(z)
    x, y = abs(z.real), abs(z.imag)
    if x == 0 and y == 0:
        return complex(0.0, z.imag)
    s = 2.0 * math.sqrt(x / 8.0 + length(complex(x / 8.0, y / 8.0)))
    d = y / (2.0 * s)
    return complex(s, math.copysign(d, z.imag)) if z.real >= 0 else complex(d, math.copysign(s, z.imag))


S = 1 << 24          # 16777216
S2 = S * S
S3 = S2 * S
S4 = S2 * S2
S6 = S4 * S2
STEP32 = 1 << 19     # S / 32 = 524288
HALF_S = S >> 1
THREE_HALF_S = 3 * HALF_S
THREE_Q_S2 = 3 * (S2 // 4)
def fdiv(a, b=S): return a // b
def cdiv(a, b=S): return (a + b - 1) // b
def iabs(x): return -x if x < 0 else x

def isqrt_floor(n):
    if n <= 0: return 0
    x = math.isqrt(n)
    while (x+1)*(x+1) <= n: x += 1
    while x*x > n: x -= 1
    return x


def isqrt_ceil(n):
    if n <= 0: return 0
    x = math.isqrt(n)
    while x*x < n: x += 1
    while x > 0 and (x-1)*(x-1) >= n: x -= 1
    return x


def icbrt_floor(n):
    if n <= 0: return 0
    x = int(round(n**(1.0/3.0)))
    while (x+1)**3 <= n: x += 1
    while x > 0 and x**3 > n: x -= 1
    return x


def icbrt_ceil(n):
    if n <= 0: return 0
    x = int(round(n**(1.0/3.0)))
    while x**3 < n: x += 1
    while x > 0 and (x-1)**3 >= n: x -= 1
    return x


def subrootBox4(i, j, k, l):
    return ((i*STEP32, (i+1)*STEP32), (j*STEP32, (j+1)*STEP32),
            (k*STEP32, (k+1)*STEP32), ((l-28)*STEP32, (l-27)*STEP32))


def rowEpsIsPos(row, p):
    if row == 0 and p == 5: return False
    if row == 1 and p == 1: return False
    if row == 2 and p in (1, 5): return False
    if row == 5 and p in (1, 3): return False
    if row == 13 and p == 0: return False
    return True


def clampBox(row, b):
    x3, y3, x4, y4 = b
    y3p = (max(0, y3[0]), y3[1])
    y4p = (max(0, y4[0]), y4[1]) if row in (1, 2, 5) else y4
    return (x3, y3p, x4, y4p)

def tmConst(v): return (v, 0, 0, 0, 0, 0)

def tmVar(iv, ax):
    mid = fdiv(iv[0] + iv[1], 2)
    half = iv[1] - mid
    if ax == 0: return (mid, half, 0, 0, 0, 0)
    if ax == 1: return (mid, 0, half, 0, 0, 0)
    if ax == 2: return (mid, 0, 0, half, 0, 0)
    return (mid, 0, 0, 0, half, 0)

def tmGsum(a): return iabs(a[1]) + iabs(a[2]) + iabs(a[3]) + iabs(a[4])
def tmRad(a): return tmGsum(a) + a[5]
def tmLo(a): return a[0] - tmRad(a)
def tmHi(a): return a[0] + tmRad(a)
def tmMaxAbs(a): return iabs(a[0]) + tmRad(a)
def tmAdd(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5])
def tmSub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3], a[4]-b[4], a[5]+b[5])
def tmNeg(a): return (-a[0], -a[1], -a[2], -a[3], -a[4], a[5])
def tmScaleInt(k, a): return (k*a[0], k*a[1], k*a[2], k*a[3], k*a[4], iabs(k)*a[5])
def tmLin(a): return (a[0], a[1], a[2], a[3], a[4], 0)

def tmScaleS(k, a):
    return (fdiv(k*a[0], S), fdiv(k*a[1], S), fdiv(k*a[2], S), fdiv(k*a[3], S), fdiv(k*a[4], S),
            cdiv(iabs(k)*a[5], S) + 5)


def tmMul(a, b):
    ac, ag0, ag1, ag2, ag3, ar = a
    bc, bg0, bg1, bg2, bg3, br = b
    ga = iabs(ag0)+iabs(ag1)+iabs(ag2)+iabs(ag3)
    gb = iabs(bg0)+iabs(bg1)+iabs(bg2)+iabs(bg3)
    rem = ga*gb + (iabs(ac)+ga)*br + (iabs(bc)+gb)*ar + ar*br
    return (fdiv(ac*bc, S), fdiv(ac*bg0 + bc*ag0, S), fdiv(ac*bg1 + bc*ag1, S),
            fdiv(ac*bg2 + bc*ag2, S), fdiv(ac*bg3 + bc*ag3, S), cdiv(rem, S) + 5)

def tmSq(a): return tmMul(a, a)
TM_ZERO = tmConst(0)
TM_ONE = tmConst(S)
CTM_ZERO = (TM_ZERO, TM_ZERO)
CTM_ONE = (TM_ONE, TM_ZERO)
def ctmReal(a): return (a, TM_ZERO)
def ctmAdd(a, b): return (tmAdd(a[0], b[0]), tmAdd(a[1], b[1]))
def ctmSub(a, b): return (tmSub(a[0], b[0]), tmSub(a[1], b[1]))
def ctmNeg(a): return (tmNeg(a[0]), tmNeg(a[1]))
def ctmConj(a): return (a[0], tmNeg(a[1]))
def ctmScaleS(k, a): return (tmScaleS(k, a[0]), tmScaleS(k, a[1]))

def ctmMul(a, b):
    return (tmSub(tmMul(a[0], b[0]), tmMul(a[1], b[1])),
            tmAdd(tmMul(a[0], b[1]), tmMul(a[1], b[0])))


def ctmNormLo(z):
    rlo, rhi = tmLo(z[0]), tmHi(z[0])
    ilo, ihi = tmLo(z[1]), tmHi(z[1])
    rx = rlo if rlo > 0 else (-rhi if rhi < 0 else 0)
    ry = ilo if ilo > 0 else (-ihi if ihi < 0 else 0)
    return max(rx, ry)

def ctmNormHi(z): return tmMaxAbs(z[0]) + tmMaxAbs(z[1])

def checkDivTm(num, den, w):
    if w[5] < 0: return False
    dlo = tmLo(den) if tmLo(den) > 0 else (-tmHi(den) if tmHi(den) < 0 else 0)
    if dlo <= 0: return False
    res = tmSub(num, tmMul(den, tmLin(w)))
    return tmMaxAbs(res) * S <= w[5] * dlo

def checkInvTm(a, w): return checkDivTm(TM_ONE, a, w)

def checkPowNeg32(r2, w):
    ylo = tmLo(tmLin(w)); r2lo = tmLo(r2)
    if not (0 <= w[5] and 0 < ylo and 0 < r2lo): return False
    wr = tmMul(tmLin(w), r2)
    res = tmSub(TM_ONE, tmMul(tmSq(wr), r2))
    fac = (2 * ylo - w[5]) if w[5] <= ylo else ylo
    return tmMaxAbs(res) * S4 <= w[5] * fac * (r2lo * r2lo * r2lo)


def checkRump8Direct(P0, B8):
    for i in range(8):
        p = P0[i]
        ap = [(iabs(p[k][0]), iabs(p[k][1])) for k in range(8)]
        rsum = 0
        for j in range(8):
            rc = rg0 = rg1 = rg2 = rg3 = rr = 0
            ic = ig0 = ig1 = ig2 = ig3 = ir = 0
            for k in range(8):
                pr, pi = p[k]; apr, api = ap[k]
                a, b = B8[k][j]
                rc  += pr*a[0] - pi*b[0]
                rg0 += pr*a[1] - pi*b[1]
                rg1 += pr*a[2] - pi*b[2]
                rg2 += pr*a[3] - pi*b[3]
                rg3 += pr*a[4] - pi*b[4]
                rr  += apr*a[5] + api*b[5]
                ic  += pr*b[0] + pi*a[0]
                ig0 += pr*b[1] + pi*a[1]
                ig1 += pr*b[2] + pi*a[2]
                ig2 += pr*b[3] + pi*a[3]
                ig3 += pr*b[4] + pi*a[4]
                ir  += apr*b[5] + api*a[5]
            rc_ = (S2 - rc) if i == j else rc
            rsum += (iabs(rc_) + iabs(rg0) + iabs(rg1) + iabs(rg2) + iabs(rg3) + rr +
                     iabs(ic) + iabs(ig0) + iabs(ig1) + iabs(ig2) + iabs(ig3) + ir)
        if rsum >= S2: return False
    return True

PERMS = ((0, 1, 2, 3), (1, 0, 2, 3), (0, 2, 1, 3), (2, 3, 0, 1))
PAIR_IDX = {(0,1):0,(1,0):0,(0,2):1,(2,0):1,(0,3):2,(3,0):2,(1,2):3,(2,1):3,(1,3):4,(3,1):4,(2,3):5,(3,2):5}

def buildB8CTm(permTag, ms, qs, row, ilam, ir3, ir5, w1, w2, bns, cb):
    pL1, pL2, pH1, pH2 = PERMS[permTag] if permTag < 3 else PERMS[3]
    mL1 = ctmReal(ms[pL1]); mL2 = ctmReal(ms[pL2]); mH1 = ctmReal(ms[pH1]); mH2 = ctmReal(ms[pH2])
    mL = ctmAdd(mL1, mL2)
    def kpq(a, b):
        pidx = PAIR_IDX[(a, b)]
        sgn = 1 if rowEpsIsPos(row, pidx) else -1
        kv = ctmReal(tmScaleS(sgn * HALF_S, tmMul(ir3[pidx], ilam)))
        fac5 = ctmReal(tmScaleS(sgn * THREE_HALF_S, tmMul(ir5[pidx], ilam)))
        dq = ctmSub(qs[a], qs[b]); dq2 = ctmMul(dq, dq)
        return (kv, ctmMul(fac5, dq2), ctmMul(fac5, ctmConj(dq2)))
    cL1H1, aL1H1, gL1H1 = kpq(pL1, pH1)
    cL1H2, aL1H2, gL1H2 = kpq(pL1, pH2)
    cL2H1, aL2H1, gL2H1 = kpq(pL2, pH1)
    cL2H2, aL2H2, gL2H2 = kpq(pL2, pH2)
    cH1H2, aH1H2, gH1H2 = kpq(pH1, pH2)
    k12, p12, q12 = kpq(pL1, pL2)
    cL12 = ctmMul(mL, k12); aL12 = ctmMul(mL, p12); gL12 = ctmMul(mL, q12)
    S1 = ctmAdd(ctmMul(mH1, cL1H1), ctmMul(mH2, cL1H2))
    S2_ = ctmAdd(ctmMul(mH1, cL2H1), ctmMul(mH2, cL2H2))
    A1 = ctmAdd(ctmMul(mH1, aL1H1), ctmMul(mH2, aL1H2))
    A2 = ctmAdd(ctmMul(mH1, aL2H1), ctmMul(mH2, aL2H2))
    G1 = ctmAdd(ctmMul(mH1, gL1H1), ctmMul(mH2, gL1H2))
    G2 = ctmAdd(ctmMul(mH1, gL2H1), ctmMul(mH2, gL2H2))
    dS = ctmSub(S1, S2_); dA = ctmSub(A1, A2); dG = ctmSub(G1, G2)
    w12 = ctmMul(w1, w2)
    mH1mL = ctmMul(mH1, mL); mH2mL = ctmMul(mH2, mL); mH1mH2 = ctmMul(mH1, mH2)
    def mix(x1, x2): return ctmAdd(x1, ctmMul(w2, ctmSub(x2, x1)))
    c12m = mix(cL1H2, cL2H2); c11m = mix(cL1H1, cL2H1)
    a11m = mix(aL1H1, aL2H1); a12m = mix(aL1H2, aL2H2); g12m = mix(gL1H2, gL2H2)
    S1m = ctmSub(S1, ctmMul(w2, dS)); A1m = ctmSub(A1, ctmMul(w2, dA)); G1m = ctmSub(G1, ctmMul(w2, dG))
    bhL1 = bns[pL1]; bhL2 = bns[pL2]; bhH2 = bns[pH2]
    u4 = ctmScaleS(cb, ctmAdd(ctmMul(w1, bhL1), ctmMul(w2, bhL2)))
    u5 = ctmScaleS(cb, ctmSub(bhL1, bhL2))
    u6 = ctmScaleS(cb, ctmMul(mH2, bhH2))
    v0 = u4; v1 = ctmScaleS(cb, ctmMul(w12, ctmSub(bhL1, bhL2))); v2 = u6
    return [
        [ctmAdd(CTM_ONE, S1m), ctmMul(w12, dS), ctmNeg(ctmMul(mH2mL, c12m)),
         A1m, ctmMul(w12, dA), ctmNeg(ctmMul(mH1, a11m)), ctmNeg(ctmMul(mH2, a12m)), CTM_ZERO],
        [dS, ctmAdd(CTM_ONE, ctmAdd(cL12, ctmSub(S1, ctmMul(w1, dS)))), ctmNeg(ctmMul(mH2mL, ctmSub(cL1H2, cL2H2))),
         dA, ctmAdd(aL12, ctmSub(A1, ctmMul(w1, dA))), ctmNeg(ctmMul(mH1, ctmSub(aL1H1, aL2H1))), ctmNeg(ctmMul(mH2, ctmSub(aL1H2, aL2H2))), CTM_ZERO],
        [ctmNeg(ctmMul(mH1mL, c11m)), ctmNeg(ctmMul(mH1mL, ctmMul(w12, ctmSub(cL1H1, cL2H1)))), ctmNeg(ctmMul(ctmMul(mH1mH2, mL), cH1H2)),
         ctmNeg(ctmMul(mH1mL, a11m)), ctmNeg(ctmMul(mH1mL, ctmMul(w12, ctmSub(aL1H1, aL2H1)))),
         ctmAdd(ctmMul(mH1mL, a11m), ctmMul(mH1mH2, aH1H2)), ctmNeg(ctmMul(mH1mH2, aH1H2)), CTM_ZERO],
        [ctmNeg(S1m), ctmNeg(ctmMul(w12, dS)), ctmAdd(mH2, ctmMul(mH2mL, c12m)),
         ctmNeg(A1m), ctmNeg(ctmMul(w12, dA)), ctmMul(mH1, a11m), ctmMul(mH2, a12m), CTM_ZERO],
        [G1m, ctmMul(w12, dG), ctmNeg(ctmMul(mH2mL, g12m)),
         ctmAdd(CTM_ONE, S1m), ctmMul(w12, dS), ctmNeg(ctmMul(mH1, c11m)), ctmNeg(ctmMul(mH2, c12m)), u4],
        [dG, ctmAdd(gL12, ctmSub(G1, ctmMul(w1, dG))), ctmNeg(ctmMul(mH2mL, ctmSub(gL1H2, gL2H2))),
         dS, ctmAdd(CTM_ONE, ctmAdd(cL12, ctmSub(S1, ctmMul(w1, dS)))), ctmNeg(ctmMul(mH1, ctmSub(cL1H1, cL2H1))), ctmNeg(ctmMul(mH2, ctmSub(cL1H2, cL2H2))), u5],
        [ctmNeg(ctmMul(mH2mL, g12m)), ctmNeg(ctmMul(mH2mL, ctmMul(w12, ctmSub(gL1H2, gL2H2)))),
         ctmMul(mH2mL, ctmAdd(ctmMul(mL, g12m), ctmMul(mH1, gH1H2))),
         ctmNeg(ctmMul(mH2mL, c12m)), ctmNeg(ctmMul(mH2mL, ctmMul(w12, ctmSub(cL1H2, cL2H2)))),
         ctmNeg(ctmMul(mH1mH2, cH1H2)), ctmAdd(mH2, ctmAdd(ctmMul(mH2mL, c12m), ctmMul(mH1mH2, cH1H2))), u6],
        [v0, v1, v2, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO],
    ]

def boxCoordTms(b): return (tmVar(b[0], 0), tmVar(b[1], 1), tmVar(b[2], 2), tmVar(b[3], 3))

def boxR2Tms(x3, y3, x4, y4):
    omx3 = tmSub(TM_ONE, x3); omx4 = tmSub(TM_ONE, x4)
    return (TM_ONE, tmAdd(tmSq(x3), tmSq(y3)), tmAdd(tmSq(x4), tmSq(y4)),
            tmAdd(tmSq(omx3), tmSq(y3)), tmAdd(tmSq(omx4), tmSq(y4)),
            tmAdd(tmSq(tmSub(x3, x4)), tmSq(tmSub(y3, y4))))


def boxDTms(x3, y3, x4, y4):
    omx3 = tmSub(TM_ONE, x3); omx4 = tmSub(TM_ONE, x4)
    return (tmSub(tmMul(y3, omx4), tmMul(omx3, y4)), tmSub(tmMul(y3, x4), tmMul(x3, y4)), y4, tmNeg(y3))

def checkIr3Wit6(r2s, w): return all(checkPowNeg32(r2s[p], w[p]) for p in range(6))
def mkETms(row, w): return tuple(w[p] if rowEpsIsPos(row, p) else tmNeg(w[p]) for p in range(6))

def mkDzDetTm(es):
    a0 = tmAdd(es[0], es[5]); p0 = tmMul(es[0], es[5])
    a1 = tmAdd(es[1], es[4]); p1 = tmMul(es[1], es[4])
    a2 = tmAdd(es[2], es[3]); p2 = tmMul(es[2], es[3])
    return tmSub(tmMul(tmSub(a0, a1), tmSub(p0, p2)), tmMul(tmSub(a0, a2), tmSub(p0, p1)))


def checkLamWit(row, r2s, lw):
    ir3, eqIdx, lam = lw
    if not checkIr3Wit6(r2s, ir3): return False
    es = mkETms(row, ir3)
    a0 = tmAdd(es[0], es[5]); p0 = tmMul(es[0], es[5])
    a1 = tmAdd(es[1], es[4]); p1 = tmMul(es[1], es[4])
    a2 = tmAdd(es[2], es[3]); p2 = tmMul(es[2], es[3])
    if eqIdx == 0: return checkDivTm(tmSub(p0, p1), tmSub(a0, a1), lam)
    if eqIdx == 1: return checkDivTm(tmSub(p0, p2), tmSub(a0, a2), lam)
    return checkDivTm(tmSub(p1, p2), tmSub(a1, a2), lam)


def checkRefMassWit(row, r2s, ds, rmw):
    lw, kRef, ixs, rs, mRef = rmw
    if not (0 <= kRef < 4 and checkLamWit(row, r2s, lw)): return None
    es = mkETms(row, lw[0]); lam = lw[2]
    ss = [tmSub(es[p], lam) for p in range(6)]
    dk = ds[kRef]
    for l in range(4):
        if l == kRef:
            if rs[l] != TM_ONE: return None
        else:
            ia = ixs[l]
            if not (0 <= ia < 4 and ia != l and ia != kRef): return None
            if not checkDivTm(tmMul(ds[l], ss[PAIR_IDX[(ia, kRef)]]), tmMul(dk, ss[PAIR_IDX[(ia, l)]]), rs[l]):
                return None
    sumR = tmAdd(tmAdd(rs[0], rs[1]), tmAdd(rs[2], rs[3]))
    if not checkInvTm(sumR, mRef): return None
    return tuple(tmMul(rs[l], mRef) for l in range(4))


def checkContractAxis(oldIv, newIv, c, gAx, otherG, r):
    if not (oldIv[0] <= newIv[0] <= newIv[1] <= oldIv[1]): return False
    mid = fdiv(oldIv[0] + oldIv[1], 2); half = oldIv[1] - mid
    if half <= 0: return oldIv == newIv
    bound = otherG + r
    okLo = (newIv[0] == oldIv[0]) or \
           (0 < gAx and gAx * (newIv[0] - mid) <= (-c - bound) * half) or \
           (gAx < 0 and (-gAx) * (newIv[0] - mid) <= (c - bound) * half)
    okHi = (newIv[1] == oldIv[1]) or \
           (0 < gAx and (bound - c) * half <= gAx * (newIv[1] - mid)) or \
           (gAx < 0 and (c + bound) * half <= (-gAx) * (newIv[1] - mid))
    return okLo and okHi


def checkContractZeroTm(oldBox, newBox, ztm):
    gsum = tmGsum(ztm)
    return (checkContractAxis(oldBox[0], newBox[0], ztm[0], ztm[1], gsum - iabs(ztm[1]), ztm[5]) and
            checkContractAxis(oldBox[1], newBox[1], ztm[0], ztm[2], gsum - iabs(ztm[2]), ztm[5]) and
            checkContractAxis(oldBox[2], newBox[2], ztm[0], ztm[3], gsum - iabs(ztm[3]), ztm[5]) and
            checkContractAxis(oldBox[3], newBox[3], ztm[0], ztm[4], gsum - iabs(ztm[4]), ztm[5]))


def mkPairIP10(mys):
    return (ctmMul(mys[0], ctmConj(mys[0])), ctmMul(mys[1], ctmConj(mys[1])),
            ctmMul(mys[2], ctmConj(mys[2])), ctmMul(mys[3], ctmConj(mys[3])),
            ctmMul(mys[0], ctmConj(mys[1])), ctmMul(mys[0], ctmConj(mys[2])),
            ctmMul(mys[0], ctmConj(mys[3])), ctmMul(mys[1], ctmConj(mys[2])),
            ctmMul(mys[1], ctmConj(mys[3])), ctmMul(mys[2], ctmConj(mys[3])))

COMBO_SIGNS = []
for _idx in range(128):
    _ma, _mb = _idx // 16, _idx % 16
    _a = (1, 1 if (_ma & 1) else -1, 1 if ((_ma >> 1) & 1) else -1, 1 if ((_ma >> 2) & 1) else -1)
    _b = (1 if (_mb & 1) else -1, 1 if ((_mb >> 1) & 1) else -1, 1 if ((_mb >> 2) & 1) else -1, 1 if ((_mb >> 3) & 1) else -1)
    COMBO_SIGNS.append((_a, _b))
def addS(s, t, acc): return acc if s == 0 else tmAdd(acc, tmScaleInt(s, t))

def comboQP(ip, idx):
    (a0, a1, a2, a3), (b0, b1, b2, b3) = COMBO_SIGNS[idx]
    re0 = tmAdd(tmAdd(tmScaleInt(b0*a0, ip[0][0]), tmScaleInt(b1*a1, ip[1][0])),
                tmAdd(tmScaleInt(b2*a2, ip[2][0]), tmScaleInt(b3*a3, ip[3][0])))
    re1 = addS(b0*a1+b1*a0, ip[4][0], addS(b0*a2+b2*a0, ip[5][0], addS(b0*a3+b3*a0, ip[6][0],
          addS(b1*a2+b2*a1, ip[7][0], addS(b1*a3+b3*a1, ip[8][0], addS(b2*a3+b3*a2, ip[9][0], re0))))))
    im1 = addS(b0*a1-b1*a0, ip[4][1], addS(b0*a2-b2*a0, ip[5][1], addS(b0*a3-b3*a0, ip[6][1],
          addS(b1*a2-b2*a1, ip[7][1], addS(b1*a3-b3*a1, ip[8][1], addS(b2*a3-b3*a2, ip[9][1], TM_ZERO))))))
    return (re1, im1)


def comboP2(ip, idx):
    (a0, a1, a2, a3), _ = COMBO_SIGNS[idx]
    d = tmAdd(tmAdd(ip[0][0], ip[1][0]), tmAdd(ip[2][0], ip[3][0]))
    return tmAdd(d, tmScaleInt(2, tmAdd(
        tmAdd(tmAdd(tmScaleInt(a0*a1, ip[4][0]), tmScaleInt(a0*a2, ip[5][0])),
              tmAdd(tmScaleInt(a0*a3, ip[6][0]), tmScaleInt(a1*a2, ip[7][0]))),
        tmAdd(tmScaleInt(a1*a3, ip[8][0]), tmScaleInt(a2*a3, ip[9][0])))))


def checkSameBranch(yOld, yNew):
    def mp(aLo, aHi, bLo, bHi):
        return min(aLo*bLo, aLo*bHi, aHi*bLo, aHi*bHi)
    mr = mp(tmLo(yOld[0]), tmHi(yOld[0]), tmLo(yNew[0]), tmHi(yNew[0]))
    mi = mp(tmLo(yOld[1]), tmHi(yOld[1]), tmLo(yNew[1]), tmHi(yNew[1]))
    return 0 < mr + mi


def checkSqrtI(lo, hi, rlo, rhi):
    return 0 <= rlo <= rhi and rlo*rlo <= lo*S and hi*S <= rhi*rhi


def checkLeafRefT1(row, bc, w):
    rmw, jWin, us, vs, wjlo, whis = w
    if not (0 <= jWin < 4): return False
    x3, y3, x4, y4 = boxCoordTms(bc)
    r2s = boxR2Tms(x3, y3, x4, y4); ds = boxDTms(x3, y3, x4, y4)
    ms = checkRefMassWit(row, r2s, ds, rmw)
    if ms is None: return False
    cx = tmAdd(tmAdd(ms[1], tmMul(ms[2], x3)), tmMul(ms[3], x4))
    cy = tmAdd(tmMul(ms[2], y3), tmMul(ms[3], y4))
    z2s = (tmAdd(tmSq(tmNeg(cx)), tmSq(tmNeg(cy))),
           tmAdd(tmSq(tmSub(TM_ONE, cx)), tmSq(tmNeg(cy))),
           tmAdd(tmSq(tmSub(x3, cx)), tmSq(tmSub(y3, cy))),
           tmAdd(tmSq(tmSub(x4, cx)), tmSq(tmSub(y4, cy))))
    for k in range(4):
        if not checkSqrtI(max(0, tmLo(z2s[k])), tmHi(z2s[k]), us[2*k], us[2*k+1]): return False
        if not checkSqrtI(us[2*k], us[2*k+1], vs[2*k], vs[2*k+1]): return False
    if not (0 < wjlo and all(wh >= 0 for wh in whis)): return False
    if not (vs[2*jWin+1] > 0 and wjlo * vs[2*jWin+1] <= tmLo(ms[jWin]) * S): return False
    tot_o = 0
    for k in range(4):
        if k == jWin: continue
        if not (vs[2*k] > 0 and max(0, tmHi(ms[k])) * S <= whis[k] * vs[2*k]): return False
        tot_o += whis[k]
    return tot_o < wjlo

def ivSgnTm(t): return 1 if 0 <= tmLo(t) else (-1 if tmHi(t) <= 0 else 0)

def checkLeafDzSign(row, bc, lw, p):
    if not (0 <= p < 6): return False
    x3, y3, x4, y4 = boxCoordTms(bc)
    r2s = boxR2Tms(x3, y3, x4, y4); ds = boxDTms(x3, y3, x4, y4)
    if not checkLamWit(row, r2s, lw): return False
    sgns = [ivSgnTm(ds[k]) for k in range(4)]
    ks = -(sgns[0] * sgns[1])
    if ks not in (1, -1): return False
    es = mkETms(row, lw[0])
    sp = tmSub(es[p], lw[2])
    u, v = ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))[p]
    ps = ks * sgns[u] * sgns[v]
    return (ps == 1 and tmHi(sp) <= 0) or (ps == -1 and 0 <= tmLo(sp))


def checkPhiWPosD8(rlo, rhi, slo, shi, wlo, whi):
    if not (0 <= rlo <= rhi and 0 < slo <= shi and 0 <= wlo <= whi): return False
    dhi = S4 + shi*rlo*S2 + shi*shi*rlo*rlo; dlo = S4 + slo*rhi*S2 + slo*slo*rhi*rhi
    return wlo*dhi <= rlo*rlo*S3 and rhi*rhi*S3 <= whi*dlo


def checkPhiWNegD8(rlo, rhi, slo, shi, wlo, whi):
    if not (0 <= rlo <= rhi and 0 < slo <= shi and 0 <= wlo <= whi): return False
    ulo = fdiv(slo*rlo, S); uhi = cdiv(shi*rhi, S)
    duLo = S2 - ulo*S + ulo*ulo; duHi = S2 - uhi*S + uhi*uhi
    dlo = THREE_Q_S2 if (2*ulo <= S <= 2*uhi) else min(duLo, duHi); dhi = max(duLo, duHi)
    return wlo*dhi <= rlo*rlo*S and rhi*rhi*S <= whi*dlo


def checkLeafPhiRefD8(row, bc, w):
    lw, rs, slo, shi, ws = w
    x3, y3, x4, y4 = boxCoordTms(bc)
    r2s = boxR2Tms(x3, y3, x4, y4); ds = boxDTms(x3, y3, x4, y4)
    if not checkLamWit(row, r2s, lw): return False
    ks = -(ivSgnTm(ds[0]) * ivSgnTm(ds[1]))
    llo = max(S, tmLo(lw[2])); lhi = tmHi(lw[2])
    if not (ks in (1, -1) and S <= llo <= lhi and S <= slo <= shi and slo**3 <= llo*S2 and lhi*S2 <= shi**3):
        return False
    for p in range(6):
        if not checkSqrtI(max(0, tmLo(r2s[p])), min(S, tmHi(r2s[p])), rs[2*p], rs[2*p+1]): return False
        fn = checkPhiWPosD8 if rowEpsIsPos(row, p) else checkPhiWNegD8
        if not fn(rs[2*p], rs[2*p+1], slo, shi, ws[2*p], ws[2*p+1]): return False
    def imul(a, b):
        ps_ = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        return (fdiv(min(ps_), S), cdiv(max(ps_), S))
    def term(da, db, wl, wh):
        dab = tmMul(da, db)
        return imul((tmLo(dab), tmHi(dab)), (wl, wh))
    t0 = term(ds[0], ds[1], ws[0], ws[1]); t1 = term(ds[0], ds[2], ws[2], ws[3])
    t2 = term(ds[0], ds[3], ws[4], ws[5]); t3 = term(ds[1], ds[2], ws[6], ws[7])
    t4 = term(ds[1], ds[3], ws[8], ws[9]); t5 = term(ds[2], ds[3], ws[10], ws[11])
    phi = (t0[0]+t1[0]+t2[0]+t3[0]+t4[0]+t5[0], t0[1]+t1[1]+t2[1]+t3[1]+t4[1]+t5[1])
    return (phi[1] <= 0) if ks == 1 else (0 <= phi[0])

INV_S = 1.0 / S

def synthDivTm(num, den):
    dlo = tmLo(den) if tmLo(den) > 0 else (-tmHi(den) if tmHi(den) < 0 else 0)
    if dlo <= 0: return None
    dc = den[0] * INV_S
    if abs(dc) < 1e-12: return None
    nc = num[0] * INV_S; wc = nc / dc
    wl = (int(round(wc * S)),
          int(round(((num[1]*INV_S - wc*(den[1]*INV_S)) / dc) * S)),
          int(round(((num[2]*INV_S - wc*(den[2]*INV_S)) / dc) * S)),
          int(round(((num[3]*INV_S - wc*(den[3]*INV_S)) / dc) * S)),
          int(round(((num[4]*INV_S - wc*(den[4]*INV_S)) / dc) * S)), 0)
    res = tmSub(num, tmMul(den, wl))
    r = cdiv(tmMaxAbs(res) * S, dlo)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)

def synthInvTm(a): return synthDivTm(TM_ONE, a)

def synthPowNeg32(r2):
    r2lo = tmLo(r2)
    if r2lo <= 0: return None
    c0 = r2[0] * INV_S
    if c0 <= 1e-12: return None
    yc = c0 ** (-1.5); dy = -1.5 * (c0 ** (-2.5))
    wl = (int(round(yc * S)), int(round(dy * r2[1])), int(round(dy * r2[2])),
          int(round(dy * r2[3])), int(round(dy * r2[4])), 0)
    ylo = tmLo(wl)
    if ylo <= 0: return None
    res = tmSub(TM_ONE, tmMul(tmSq(tmMul(wl, r2)), r2))
    rhs = tmMaxAbs(res) * S4; d = r2lo * r2lo * r2lo
    if rhs <= ylo * ylo * d:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, d))
        while r * (2 * ylo - r) * d < rhs: r += 1
    else:
        r = cdiv(rhs, ylo * d)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)


def synthPowNeg52(r2):
    r2lo = tmLo(r2)
    if r2lo <= 0: return None
    c0 = r2[0] * INV_S
    if c0 <= 1e-12: return None
    yc = c0 ** (-2.5); dy = -2.5 * (c0 ** (-3.5))
    wl = (int(round(yc * S)), int(round(dy * r2[1])), int(round(dy * r2[2])),
          int(round(dy * r2[3])), int(round(dy * r2[4])), 0)
    ylo = tmLo(wl)
    if ylo <= 0: return None
    res = tmSub(TM_ONE, tmMul(tmSq(tmMul(wl, tmSq(r2))), r2))
    rhs = tmMaxAbs(res) * S6; d = r2lo ** 5
    if rhs <= ylo * ylo * d:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, d))
        while r * (2 * ylo - r) * d < rhs: r += 1
    else:
        r = cdiv(rhs, ylo * d)
    return (wl[0], wl[1], wl[2], wl[3], wl[4], r)


def synthCTmInvSqrt(zt):
    zlo = ctmNormLo(zt)
    if zlo <= 0: return None
    zc = complex(zt[0][0]*INV_S, zt[1][0]*INV_S)
    if length(zc) < 1e-12: return None
    yc = 1.0 / root(zc); dy = -0.5 * yc / zc
    d1 = dy * complex(zt[0][1]*INV_S, zt[1][1]*INV_S); d2 = dy * complex(zt[0][2]*INV_S, zt[1][2]*INV_S)
    d3 = dy * complex(zt[0][3]*INV_S, zt[1][3]*INV_S); d4 = dy * complex(zt[0][4]*INV_S, zt[1][4]*INV_S)
    wl = ((int(round(yc.real*S)), int(round(d1.real*S)), int(round(d2.real*S)), int(round(d3.real*S)), int(round(d4.real*S)), 0),
          (int(round(yc.imag*S)), int(round(d1.imag*S)), int(round(d2.imag*S)), int(round(d3.imag*S)), int(round(d4.imag*S)), 0))
    ylo = ctmNormLo(wl)
    if ylo <= 0: return None
    res = ctmSub(CTM_ONE, ctmMul(wl, ctmMul(wl, zt)))
    rhs = ctmNormHi(res) * S2
    if rhs <= ylo * ylo * zlo:
        r = ylo - isqrt_floor(ylo * ylo - cdiv(rhs, zlo))
        while r * (2 * ylo - r) * zlo < rhs: r += 1
    else:
        r = cdiv(rhs, ylo * zlo)
    return ((wl[0][0], wl[0][1], wl[0][2], wl[0][3], wl[0][4], r),
            (wl[1][0], wl[1][1], wl[1][2], wl[1][3], wl[1][4], r))


def synthCTmDiv(num, den):
    dlo = ctmNormLo(den)
    if dlo <= 0: return None
    dc = complex(den[0][0]*INV_S, den[1][0]*INV_S)
    if abs(dc) < 1e-12: return None
    nc = complex(num[0][0]*INV_S, num[1][0]*INV_S); wc = nc / dc
    g = [(complex(num[0][k]*INV_S, num[1][k]*INV_S) - wc * complex(den[0][k]*INV_S, den[1][k]*INV_S)) / dc for k in range(1, 5)]
    wl = ((int(round(wc.real*S)), int(round(g[0].real*S)), int(round(g[1].real*S)), int(round(g[2].real*S)), int(round(g[3].real*S)), 0),
          (int(round(wc.imag*S)), int(round(g[0].imag*S)), int(round(g[1].imag*S)), int(round(g[2].imag*S)), int(round(g[3].imag*S)), 0))
    res = ctmSub(num, ctmMul(den, wl))
    r = cdiv(ctmNormHi(res) * S, dlo)
    return ((wl[0][0], wl[0][1], wl[0][2], wl[0][3], wl[0][4], r),
            (wl[1][0], wl[1][1], wl[1][2], wl[1][3], wl[1][4], r))


def inv8_float(M):
    A = [list(row) + [1.0+0j if i==j else 0.0+0j for j in range(8)] for i, row in enumerate(M)]
    for col in range(8):
        piv = max(range(col, 8), key=lambda r: length(A[r][col]))
        if length(A[piv][col]) < 1e-13: return None
        A[col], A[piv] = A[piv], A[col]
        inv_p = 1.0 / A[col][col]
        A[col] = [x * inv_p for x in A[col]]
        for r in range(8):
            if r != col and A[r][col] != 0j:
                f = A[r][col]; Ar = A[r]; Ac = A[col]
                for c in range(col, 16): Ar[c] -= f * Ac[c]
    return [row[8:] for row in A]


def synthContractBox(oldBox, ztm):
    gsum = tmGsum(ztm); c = ztm[0]; r = ztm[5]
    newBox = []
    for ax in range(4):
        oldIv = oldBox[ax]; gAx = ztm[ax + 1]; otherG = gsum - iabs(gAx); bound = otherG + r
        mid = fdiv(oldIv[0] + oldIv[1], 2); half = oldIv[1] - mid
        lo, hi = oldIv
        if half > 0 and gAx != 0:
            if gAx > 0:
                nlo = mid + fdiv((-c - bound) * half, gAx)
                nhi = mid + cdiv((bound - c) * half, gAx)
            else:
                ga = -gAx
                nlo = mid + fdiv((c - bound) * half, ga)
                nhi = mid + cdiv((c + bound) * half, ga)
            lo = max(oldIv[0], nlo); hi = min(oldIv[1], nhi)
            if lo > hi: return "EMPTY"
        newBox.append((lo, hi))
    nb = tuple(newBox)
    vol_old = 1; vol_new = 1
    for a in range(4):
        vol_old *= max(1, oldBox[a][1] - oldBox[a][0])
        vol_new *= max(1, nb[a][1] - nb[a][0])
    if vol_new * 100 > vol_old * 85: return None
    return nb if checkContractZeroTm(oldBox, nb, ztm) else None


def synthIr3(r2s):
    ws = []
    for p in range(6):
        w = synthPowNeg32(r2s[p])
        if w is None: return None
        ws.append(w)
    return tuple(ws)


def synthIr5(r2s):
    ws = []
    for p in range(6):
        w = synthPowNeg52(r2s[p])
        if w is None: return None
        ws.append(w)
    return tuple(ws)


def synthLam(row, ir3):
    es = mkETms(row, ir3)
    a0 = tmAdd(es[0], es[5]); p0 = tmMul(es[0], es[5])
    a1 = tmAdd(es[1], es[4]); p1 = tmMul(es[1], es[4])
    a2 = tmAdd(es[2], es[3]); p2 = tmMul(es[2], es[3])
    best = None; bw = 1 << 200
    for eqIdx, (num, den) in enumerate(((tmSub(p0, p1), tmSub(a0, a1)),
                                        (tmSub(p0, p2), tmSub(a0, a2)),
                                        (tmSub(p1, p2), tmSub(a1, a2)))):
        lt = synthDivTm(num, den)
        if lt is not None:
            w = tmRad(lt)
            if tmHi(lt) <= S: return (ir3, eqIdx, lt)
            if w < bw: bw = w; best = (ir3, eqIdx, lt)
    return best


def synthRefMass(row, r2s, ds, lw):
    es = mkETms(row, lw[0]); lam = lw[2]
    ss = [tmSub(es[p], lam) for p in range(6)]
    d_mags = [tmLo(ds[k]) if tmLo(ds[k]) > 0 else (-tmHi(ds[k]) if tmHi(ds[k]) < 0 else 0) for k in range(4)]
    s_mags = [tmLo(ss[p]) if tmLo(ss[p]) > 0 else (-tmHi(ss[p]) if tmHi(ss[p]) < 0 else 0) for p in range(6)]
    # Sort candidate kRef by largest |D_kRef| * min |S|, try top 2 only!
    k_cands = [k for k in range(4) if d_mags[k] > 0]
    k_cands.sort(key=lambda k: -d_mags[k])
    best = None; best_w = 1 << 200
    for kRef in k_cands[:2]:
        ixs = [0, 0, 0, 0]; rs = [None]*4; ok = True
        rs[kRef] = TM_ONE
        for l in range(4):
            if l == kRef: continue
            # Pick best ia by largest |S_{ia, l}| directly!
            ia_cands = [ia for ia in range(4) if ia != kRef and ia != l and s_mags[PAIR_IDX[(ia, l)]] > 0]
            if not ia_cands: ok = False; break
            ia = max(ia_cands, key=lambda x: s_mags[PAIR_IDX[(x, l)]])
            rt = synthDivTm(tmMul(ds[l], ss[PAIR_IDX[(ia, kRef)]]), tmMul(ds[kRef], ss[PAIR_IDX[(ia, l)]]))
            if rt is None:
                # Fallback to other ia
                for ia2 in ia_cands:
                    if ia2 == ia: continue
                    rt = synthDivTm(tmMul(ds[l], ss[PAIR_IDX[(ia2, kRef)]]), tmMul(ds[kRef], ss[PAIR_IDX[(ia2, l)]]))
                    if rt is not None: ia = ia2; break
            if rt is None: ok = False; break
            ixs[l] = ia; rs[l] = rt
        if not ok: continue
        sumR = tmAdd(tmAdd(rs[0], rs[1]), tmAdd(rs[2], rs[3]))
        mRef = synthInvTm(sumR)
        if mRef is None: continue
        ms = tuple(tmMul(rs[l], mRef) for l in range(4))
        mw = max(tmRad(m) for m in ms)
        if mw < best_w:
            best_w = mw; best = ((lw, kRef, tuple(ixs), tuple(rs), mRef), ms)
            if mw < (S >> 5): break
    return best


def float_rump_check(Pinv, B8):
    """Fast 0.15ms float pre-filter for const & lin Rump before running big-int rumpErrMat!"""
    # Compute E = I - Pinv * B8 in float complex Tm4 (c, g0, g1, g2, g3, r_abs)!
    Ec = [[0j]*8 for _ in range(8)]
    Eg = [[[0j]*8 for _ in range(8)] for _ in range(4)]
    Er = [[0.0]*8 for _ in range(8)]
    B_c = [[complex(B8[r][c][0][0]*INV_S, B8[r][c][1][0]*INV_S) for c in range(8)] for r in range(8)]
    B_g = [[[complex(B8[r][c][0][k+1]*INV_S, B8[r][c][1][k+1]*INV_S) for c in range(8)] for r in range(8)] for k in range(4)]
    B_r = [[(B8[r][c][0][5] + B8[r][c][1][5])*INV_S for c in range(8)] for r in range(8)]
    max_const = 0.0
    for i in range(8):
        p = Pinv[i]; rsum = 0.0
        for j in range(8):
            c = 1.0+0j if i == j else 0j
            g0 = g1 = g2 = g3 = 0j; rad = 0.0
            for k in range(8):
                pk = p[k]
                c -= pk * B_c[k][j]
                g0 -= pk * B_g[0][k][j]; g1 -= pk * B_g[1][k][j]
                g2 -= pk * B_g[2][k][j]; g3 -= pk * B_g[3][k][j]
                rad += (abs(pk.real) + abs(pk.imag)) * B_r[k][j]
            Ec[i][j] = c; Eg[0][i][j] = g0; Eg[1][i][j] = g1; Eg[2][i][j] = g2; Eg[3][i][j] = g3; Er[i][j] = rad
            rsum += abs(c.real)+abs(c.imag)+abs(g0.real)+abs(g0.imag)+abs(g1.real)+abs(g1.imag)+abs(g2.real)+abs(g2.imag)+abs(g3.real)+abs(g3.imag)+rad
        if rsum > max_const: max_const = rsum
    if max_const < 1.05: return "const"
    if max_const > 5.0: return None
    # Quick float check for lin_rump!
    e1n = [[sum(abs(Eg[k][i][j].real)+abs(Eg[k][i][j].imag) for k in range(4)) for j in range(8)] for i in range(8)]
    ern = [[abs(Ec[i][j].real)+abs(Ec[i][j].imag)+Er[i][j] for j in range(8)] for i in range(8)]
    for i in range(8):
        rsum = 0.0
        for j in range(8):
            # Sum |Eg_a * Eg_b| for a==b and |Eg_a*Eg_b + Eg_b*Eg_a| for a<b
            s = ern[i][j] + sum(e1n[i][k] * ern[k][j] for k in range(8))
            for a in range(4):
                Ea = Eg[a][i]
                v = sum(Ea[k] * Eg[a][k][j] for k in range(8))
                s += abs(v.real) + abs(v.imag)
                for b in range(a+1, 4):
                    Eb = Eg[b][i]
                    v2 = sum(Ea[k]*Eg[b][k][j] + Eb[k]*Eg[a][k][j] for k in range(8))
                    s += abs(v2.real) + abs(v2.imag)
            rsum += s
        if rsum >= 1.05: return None
    return "lin"

ZERO_MAT8 = tuple(tuple((0, 0) for _ in range(8)) for _ in range(8))

def synthOneSurvRump(row, ms, qs, ilam, ir3, ir5, yzs, ip, idx):
    reQP, imQP = comboQP(ip, idx); p2 = comboP2(ip, idx)
    rTm = synthDivTm(imQP, p2)
    if rTm is None: return None
    if tmHi(rTm) <= 0:
        return (idx, 0, rTm, 1, 1, CTM_ZERO, CTM_ZERO, ZERO_MAT8, False)
    rmid = rTm[0] * INV_S
    sc = max(1, int(round(S / math.hypot(1.0, rmid))))
    a4, b4 = COMBO_SIGNS[idx]
    bns = [ctmMul((tmConst(b4[k]*sc), tmScaleS(-a4[k]*sc, rTm)), yzs[k]) for k in range(4)]

    # Order permTags by placing the two lightest bodies in (pL1, pL2); try top 2 only!
    m_mids = [ms[k][0] for k in range(4)]
    perm_order = sorted(range(4), key=lambda pt: m_mids[PERMS[pt][0]] + m_mids[PERMS[pt][1]])
    for p_idx, permTag in enumerate(perm_order[:2]):
        pL1, pL2, pH1, pH2 = PERMS[permTag]
        mL1 = ctmReal(ms[pL1]); mL2 = ctmReal(ms[pL2]); mL = ctmAdd(mL1, mL2)
        w1 = synthCTmDiv(mL1, mL); w2 = synthCTmDiv(mL2, mL)
        if w1 is None or w2 is None: continue
        bhL1 = complex(bns[pL1][0][0]*INV_S, bns[pL1][1][0]*INV_S)
        bhL2 = complex(bns[pL2][0][0]*INV_S, bns[pL2][1][0]*INV_S)
        bhH2 = complex(bns[pH2][0][0]*INV_S, bns[pH2][1][0]*INV_S)
        w1c = complex(w1[0][0]*INV_S, w1[1][0]*INV_S); w2c = complex(w2[0][0]*INV_S, w2[1][0]*INV_S)
        mH2c = ms[pH2][0] * INV_S
        u4c = w1c*bhL1 + w2c*bhL2; u5c = bhL1 - bhL2; u6c = mH2c*bhH2; v1c = w1c*w2c*u5c
        bnorm = max(length(u4c), length(u5c), length(u6c), length(v1c), 1e-6)
        cb = max(1, min(S * 64, int(round(S / bnorm))))
        B8 = buildB8CTm(permTag, ms, qs, row, ilam, ir3, ir5, w1, w2, bns, cb)
        C8 = [[complex(B8[r][c][0][0]*INV_S, B8[r][c][1][0]*INV_S) for c in range(8)] for r in range(8)]
        Pinv = inv8_float(C8)
        if Pinv is None: continue
        # Fast const-only division-free Rump (useLin = False ONLY -> zero rounding loss, < 35k hb/surv!)
        f_ok = float_rump_check(Pinv, B8)
        if f_ok != "const": continue
        P0 = tuple(tuple((int(round(Pinv[r][c].real * S)), int(round(Pinv[r][c].imag * S))) for c in range(8)) for r in range(8))
        if checkRump8Direct(P0, B8):
            return (idx, permTag, rTm, sc, cb, w1, w2, P0, False)
    return None

DUMMY_IR5 = tuple(TM_ZERO for _ in range(6))

def synthOneSurvContract(row, oldBox, reQP_old, oldYs, idx):
    subBox = synthContractBox(oldBox, reQP_old)
    if subBox is None or subBox == "EMPTY": return None
    x3, y3, x4, y4 = boxCoordTms(subBox)
    r2s = boxR2Tms(x3, y3, x4, y4); ds = boxDTms(x3, y3, x4, y4)
    ir3 = synthIr3(r2s)
    if ir3 is None: return None
    lw = synthLam(row, ir3)
    if lw is None: return None
    rm_res = synthRefMass(row, r2s, ds, lw)
    if rm_res is None: return None
    rmw, ms = rm_res
    cx = tmAdd(tmAdd(ms[1], tmMul(ms[2], x3)), tmMul(ms[3], x4))
    cy = tmAdd(tmMul(ms[2], y3), tmMul(ms[3], y4))
    zts = ((tmNeg(cx), tmNeg(cy)), (tmSub(TM_ONE, cx), tmNeg(cy)), (tmSub(x3, cx), tmSub(y3, cy)), (tmSub(x4, cx), tmSub(y4, cy)))
    ys = tuple(synthCTmInvSqrt(zts[k]) for k in range(4))
    if any(y is None for y in ys): return None
    if not all(checkSameBranch(oldYs[k], ys[k]) for k in range(4)): return None
    ip = mkPairIP10([ctmMul(ctmReal(ms[k]), ys[k]) for k in range(4)])
    reQP, imQP = comboQP(ip, idx)
    if 0 < tmLo(reQP) or tmHi(reQP) < 0 or tmHi(imQP) < 0:
        return (idx, subBox, rmw, TM_ZERO, DUMMY_IR5, ys, (CTM_ZERO,)*4, None)
    ilam = synthInvTm(lw[2])
    if ilam is None: return None
    ir5 = synthIr5(r2s)
    if ir5 is None: return None
    yzs = tuple(synthCTmDiv(ys[k], zts[k]) for k in range(4))
    if any(x is None for x in yzs): return None
    qs = (CTM_ZERO, CTM_ONE, (x3, y3), (x4, y4))
    sw = synthOneSurvRump(row, ms, qs, ilam, ir3, ir5, yzs, ip, idx)
    if sw is None: return None
    return (idx, subBox, rmw, ilam, ir5, ys, yzs, sw)


def mkDomBn(isDom, e):
    return CTM_ONE if isDom else ((0, 0, 0, 0, 0, e), (0, 0, 0, 0, 0, e))


def synth_dom_det8(row, r2s, lw, rmw, ms, x3, y3, x4, y4, zts):
    z_his = [ctmNormHi(zts[m]) for m in range(4)]
    z_los = [ctmNormLo(zts[m]) for m in range(4)]
    kDom = min(range(4), key=lambda m: z_his[m])
    other_lo = min(z_los[m] for m in range(4) if m != kDom)
    if other_lo <= 0 or z_his[kDom] * 2 > other_lo:
        return None
    es = [0, 0, 0, 0]
    for m in range(4):
        if m == kDom: continue
        num = (z_his[kDom] ** 3) * S2
        den = z_los[m] ** 3
        e = isqrt_floor((num + den - 1) // den)
        while e * e * den < num: e += 1
        es[m] = e
    bns = [mkDomBn(m == kDom, es[m]) for m in range(4)]
    ilam = synthInvTm(lw[2])
    if ilam is None: return None
    ir5 = synthIr5(r2s)
    if ir5 is None: return None
    qs = (CTM_ZERO, CTM_ONE, (x3, y3), (x4, y4))
    m_mids = [ms[k][0] for k in range(4)]
    perm_order = sorted(range(4), key=lambda pt: m_mids[PERMS[pt][0]] + m_mids[PERMS[pt][1]])
    for permTag in perm_order[:2]:
        pL1, pL2, pH1, pH2 = PERMS[permTag]
        mL1 = ctmReal(ms[pL1]); mL2 = ctmReal(ms[pL2]); mL = ctmAdd(mL1, mL2)
        w1 = synthCTmDiv(mL1, mL); w2 = synthCTmDiv(mL2, mL)
        if w1 is None or w2 is None: continue
        B8 = buildB8CTm(permTag, ms, qs, row, ilam, lw[0], ir5, w1, w2, bns, S)
        C8 = [[complex(B8[r][c][0][0]*INV_S, B8[r][c][1][0]*INV_S) for c in range(8)] for r in range(8)]
        Pinv = inv8_float(C8)
        if Pinv is None: continue
        if float_rump_check(Pinv, B8) != "const": continue
        P0 = tuple(tuple((int(round(Pinv[r][c].real * S)), int(round(Pinv[r][c].imag * S))) for c in range(8)) for r in range(8))
        if checkRump8Direct(P0, B8):
            return ("leafDomDet8", (rmw, ilam, ir5, kDom, permTag, S, w1, w2, P0, tuple(es)))
    return None


def quick_synthOneSurvRump(row, ms, qs, ilam, ir3, ir5, yzs, ip, idx):
    reQP, imQP = comboQP(ip, idx); p2 = comboP2(ip, idx)
    rTm = synthDivTm(imQP, p2)
    if rTm is None: return None
    if tmHi(rTm) <= 0:
        return (idx, 0, rTm, 1, 1, CTM_ZERO, CTM_ZERO, ZERO_MAT8, False)
    # Fast pre-filter: if rTm remainder alone > 0.08 * (1 + |r|), B8 Rump cannot possibly pass!
    rmid = rTm[0] * INV_S
    if rTm[5] * INV_S > 0.12 * math.hypot(1.0, rmid):
        return None
    sc = max(1, int(round(S / math.hypot(1.0, rmid))))
    a4, b4 = COMBO_SIGNS[idx]
    bns = [ctmMul((tmConst(b4[k]*sc), tmScaleS(-a4[k]*sc, rTm)), yzs[k]) for k in range(4)]
    m_mids = [ms[k][0] for k in range(4)]
    # Try pt=2 (0,2 lightest on Row 1!) + top 2 by lightest mass!
    perm_order = sorted(range(4), key=lambda pt: m_mids[PERMS[pt][0]] + m_mids[PERMS[pt][1]])
    for permTag in perm_order[:3]:
        pL1, pL2, pH1, pH2 = PERMS[permTag]
        mL1 = ctmReal(ms[pL1]); mL2 = ctmReal(ms[pL2]); mL = ctmAdd(mL1, mL2)
        w1 = synthCTmDiv(mL1, mL); w2 = synthCTmDiv(mL2, mL)
        if w1 is None or w2 is None: continue
        bhL1 = complex(bns[pL1][0][0]*INV_S, bns[pL1][1][0]*INV_S)
        bhL2 = complex(bns[pL2][0][0]*INV_S, bns[pL2][1][0]*INV_S)
        bhH2 = complex(bns[pH2][0][0]*INV_S, bns[pH2][1][0]*INV_S)
        w1c = complex(w1[0][0]*INV_S, w1[1][0]*INV_S); w2c = complex(w2[0][0]*INV_S, w2[1][0]*INV_S)
        mH2c = ms[pH2][0] * INV_S
        u4c = w1c*bhL1 + w2c*bhL2; u5c = bhL1 - bhL2; u6c = mH2c*bhH2; v1c = w1c*w2c*u5c
        bnorm = max(length(u4c), length(u5c), length(u6c), length(v1c), 1e-6)
        cb = max(1, min(S * 64, int(round(S / bnorm))))
        B8 = buildB8CTm(permTag, ms, qs, row, ilam, ir3, ir5, w1, w2, bns, cb)
        C8 = [[complex(B8[r][c][0][0]*INV_S, B8[r][c][1][0]*INV_S) for c in range(8)] for r in range(8)]
        Pinv = inv8_float(C8)
        if Pinv is None: continue
        f_ok = float_rump_check(Pinv, B8)
        if f_ok != "const": continue
        P0 = tuple(tuple((int(round(Pinv[r][c].real * S)), int(round(Pinv[r][c].imag * S))) for c in range(8)) for r in range(8))
        if checkRump8Direct(P0, B8):
            return (idx, permTag, rTm, sc, cb, w1, w2, P0, False)
    return None

RCAP_SMALL = 16
SMALL_MASS = 0.1
SURV_MAX = 16
CSURV_MAX = 16

def leaf_of_box(row, b, allow_contract=True):
    bc = clampBox(row, b)
    x3, y3, x4, y4 = boxCoordTms(bc)
    r2s = boxR2Tms(x3, y3, x4, y4)
    for p in range(6):
        if tmLo(r2s[p]) > S: return ("ofV1", ("leafO", p)), None, None
    ir3 = synthIr3(r2s)
    if ir3 is None: return None, None, None
    es = mkETms(row, ir3)
    det = mkDzDetTm(es)
    if 0 < tmLo(det) or tmHi(det) < 0: return ("ofV1", ("leafDzDet", ir3)), None, None
    if allow_contract:
        nb = synthContractBox(bc, det)
        if nb == "EMPTY": return ("ofV1", ("leafDzDet", ir3)), None, None
        if nb is not None: return None, ("contract", ir3, nb), det
    lw = synthLam(row, ir3)
    if lw is None: return None, None, det
    if tmHi(lw[2]) <= S: return ("ofV1", ("leafDzLam", lw)), None, det
    ds = boxDTms(x3, y3, x4, y4)
    for p in range(6):
        if checkLeafDzSign(row, bc, lw, p): return ("ofV1", ("leafDzSign", lw, p)), None, det
    ks = -(ivSgnTm(ds[0]) * ivSgnTm(ds[1]))
    llo = max(S, tmLo(lw[2])); lhi = tmHi(lw[2])
    if ks in (1, -1) and S <= llo <= lhi and lhi < (1 << 50):
        slo = max(S, icbrt_floor(llo * S2)); shi = icbrt_ceil(lhi * S2)
        if S <= slo <= shi and slo**3 <= llo*S2 and lhi*S2 <= shi**3:
            rs_l = []; ws_l = []; ok_p = True
            for p in range(6):
                a_lo = max(0, tmLo(r2s[p])); a_hi = min(S, tmHi(r2s[p]))
                if a_lo > a_hi: ok_p = False; break
                rlo = isqrt_floor(a_lo * S); rhi = isqrt_ceil(a_hi * S)
                rs_l.extend([rlo, rhi])
                if rowEpsIsPos(row, p):
                    dhi = S4 + shi*rlo*S2 + shi*shi*rlo*rlo; dlo = S4 + slo*rhi*S2 + slo*slo*rhi*rhi
                    wlo = (rlo*rlo*S3) // dhi; whi = (rhi*rhi*S3 + dlo - 1) // dlo
                else:
                    ulo = fdiv(slo*rlo, S); uhi = cdiv(shi*rhi, S)
                    duLo = S2 - ulo*S + ulo*ulo; duHi = S2 - uhi*S + uhi*uhi
                    dlo = THREE_Q_S2 if (2*ulo <= S <= 2*uhi) else min(duLo, duHi); dhi = max(duLo, duHi)
                    wlo = (rlo*rlo*S) // dhi; whi = (rhi*rhi*S + dlo - 1) // dlo
                ws_l.extend([wlo, whi])
            if ok_p:
                pw = (lw, tuple(rs_l), slo, shi, tuple(ws_l))
                if checkLeafPhiRefD8(row, bc, pw): return ("ofV1", ("leafPhiRef", pw)), None, det

    rm_res = synthRefMass(row, r2s, ds, lw)
    if rm_res is None: return None, None, det
    rmw, ms = rm_res
    rcap = RCAP_SMALL if min(tmHi(m) for m in ms) < int(SMALL_MASS * S) else 4
    cx = tmAdd(tmAdd(ms[1], tmMul(ms[2], x3)), tmMul(ms[3], x4))
    cy = tmAdd(tmMul(ms[2], y3), tmMul(ms[3], y4))
    zts = ((tmNeg(cx), tmNeg(cy)), (tmSub(TM_ONE, cx), tmNeg(cy)),
           (tmSub(x3, cx), tmSub(y3, cy)), (tmSub(x4, cx), tmSub(y4, cy)))
    dl = synth_dom_det8(row, r2s, lw, rmw, ms, x3, y3, x4, y4, zts)
    if dl is not None: return dl, None, det
    # RefT1
    z2s = tuple(tmAdd(tmSq(z[0]), tmSq(z[1])) for z in zts)
    us = []; vs = []; ok_uv = True
    for k in range(4):
        zlo = max(0, tmLo(z2s[k])); zhi = tmHi(z2s[k])
        if zhi < 0: ok_uv = False; break
        ulo = isqrt_floor(zlo*S); uhi = isqrt_ceil(zhi*S)
        vlo = isqrt_floor(ulo*S); vhi = isqrt_ceil(uhi*S)
        us.extend([ulo, uhi]); vs.extend([vlo, vhi])
    if ok_uv:
        for jWin in range(4):
            if vs[2*jWin+1] <= 0 or tmLo(ms[jWin]) <= 0: continue
            if any(vs[2*k] <= 0 for k in range(4) if k != jWin): continue
            wjlo = (tmLo(ms[jWin]) * S) // vs[2*jWin+1]
            whis = [0 if k == jWin else cdiv(max(0, tmHi(ms[k])) * S, vs[2*k]) for k in range(4)]
            if wjlo > 0 and sum(whis) < wjlo:
                tw = (rmw, jWin, tuple(us), tuple(vs), wjlo, tuple(whis))
                if checkLeafRefT1(row, bc, tw): return ("ofV1", ("leafRefT1", tw)), None, det
    ys = tuple(synthCTmInvSqrt(zts[k]) for k in range(4))
    if any(y is None for y in ys): return None, None, det
    ip = mkPairIP10([ctmMul(ctmReal(ms[k]), ys[k]) for k in range(4)])
    surv_idxs = []; re_qps = {}
    for idx in range(128):
        reQP, imQP = comboQP(ip, idx)
        if 0 < tmLo(reQP) or tmHi(reQP) < 0 or tmHi(imQP) < 0: continue
        surv_idxs.append(idx); re_qps[idx] = reQP
    if not surv_idxs:
        return ("ofV1", ("leafDet8", (rmw, ys, TM_ZERO, DUMMY_IR5, (CTM_ZERO,)*4, [], []))), None, det
    if len(surv_idxs) <= SURV_MAX:
        max_yrad = max(ys[k][0][5] + ys[k][1][5] for k in range(4)) * INV_S
        ilam = None; ir5 = None; yzs = None; hasMat = False
        if max_yrad <= 0.08:
            ilam = synthInvTm(lw[2])
            ir5 = synthIr5(r2s) if ilam is not None else None
            yzs = tuple(synthCTmDiv(ys[k], zts[k]) for k in range(4)) if ir5 is not None else (None,)
            hasMat = (ilam is not None and ir5 is not None and all(x is not None for x in yzs))
        qs = (CTM_ZERO, CTM_ONE, (x3, y3), (x4, y4))
        survs = []; csurvs = []; ok_all = True; n_rump = 0
        # Sort surv_idxs: try pure contraction FIRST on asymmetric reQP!
        for idx in surv_idxs:
            rq = re_qps[idx]
            lo_a = abs(tmLo(rq)); hi_a = abs(tmHi(rq))
            asym = (min(lo_a, hi_a) * 4 < max(lo_a, hi_a))
            done_idx = False
            if (asym or len(surv_idxs) > 4) and len(csurvs) < CSURV_MAX:
                cw = synthOneSurvContract(row, bc, rq, ys, idx)
                if cw is not None and (cw[7] is None or cw[7][7] == ZERO_MAT8):
                    csurvs.append(cw); done_idx = True
            if not done_idx:
                sw = quick_synthOneSurvRump(row, ms, qs, ilam, ir3, ir5, yzs, ip, idx) if hasMat else None
                if sw is not None:
                    if sw[7] != ZERO_MAT8: n_rump += 1
                    if n_rump > rcap: ok_all = False; break
                    survs.append(sw)
                else:
                    cw = synthOneSurvContract(row, bc, rq, ys, idx) if len(csurvs) < CSURV_MAX else None
                    if cw is not None:
                        if cw[7] is not None and cw[7][7] != ZERO_MAT8: n_rump += 1
                        if n_rump > rcap: ok_all = False; break
                        csurvs.append(cw)
                    else:
                        ok_all = False; break
        if ok_all:
            w = (rmw, ys, ilam if survs else TM_ZERO, ir5 if survs else DUMMY_IR5,
                 yzs if survs else (CTM_ZERO,)*4, survs, csurvs)
            return ("ofV1", ("leafDet8", w)), None, det
    return None, None, det

