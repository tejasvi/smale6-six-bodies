"""Second order models of complex functions on a box, whole numbers at scale 2^40, packed into one large number: the same operations, in the same order, as the
Lean functions that the kernel runs."""
import os
SCALE = 1 << 40
SCALE_M1 = SCALE - 1
W3_RE = -(1 << 39)
W3_IM = 952205001410
PW = 144
PB = 1 << 66
PB_SAFE = 1 << 64
PPROD_BIAS = 1 << 140
MASK144 = (1 << 144) - 1
SH_LIST = [0, 7 * PW, 8 * PW, 10 * PW, 14 * PW, 15 * PW, 17 * PW, 16 * PW, 18 * PW, 20 * PW]
SH0, SH1, SH2, SH3, SH4, SH5, SH6, SH7, SH8, SH9 = SH_LIST

def _mk_mask10(val):
    acc = 0
    for sh in SH_LIST:
        acc += val << sh
    return acc

def _mk_mask_all(count, val):
    acc = 0
    for k in range(count):
        acc += val << k * PW
    return acc
BM10 = _mk_mask10(PB)
BM10_2 = 2 * BM10
BM10_SQ2 = 2 * BM10 * BM10
PBIAS_ALL = _mk_mask_all(41, PPROD_BIAS)
MASK10_HI104 = _mk_mask10((1 << 104) - 1 << 40)
SUB_BIAS10 = _mk_mask10((1 << 100) - PB)
ROOT_K_CANDS = [1, 2, 4, 8, 12]

def cNormHi(r: int, i: int) -> int:
    ar = abs(r)
    ai = abs(i)
    if ar >= ai:
        return ar + (5 * ai + 11) // 12
    else:
        return ai + (5 * ar + 11) // 12

def nNormHi(ar: int, ai: int) -> int:
    if ar >= ai:
        return ar + (5 * ai + 11) // 12
    else:
        return ai + (5 * ar + 11) // 12

def nNormLo(ar: int, ai: int) -> int:
    a, b = (ar, ai) if ar >= ai else (ai, ar)
    q = (12 * a + 5 * b) // 13
    return a if a >= q else q

def getSlot(X: int, sh: int) -> int:
    return (X >> sh & MASK144) - PB

def slotAbs(X: int, sh: int) -> int:
    v = X >> sh & MASK144
    return v - PB if v >= PB else PB - v

def biasInt(x: int) -> int:
    return PB + x

def natCbrt(n: int) -> int:
    if n == 0:
        return 0
    lo, hi = (0, n + 1)
    for _ in range(140):
        if hi <= lo + 1:
            return lo
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo

def hornerD2Hi(csHi, X: int) -> int:
    if len(csHi) < 2:
        return 0
    acc = 0
    for k in range(len(csHi) - 1, 1, -1):
        acc = k * (k - 1) * csHi[k] + (X * acc + SCALE_M1) // SCALE
    return acc

def rootQuadCheck(e1: int, e2: int, YN: int, ccHi: int, csHi, kNum: int):
    d = 16 - kNum
    R = (16 * e2 + d - 1) // d + 1
    S2 = hornerD2Hi(csHi, ccHi + R)
    yr = (YN * R + SCALE_M1) // SCALE
    lip = e1 + (yr * S2 + SCALE_M1) // SCALE
    if 16 * lip <= kNum * SCALE and 16 * e2 <= d * R:
        return R
    return None

class TM2P:
    __slots__ = ('R', 'I', 'n0', 'n1', 'n2', 'rem', 'ok')

    def __init__(self, R: int, I: int, n0: int, n1: int, n2: int, rem: int, ok: bool):
        self.R = R
        self.I = I
        self.n0 = n0
        self.n1 = n1
        self.n2 = n2
        self.rem = rem
        self.ok = ok

    def c0(self) -> complex:
        return complex(getSlot(self.R, SH0) / SCALE, getSlot(self.I, SH0) / SCALE)

    def slots(self):
        return [(getSlot(self.R, sh), getSlot(self.I, sh)) for sh in SH_LIST]
P_FAIL = TM2P(BM10, BM10, 0, 0, 0, 0, False)
P_ZERO = TM2P(BM10, BM10, 0, 0, 0, 0, True)
P_ONE = TM2P(BM10 + SCALE, BM10, SCALE, 0, 0, 0, True)

def pConst(r: int, i: int) -> TM2P:
    n0 = cNormHi(r, i)
    if n0 < PB_SAFE:
        return TM2P(BM10 - PB + biasInt(r), BM10 - PB + biasInt(i), n0, 0, 0, 0, True)
    return P_FAIL

def pVar1(mid: int, rad: int) -> TM2P:
    n0 = abs(mid)
    n1 = abs(rad)
    if n0 + n1 < PB_SAFE:
        return TM2P(BM10 - PB - (PB << SH1) + biasInt(mid) + (biasInt(rad) << SH1), BM10, n0, n1, 0, 0, True)
    return P_FAIL

def pVar2(mid: int, rad: int) -> TM2P:
    n0 = abs(mid)
    n1 = abs(rad)
    if n0 + n1 < PB_SAFE:
        return TM2P(BM10 - PB - (PB << SH2) + biasInt(mid) + (biasInt(rad) << SH2), BM10, n0, n1, 0, 0, True)
    return P_FAIL

def pVar3(midR: int, midI: int, rad: int) -> TM2P:
    n0 = cNormHi(midR, midI)
    n1 = abs(rad)
    if n0 + n1 < PB_SAFE:
        return TM2P(BM10 - PB - (PB << SH3) + biasInt(midR) + (biasInt(rad) << SH3), BM10 - PB + biasInt(midI), n0, n1, 0, 0, True)
    return P_FAIL

def pPolyPart(a: TM2P) -> TM2P:
    return TM2P(a.R, a.I, a.n0, a.n1, a.n2, 0, a.ok)

def pAddRem(a: TM2P, d: int) -> TM2P:
    return TM2P(a.R, a.I, a.n0, a.n1, a.n2, a.rem + d, a.ok)

def pTighten(a: TM2P) -> TM2P:
    if not a.ok:
        return P_FAIL
    n0 = nNormHi(slotAbs(a.R, SH0), slotAbs(a.I, SH0))
    n1 = nNormHi(slotAbs(a.R, SH1), slotAbs(a.I, SH1)) + nNormHi(slotAbs(a.R, SH2), slotAbs(a.I, SH2)) + nNormHi(slotAbs(a.R, SH3), slotAbs(a.I, SH3))
    n2 = nNormHi(slotAbs(a.R, SH4), slotAbs(a.I, SH4)) + nNormHi(slotAbs(a.R, SH5), slotAbs(a.I, SH5)) + nNormHi(slotAbs(a.R, SH6), slotAbs(a.I, SH6)) + nNormHi(slotAbs(a.R, SH7), slotAbs(a.I, SH7)) + nNormHi(slotAbs(a.R, SH8), slotAbs(a.I, SH8)) + nNormHi(slotAbs(a.R, SH9), slotAbs(a.I, SH9))
    if n0 + n1 + n2 < PB_SAFE:
        return TM2P(a.R, a.I, n0, n1, n2, a.rem, True)
    return P_FAIL

def pAdd(a: TM2P, b: TM2P) -> TM2P:
    if not (a.ok and b.ok):
        return P_FAIL
    nn0 = a.n0 + b.n0
    nn1 = a.n1 + b.n1
    nn2 = a.n2 + b.n2
    nR = a.R + b.R - BM10
    nI = a.I + b.I - BM10
    if nn0 + nn1 + nn2 < PB_SAFE:
        return TM2P(nR, nI, nn0, nn1, nn2, a.rem + b.rem, True)
    return pTighten(TM2P(nR, nI, nn0, nn1, nn2, a.rem + b.rem, True))

def pSub(a: TM2P, b: TM2P) -> TM2P:
    if not (a.ok and b.ok):
        return P_FAIL
    nn0 = a.n0 + b.n0
    nn1 = a.n1 + b.n1
    nn2 = a.n2 + b.n2
    nR = a.R + BM10 - b.R
    nI = a.I + BM10 - b.I
    if nn0 + nn1 + nn2 < PB_SAFE:
        return TM2P(nR, nI, nn0, nn1, nn2, a.rem + b.rem, True)
    return pTighten(TM2P(nR, nI, nn0, nn1, nn2, a.rem + b.rem, True))

def pNeg(a: TM2P) -> TM2P:
    if not a.ok:
        return P_FAIL
    return TM2P(BM10_2 - a.R, BM10_2 - a.I, a.n0, a.n1, a.n2, a.rem, True)

def pScaleNat(n: int, a: TM2P) -> TM2P:
    if not a.ok:
        return P_FAIL
    if n == 0:
        return P_ZERO
    nn0 = n * a.n0
    nn1 = n * a.n1
    nn2 = n * a.n2
    if nn0 + nn1 + nn2 < PB_SAFE:
        sub = (n - 1) * BM10
        return TM2P(n * a.R - sub, n * a.I - sub, nn0, nn1, nn2, n * a.rem, True)
    return P_FAIL

def pMul(a: TM2P, b: TM2P) -> TM2P:
    if not (a.ok and b.ok):
        return P_FAIL
    rSum = a.R + b.R
    iSum = a.I + b.I
    rawR = PBIAS_ALL + a.R * b.R + BM10 * iSum - (a.I * b.I + BM10 * rSum)
    rawI = PBIAS_ALL + a.R * b.I + a.I * b.R + BM10_SQ2 - BM10 * (rSum + iSum)
    nR = ((rawR & MASK10_HI104) >> 40) - SUB_BIAS10
    nI = ((rawI & MASK10_HI104) >> 40) - SUB_BIAS10
    nn0 = (a.n0 * b.n0 + SCALE_M1 >> 40) + 2
    nn1 = (a.n0 * b.n1 + a.n1 * b.n0 + SCALE_M1 >> 40) + 8
    nn2 = (a.n0 * b.n2 + a.n1 * b.n1 + a.n2 * b.n0 + SCALE_M1 >> 40) + 17
    aP = a.n0 + a.n1 + a.n2
    bP = b.n0 + b.n1 + b.n2
    nrem = (a.n1 * b.n2 + a.n2 * b.n1 + a.n2 * b.n2 + aP * b.rem + bP * a.rem + a.rem * b.rem + SCALE_M1 >> 40) + 20
    if nn0 + nn1 + nn2 < PB_SAFE:
        return TM2P(nR, nI, nn0, nn1, nn2, nrem, True)
    elif nn0 + nn1 + nn2 < PB:
        return pTighten(TM2P(nR, nI, nn0, nn1, nn2, nrem, True))
    return P_FAIL

def pSq(a: TM2P) -> TM2P:
    return pMul(a, a)

def pPow3(a: TM2P) -> TM2P:
    return pMul(pSq(a), a)

def pPow4(a: TM2P) -> TM2P:
    return pSq(pSq(a))

def pPow5(a: TM2P) -> TM2P:
    return pMul(pPow4(a), a)

def pScaleC(cr: int, ci: int, a: TM2P) -> TM2P:
    return pMul(pConst(cr, ci), a)

def pMulW3(a: TM2P) -> TM2P:
    err = (a.n0 + a.n1 + a.n2 + a.rem + SCALE_M1 >> 40) + 1
    return pAddRem(pMul(pConst(W3_RE, W3_IM), a), err)

def pMulW3Sq(a: TM2P) -> TM2P:
    err = (a.n0 + a.n1 + a.n2 + a.rem + SCALE_M1 >> 40) + 1
    return pAddRem(pMul(pConst(W3_RE, -W3_IM), a), err)

def pTailExact(a: TM2P) -> int:
    return nNormHi(slotAbs(a.R, SH1), slotAbs(a.I, SH1)) + nNormHi(slotAbs(a.R, SH2), slotAbs(a.I, SH2)) + nNormHi(slotAbs(a.R, SH3), slotAbs(a.I, SH3)) + nNormHi(slotAbs(a.R, SH4), slotAbs(a.I, SH4)) + nNormHi(slotAbs(a.R, SH5), slotAbs(a.I, SH5)) + nNormHi(slotAbs(a.R, SH6), slotAbs(a.I, SH6)) + nNormHi(slotAbs(a.R, SH7), slotAbs(a.I, SH7)) + nNormHi(slotAbs(a.R, SH8), slotAbs(a.I, SH8)) + nNormHi(slotAbs(a.R, SH9), slotAbs(a.I, SH9)) + a.rem

def pHi(a: TM2P) -> int:
    return nNormHi(slotAbs(a.R, SH0), slotAbs(a.I, SH0)) + pTailExact(a)

def pLo(a: TM2P) -> int:
    v = nNormLo(slotAbs(a.R, SH0), slotAbs(a.I, SH0)) - pTailExact(a)
    return v if v > 0 else 0

def pReLo(a: TM2P) -> int:
    return getSlot(a.R, SH0) - pTailExact(a)

def pReHi(a: TM2P) -> int:
    return getSlot(a.R, SH0) + pTailExact(a)

def pImLo(a: TM2P) -> int:
    return getSlot(a.I, SH0) - pTailExact(a)

def pImHi(a: TM2P) -> int:
    return getSlot(a.I, SH0) + pTailExact(a)

def pNz(a: TM2P) -> bool:
    return a.ok and pTailExact(a) < nNormLo(slotAbs(a.R, SH0), slotAbs(a.I, SH0))

def pPrecond4D(F: TM2P, G: TM2P, w0: int, w1: int, w2: int, w3: int) -> bool:
    if not (F.ok and G.ok):
        return False
    L0 = w0 * getSlot(F.R, SH0) + w1 * getSlot(F.I, SH0) + w2 * getSlot(G.R, SH0) + w3 * getSlot(G.I, SH0)
    L1 = w0 * getSlot(F.R, SH1) + w1 * getSlot(F.I, SH1) + w2 * getSlot(G.R, SH1) + w3 * getSlot(G.I, SH1)
    L2 = w0 * getSlot(F.R, SH2) + w1 * getSlot(F.I, SH2) + w2 * getSlot(G.R, SH2) + w3 * getSlot(G.I, SH2)
    L3x = w0 * getSlot(F.R, SH3) + w1 * getSlot(F.I, SH3) + w2 * getSlot(G.R, SH3) + w3 * getSlot(G.I, SH3)
    L3y = w1 * getSlot(F.R, SH3) - w0 * getSlot(F.I, SH3) + w3 * getSlot(G.R, SH3) - w2 * getSlot(G.I, SH3)
    d2F = nNormHi(slotAbs(F.R, SH4), slotAbs(F.I, SH4)) + nNormHi(slotAbs(F.R, SH5), slotAbs(F.I, SH5)) + nNormHi(slotAbs(F.R, SH6), slotAbs(F.I, SH6)) + nNormHi(slotAbs(F.R, SH7), slotAbs(F.I, SH7)) + nNormHi(slotAbs(F.R, SH8), slotAbs(F.I, SH8)) + nNormHi(slotAbs(F.R, SH9), slotAbs(F.I, SH9)) + F.rem
    d2G = nNormHi(slotAbs(G.R, SH4), slotAbs(G.I, SH4)) + nNormHi(slotAbs(G.R, SH5), slotAbs(G.I, SH5)) + nNormHi(slotAbs(G.R, SH6), slotAbs(G.I, SH6)) + nNormHi(slotAbs(G.R, SH7), slotAbs(G.I, SH7)) + nNormHi(slotAbs(G.R, SH8), slotAbs(G.I, SH8)) + nNormHi(slotAbs(G.R, SH9), slotAbs(G.I, SH9)) + G.rem
    tail = (abs(w0) + abs(w1)) * d2F + (abs(w2) + abs(w3)) * d2G
    return abs(L1) + abs(L2) + cNormHi(L3x, L3y) + tail < abs(L0)

def _inv4x4(M):
    A = [list(M[r]) + [1.0 if r == c else 0.0 for c in range(4)] for r in range(4)]
    for col in range(4):
        piv = max(range(col, 4), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-30:
            return None
        if piv != col:
            A[col], A[piv] = (A[piv], A[col])
        div = A[col][col]
        for j in range(8):
            A[col][j] /= div
        for r in range(4):
            if r != col:
                fac = A[r][col]
                if fac != 0.0:
                    for j in range(8):
                        A[r][j] -= fac * A[col][j]
    return [row[4:] for row in A]

def find_precond4d(F: TM2P, G: TM2P):
    if not (F.ok and G.ok):
        return None
    f0 = [float(getSlot(F.R, SH0)), float(getSlot(F.I, SH0)), float(getSlot(G.R, SH0)), float(getSlot(G.I, SH0))]
    J = [[float(getSlot(F.R, SH1)), float(getSlot(F.R, SH2)), float(getSlot(F.R, SH3)), float(-getSlot(F.I, SH3))], [float(getSlot(F.I, SH1)), float(getSlot(F.I, SH2)), float(getSlot(F.I, SH3)), float(getSlot(F.R, SH3))], [float(getSlot(G.R, SH1)), float(getSlot(G.R, SH2)), float(getSlot(G.R, SH3)), float(-getSlot(G.I, SH3))], [float(getSlot(G.I, SH1)), float(getSlot(G.I, SH2)), float(getSlot(G.I, SH3)), float(getSlot(G.R, SH3))]]
    cands = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    Jinv = _inv4x4(J)
    if Jinv is not None:
        scores = []
        for idx in range(4):
            row = Jinv[idx]
            val = abs(sum((row[j] * f0[j] for j in range(4))))
            scores.append((val, idx))
        scores.sort(reverse=True)
        for _, idx in scores:
            row = Jinv[idx]
            mx = max((abs(v) for v in row))
            if mx > 0.0:
                for sc in (10000, 1000000):
                    w = [int(round(v / mx * sc)) for v in row]
                    cands.append((w[0], w[1], w[2], w[3]))
    mx0 = max((abs(v) for v in f0))
    if mx0 > 0.0:
        w = [int(round(v / mx0 * 10000)) for v in f0]
        cands.append((w[0], w[1], w[2], w[3]))
    for w0, w1, w2, w3 in cands:
        if pPrecond4D(F, G, w0, w1, w2, w3):
            return (w0, w1, w2, w3)
    return None

def pHorner(cs, z: TM2P) -> TM2P:
    acc = P_ZERO
    for c in reversed(cs):
        acc = pAdd(c, pMul(z, acc))
    return acc

def pHornerD(cs, z: TM2P) -> TM2P:
    if len(cs) <= 1:
        return P_ZERO
    acc = P_ZERO
    for k in range(len(cs) - 1, 0, -1):
        acc = pAdd(pScaleNat(k, cs[k]), pMul(z, acc))
    return acc

def pAllOk(cs) -> bool:
    return all((c.ok for c in cs))

def pRootQuadCenter(cs, z0r: int, z0i: int, Y0r: int, Y0i: int) -> TM2P:
    c0 = pConst(z0r, z0i)
    c1 = pTighten(pPolyPart(pSub(c0, pScaleC(Y0r, Y0i, pHorner(cs, c0)))))
    return pTighten(pPolyPart(pSub(c1, pScaleC(Y0r, Y0i, pHorner(cs, c1)))))

def pRootQuadCert(cs, cc: TM2P, Y0r: int, Y0i: int):
    if not (cc.ok and pAllOk(cs)):
        return (P_ZERO, False)
    e1t = pSub(P_ONE, pScaleC(Y0r, Y0i, pHornerD(cs, cc)))
    e2t = pScaleC(Y0r, Y0i, pHorner(cs, cc))
    if not (e1t.ok and e2t.ok):
        return (P_ZERO, False)
    e1 = pHi(e1t)
    e2 = pHi(e2t)
    YN = cNormHi(Y0r, Y0i)
    csHi = [pHi(c) for c in cs]
    ccHi = pHi(cc)
    for kNum in ROOT_K_CANDS:
        R = rootQuadCheck(e1, e2, YN, ccHi, csHi, kNum)
        if R is not None:
            return (pAddRem(cc, R), True)
    return (P_ZERO, False)

def pRootQuad(cs, z0r: int, z0i: int, Y0r: int, Y0i: int):
    return pRootQuadCert(cs, pRootQuadCenter(cs, z0r, z0i, Y0r, Y0i), Y0r, Y0i)

def pInvQuad(a: TM2P):
    if not a.ok:
        return (P_ZERO, False)
    r0 = getSlot(a.R, SH0)
    i0 = getSlot(a.I, SH0)
    n2 = r0 * r0 + i0 * i0
    if n2 == 0:
        return (P_ZERO, False)
    s2 = SCALE * SCALE
    y0r = r0 * s2 // n2
    y0i = -i0 * s2 // n2
    u = pTighten(pSub(pScaleC(y0r, y0i, a), P_ONE))
    if not u.ok:
        return (P_ZERO, False)
    R = pHi(u)
    if R >= SCALE:
        return (P_ZERO, False)
    poly = pAdd(pSub(P_ONE, u), pSq(u))
    res0 = pTighten(pScaleC(y0r, y0i, poly))
    if not res0.ok:
        return (P_ZERO, False)
    yn = cNormHi(y0r, y0i)
    r2 = R * R + SCALE_M1 >> 40
    r3 = r2 * R + SCALE_M1 >> 40
    den = SCALE - R
    err = (yn * r3 + den - 1) // den + 1
    return (pAddRem(res0, err), True)

def pDivQuad(a: TM2P, b: TM2P):
    invb, ok = pInvQuad(b)
    if not ok:
        return (P_ZERO, False)
    res = pMul(a, invb)
    return (res, res.ok)

def pCbrtRealQuad(a: TM2P):
    r0 = getSlot(a.R, SH0)
    y0n = natCbrt(abs(r0) * SCALE * SCALE)
    if not a.ok or r0 <= 0 or y0n == 0:
        return (P_ZERO, False)
    Y0i = SCALE * SCALE * SCALE // (3 * y0n * y0n)
    res, ok = pRootQuad([pNeg(a), P_ZERO, P_ZERO, P_ONE], y0n, 0, Y0i, 0)
    return (res, ok and pReLo(res) > 0)

def c_to_int(z: complex):
    return (int(round(z.real * SCALE)), int(round(z.imag * SCALE)))

if __name__ == 'models' and os.environ.get('FAST_MODELS'):          # for speed only: the same numbers from a compiled program, see fast_models.py
    import sys
    import fast_models
    fast_models.install(sys.modules[__name__], os.environ['FAST_MODELS'])
