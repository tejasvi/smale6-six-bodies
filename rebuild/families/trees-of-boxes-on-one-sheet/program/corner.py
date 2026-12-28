"""Geometry of a box and the tests that two sides of an equation differ, shared by all charts."""
import math
import models
from models import SCALE, TM2P, cNormHi, c_to_int, pAdd, pCbrtRealQuad, pDivQuad, pInvQuad, pMul, pMulW3, pMulW3Sq, pPow3, pPow5, pReHi, pRootQuad, pSq, pSub, pTighten, pVar3
import same_digits
OM = complex(-0.5, math.sqrt(3.0) / 2.0)

def boxMid(lo: int, hi: int) -> int:
    return (lo + hi) // 2

def boxRad(lo: int, hi: int) -> int:
    return (hi - lo + 1) // 2

def boxCRad(loR: int, hiR: int, loI: int, hiI: int) -> int:
    return cNormHi(boxRad(loR, hiR), boxRad(loI, hiI))

def boxZ2TM2P(loR: int, hiR: int, loI: int, hiI: int) -> TM2P:
    return pVar3(boxMid(loR, hiR), boxMid(loI, hiI), boxCRad(loR, hiR, loI, hiI))

def minAbs1(lo: int, hi: int) -> int:
    if lo > 0:
        return abs(lo)
    elif hi < 0:
        return abs(hi)
    return 0

def maxAbs1(lo: int, hi: int) -> int:
    a, b = (abs(lo), abs(hi))
    return a if a >= b else b

def boxOutDisk(loR: int, hiR: int, loI: int, hiI: int, radNum: int, radDen: int) -> bool:
    dx = minAbs1(loR, hiR)
    dy = minAbs1(loI, hiI)
    return radDen * radDen * (dx * dx + dy * dy) > radNum * radNum * SCALE * SCALE

def pAddT(a, b):
    return pTighten(pAdd(a, b))

def pSubT(a, b):
    return pTighten(pSub(a, b))
_pMul, _pInvQuad, _pRootQuad, _pCbrtRealQuad = (pMul, pInvQuad, pRootQuad, pCbrtRealQuad)

def pMul(a, b):
    return pTighten(_pMul(a, b))
if hasattr(models, 'one_step'):          # with fast_models.py: an operation and pTighten in one step
    pAddT, pSubT, pMul = models.one_step

def pSq(a):
    return pMul(a, a)

def pPow3(a):
    return pMul(pSq(a), a)

def pPow5(a):
    a2 = pSq(a)
    return pMul(pSq(a2), a)

def pInvQuad(a):
    r, ok = _pInvQuad(a)
    return (pTighten(r), ok)

def pDivQuad(a, b):
    r, ok = _pInvQuad(b)
    if not ok:
        return (r, False)
    m = pMul(a, pTighten(r))
    return (m, m.ok)

def pRootQuad(cs, z0r, z0i, Y0r, Y0i):
    r, ok = _pRootQuad(cs, z0r, z0i, Y0r, Y0i)
    return (pTighten(r), ok)

def pCbrtRealQuad(a):
    r, ok = _pCbrtRealQuad(a)
    return (pTighten(r), ok)

def pNotInSector0(Z: TM2P) -> bool:
    d1 = pSubT(Z, pMulW3(Z))
    d2 = pSubT(Z, pMulW3Sq(Z))
    return d1.ok and pReHi(d1) < 0 or (d2.ok and pReHi(d2) < 0)

def pNotInSector(s: int, Z: TM2P) -> bool:
    if s == 0:
        return pNotInSector0(Z)
    elif s == 1:
        return pNotInSector0(pMulW3Sq(Z))
    else:
        return pNotInSector0(pMulW3(Z))

def pick_cbrt_in_sector(s: int, c3c: complex, rhsc: complex):
    if abs(c3c) < 1e-18 or abs(rhsc) < 1e-18:
        return (SCALE, 0, SCALE, 0)
    z0 = same_digits.power(rhsc / c3c, 1.0 / 3.0)
    cands = [z0, OM * z0, OM * OM * z0]
    if s == 0:
        best = max(cands, key=lambda w: w.real)
    elif s == 1:
        best = max(cands, key=lambda w: (OM * OM * w).real)
    else:
        best = max(cands, key=lambda w: (OM * w).real)
    for _ in range(6):
        denom = 3.0 * c3c * best * best
        if abs(denom) < 1e-30:
            break
        best = best - (c3c * best ** 3 - rhsc) / denom
    Y0 = 1.0 / (3.0 * c3c * best * best)
    z0r, z0i = c_to_int(best)
    Y0r, Y0i = c_to_int(Y0)
    return (z0r, z0i, Y0r, Y0i)
