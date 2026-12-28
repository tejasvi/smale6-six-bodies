"""Further tests of the corner, used by some charts."""
from corner import pMul, pSq
from models import SCALE, SH0, TM2P, getSlot, pAddRem, pConst, pImHi, pImLo, pReHi

def int_tdiv(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q

def fastIsqrt(n: int) -> int:
    if n == 0:
        return 0
    k = (n.bit_length() - 1) // 2
    x = 1 << k + 1
    for _ in range(7):
        x = x + n // x >> 1
    return x

def pConjBall(a: TM2P) -> TM2P:
    if not a.ok:
        return a
    return pAddRem(pConst(getSlot(a.R, SH0), -getSlot(a.I, SH0)), a.n1 + a.n2 + a.rem)

def pRealPosFailConj(K: TM2P, T: TM2P) -> bool:
    M = pMul(K, pSq(pConjBall(T)))
    return M.ok and (pImLo(M) > 0 or pImHi(M) < 0 or pReHi(M) < 0)

def boxInDisk(loR: int, hiR: int, loI: int, hiI: int, radNum: int, radDen: int) -> bool:
    maxR = max(abs(loR), abs(hiR))
    maxI = max(abs(loI), abs(hiI))
    return radDen * radDen * (maxR * maxR + maxI * maxI) < radNum * radNum * SCALE * SCALE

def boxInDiskAt(loR: int, hiR: int, loI: int, hiI: int, cR: int, cI: int, radNum: int, radDen: int) -> bool:
    maxR = max(abs(loR - cR), abs(hiR - cR))
    maxI = max(abs(loI - cI), abs(hiI - cI))
    return radDen * radDen * (maxR * maxR + maxI * maxI) <= radNum * radNum * SCALE * SCALE
