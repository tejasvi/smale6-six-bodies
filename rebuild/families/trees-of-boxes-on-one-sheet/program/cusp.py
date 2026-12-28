"""A few functions of the chart at the cusp that the sheet uses too."""
import corner_b as gb
import models as tp
SCALE = tp.SCALE

def tdiv(a: int, b: int) -> int:
    return gb.int_tdiv(a, b)

def cMulSc(ar: int, ai: int, br: int, bi: int):
    return (tdiv(ar * br - ai * bi, SCALE), tdiv(ar * bi + ai * br, SCALE))

def cDivSc(ar: int, ai: int, br: int, bi: int):
    d = br * br + bi * bi
    if d == 0:
        return (0, 0)
    return (tdiv((ar * br + ai * bi) * SCALE, d), tdiv((ai * br - ar * bi) * SCALE, d))

def sQuartSeed_exact(s2m: int, s3m: int):
    s22 = tdiv(s2m * s2m, SCALE)
    s23 = tdiv(s22 * s2m, SCALE)
    s32 = tdiv(s3m * s3m, SCALE)
    s33 = tdiv(s32 * s3m, SCALE)
    s36 = tdiv(s33 * s33, SCALE)
    c23 = tdiv(s23 * s33, SCALE)
    sr = -tdiv(c23, 2)
    radN = (SCALE + s36) * SCALE if SCALE + s36 >= 0 else 0
    si = gb.fastIsqrt(radN) + tdiv(SCALE, 4)
    for _ in range(20):
        mr = sr + c23
        m2r, m2i = cMulSc(mr, si, mr, si)
        s2r, s2i = cMulSc(sr, si, sr, si)
        a1r, a1i = (s2r + s36, s2i)
        f0r, f0i = cMulSc(a1r, a1i, m2r, m2i)
        fr, fi = (f0r + s2r, f0i + s2i)
        t1r, t1i = cMulSc(sr, si, m2r, m2i)
        t2r, t2i = cMulSc(a1r, a1i, mr, si)
        fpr, fpi = (2 * (t1r + t2r + sr), 2 * (t1i + t2i + si))
        dr, di = cDivSc(fr, fi, fpr, fpi)
        sr -= dr
        si -= di
    mr = sr + c23
    m2r, m2i = cMulSc(mr, si, mr, si)
    s2r, s2i = cMulSc(sr, si, sr, si)
    a1r, a1i = (s2r + s36, s2i)
    t1r, t1i = cMulSc(sr, si, m2r, m2i)
    t2r, t2i = cMulSc(a1r, a1i, mr, si)
    fpr, fpi = (2 * (t1r + t2r + sr), 2 * (t1i + t2i + si))
    yr, yi = cDivSc(SCALE, 0, fpr, fpi)
    return (sr, si, yr, yi)
