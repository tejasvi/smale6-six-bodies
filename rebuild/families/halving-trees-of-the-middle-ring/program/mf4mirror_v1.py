"""Exact twin of the fourth version of the same test."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mf2mirror_v1 import (ONE, nsub, ndiv, cAbs2, cAbsLo, cSub, rAbs, mkBl, bMul, bSub, kBl, realBl, cplxBl, bI, bmI,
                          bAdd, bMulI, bHalf, hiOf, loOf, modHi, modLo, okL, box_from)  # noqa: E402
from mf3mirror_v1 import killB3  # noqa: E402

bM64 = kBl((0, 64 * ONE), (0, 0))


def bRecip(a):
    c, r, _m = a
    n = cAbs2(c)
    L = cAbsLo(c)
    ok = r < L
    cr = (ndiv(c[0][0] << 80, n), ndiv(c[0][1] << 80, n))
    ci = (ndiv(c[1][1] << 80, n), ndiv(c[1][0] << 80, n))
    rr = ndiv(r << 80, L * nsub(L, r)) + 3
    mm = ndiv(1 << 80, L) + 3
    return ok, ((cr, ci), rr, mm)


def mpos(B):
    c, r, _m = B
    return r < rAbs(c[1]) or (c[0][0] < c[0][1] and r < cAbsLo(c))


def m1(B):
    c, r, _m = B
    return r < cAbsLo(cSub(c, ((ONE, 0), (0, 0))))


def oneBl(r):
    return mkBl(((ONE, 0), (0, 0)), r)


def sqR(uh):
    return 2 * uh + ((uh * uh) >> 40) + 1


def ratHi(wh, zl):
    return ndiv(wh * ONE, zl) + 1


def cubeV(B):
    return bMul(bMul(B, B), B)


def sqV(B):
    return bMul(B, B)


def t1test(uh, r, BD, BN, BL):
    ok, Ri = bRecip(bMul(bM64, bMul(oneBl(sqR(r)), sqV(BD))))
    return ok and mpos(bMul(bMul(bMul(oneBl(sqR(uh)), sqV(BN)), cubeV(BL)), Ri))


def t2test(r1, r2, p1, p2, BN1, BN2):
    ok, Ri = bRecip(bMul(oneBl(r1), bMul(oneBl(p2), BN2)))
    return ok and mpos(bMul(bMul(oneBl(r2), bMul(oneBl(p1), BN1)), Ri))


def t3test(r1, r2, p1, p2, BD, BN1, BN2, BL):
    ok, Ri = bRecip(bMul(bM64, bMul(bMul(oneBl(r1), oneBl(r2)), sqV(BD))))
    return ok and mpos(bMul(bMul(bMul(bMul(oneBl(p1), BN1), bMul(oneBl(p2), BN2)), cubeV(BL)), Ri))


def jptest(r1, r2, BL1, BL2, BD1, BD0):
    ok, Ri = bRecip(bMul(cubeV(BL1), bMul(oneBl(sqR(r2)), sqV(BD0))))
    return ok and m1(bMul(bMul(cubeV(BL2), bMul(oneBl(sqR(r1)), sqV(BD1))), Ri))


def balls4(box):
    c0, c1, c2, c3, c4, c5, h0, h1, h2, h3, h4, h5 = box
    x2 = realBl(c0, h0)
    x3 = realBl(c1, h1)
    W2 = cplxBl(c2, c3, h2, h3)
    W3 = cplxBl(c4, c5, h4, h5)
    q = dict()
    q['L02'] = bMul(bSub(bI, x2), bSub(bI, W2))
    q['L12'] = bMul(bSub(bmI, x2), bSub(bmI, W2))
    q['L03'] = bMul(bSub(bI, x3), bSub(bI, W3))
    q['L13'] = bMul(bSub(bmI, x3), bSub(bmI, W3))
    q['L23'] = bMul(bSub(x2, x3), bSub(W2, W3))
    A = bAdd(bSub(bSub(W2, W3), x2), x3)
    Bb = bSub(bMul(x3, W2), bMul(x2, W3))
    iB = bMulI(Bb)
    q['d0'] = bMul(bHalf, bSub(A, iB))
    q['d1'] = bMul(bHalf, bAdd(A, iB))
    q['d2'] = bSub(W3, x3)
    q['d3'] = bSub(x2, W2)
    q['B'] = Bb
    q['tl'] = nsub((c1[0] + c0[1]) << 8, (c1[1] + h1 + c0[0] + h0) << 8)
    q['x2h'] = nsub((c0[0] + h0) << 8, c0[1] << 8)
    k = dict(ah=modHi(q['L02']), al=modLo(q['L02']), bh=modHi(q['L12']), bl=modLo(q['L12']),
             ch=modHi(q['L03']), cl=modLo(q['L03']), dh=modHi(q['L13']), dl=modLo(q['L13']),
             eh=modHi(q['L23']), el=modLo(q['L23']),
             d0h=hiOf(q['d0']), d0l=loOf(q['d0']), d1h=hiOf(q['d1']), d1l=loOf(q['d1']),
             d3l=loOf(q['d3']), Bl0=loOf(q['B']), tl=q['tl'], x2h=q['x2h'])
    f = dict(a=okL(q['L02']), b=okL(q['L12']), c=okL(q['L03']), d=okL(q['L13']), e=okL(q['L23']))
    return q, k, f


def phaseB(q, k, f, code):
    g = k
    if code == 11:
        return f['b'] and f['c'] and 0 < g['el'] and t1test(g['ch'], ratHi(g['bh'], g['el']), q['d0'], q['d2'], q['L23'])
    if code == 12:
        return f['e'] and f['c'] and 0 < g['bl'] and t1test(g['ch'], ratHi(g['eh'], g['bl']), q['d0'], q['d2'], q['L12'])
    if code == 13:
        return f['a'] and f['d'] and 0 < g['el'] and t1test(g['dh'], ratHi(g['ah'], g['el']), q['d1'], q['d2'], q['L23'])
    if code == 14:
        return f['e'] and f['d'] and 0 < g['al'] and t1test(g['dh'], ratHi(g['eh'], g['al']), q['d1'], q['d2'], q['L02'])
    if code == 15:
        return f['c'] and f['b'] and 0 < g['el'] and t1test(g['bh'], ratHi(g['ch'], g['el']), q['d1'], q['d3'], q['L23'])
    if code == 16:
        return f['e'] and f['b'] and 0 < g['cl'] and t1test(g['bh'], ratHi(g['eh'], g['cl']), q['d1'], q['d3'], q['L03'])
    if code == 17:
        return f['d'] and f['a'] and 0 < g['el'] and t1test(g['ah'], ratHi(g['dh'], g['el']), q['d0'], q['d3'], q['L23'])
    if code == 18:
        return f['e'] and f['a'] and 0 < g['dl'] and t1test(g['ah'], ratHi(g['eh'], g['dl']), q['d0'], q['d3'], q['L13'])
    if code == 19:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and
                t2test(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], q['d2'], q['d3']))
    if code == 20:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and
                t2test(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], q['d2'], q['d3']))
    if code == 21:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and
                t3test(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], q['d0'], q['d2'], q['d3'], q['L23']))
    if code == 22:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and
                t3test(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], q['d1'], q['d2'], q['d3'], q['L23']))
    if code == 23:
        return (f['c'] and f['d'] and 0 < g['al'] and 0 < g['bl'] and
                jptest(ratHi(g['ch'], g['al']), ratHi(g['dh'], g['bl']), q['L02'], q['L12'], q['d1'], q['d0']))
    if code == 24:
        return (f['a'] and f['b'] and 0 < g['cl'] and 0 < g['dl'] and
                jptest(ratHi(g['ah'], g['cl']), ratHi(g['bh'], g['dl']), q['L03'], q['L13'], q['d1'], q['d0']))
    if code == 25:
        return (f['c'] and f['b'] and 0 < g['al'] and 0 < g['dl'] and
                jptest(ratHi(g['ch'], g['al']), ratHi(g['bh'], g['dl']), q['L02'], q['L13'], q['d1'], q['d0']))
    if code == 26:
        return (f['a'] and f['d'] and 0 < g['cl'] and 0 < g['bl'] and
                jptest(ratHi(g['ah'], g['cl']), ratHi(g['dh'], g['bl']), q['L03'], q['L12'], q['d1'], q['d0']))
    return False


ORDER4 = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26)


def first_kill4(box):
    q, k, f = balls4(box)
    for c in ORDER4:
        if c <= 10:
            if killB3(k, f, c):
                return c
        elif phaseB(q, k, f, c):
            return c
    return 0


def all_kills4(box):
    q, k, f = balls4(box)
    return [c for c in range(27) if (c <= 10 and killB3(k, f, c)) or (c > 10 and phaseB(q, k, f, c))]


if __name__ == '__main__':
    xh = (0.03125, 0.03125)
    tests = {
        'GEN W2 [6,7]x[2,3], W3 [-9,-8]x[5,6]': ((6.5, 2.5, -8.5, 5.5), (0.5, 0.5, 0.5, 0.5)),
        'F2 family W2 ~ x2, W3 [-3,-2]x[5,6]': (None, (0.1, 0.1, 0.5, 0.5)),
        'GEN W2 [4,4.5]x[4,4.5], W3 [5,5.5]x[-3,-2.5]': ((4.25, 4.25, 5.25, -2.75), (0.25, 0.25, 0.25, 0.25)),
        'GEN W2 [-8,-7]x[0,1], W3 [2,3]x[6,7]': ((-7.5, 0.5, 2.5, 6.5), (0.5, 0.5, 0.5, 0.5)),
    }
    for xx in ((8.03125, 12.03125), (4.03125, 12.03125), (12.03125, 30.03125)):
        print('x =', xx)
        for name, (c, h) in tests.items():
            if c is None:
                c = (xx[0], 0.0, -2.5, 5.5)
            b = box_from((xx[0], xx[1]) + c, xh + h)
            print('  %-50s %s' % (name, all_kills4(b)))
