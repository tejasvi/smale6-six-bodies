"""Exact twin of the test HE2B.MF.CheckV2 on balls of complex numbers."""
#!/usr/bin/env python3

ONE = 1 << 40
HALF = 549755813888


def nsub(a, b):
    return a - b if a > b else 0


def rN(x):
    return (nsub(x[0], x[1]), nsub(x[1], x[0]))


def rAdd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def rSub(x, y):
    return (x[0] + y[1], x[1] + y[0])


def rNeg(x):
    return (x[1], x[0])


def rAbs(x):
    return nsub(x[0], x[1]) + nsub(x[1], x[0])


def rMul(x, y):
    return rN(((x[0] * y[0] + x[1] * y[1]) >> 40, (x[0] * y[1] + x[1] * y[0]) >> 40))


def cAdd(z, w):
    return (rAdd(z[0], w[0]), rAdd(z[1], w[1]))


def cSub(z, w):
    return (rSub(z[0], w[0]), rSub(z[1], w[1]))


def cNeg(z):
    return (rNeg(z[0]), rNeg(z[1]))


def cN(z):
    return (rN(z[0]), rN(z[1]))


def cMulI(z):
    return (rNeg(z[1]), z[0])


def cMul(z, w):
    return (rN(rSub(rMul(z[0], w[0]), rMul(z[1], w[1]))), rN(rAdd(rMul(z[0], w[1]), rMul(z[1], w[0]))))


def cAbs2(z):
    a = rAbs(z[0])
    b = rAbs(z[1])
    return a * a + b * b


def cStart(z):
    return rAbs(z[0]) + rAbs(z[1]) + 1


def ndiv(a, b):
    return a // b if b != 0 else 0


def isqIter(fuel, n, g):
    while fuel > 0:
        if g == 0:
            return 0
        nx = (g + ndiv(n, g)) >> 1
        if nx < g:
            g = nx
            fuel -= 1
        else:
            return g
    return g


def isqLo(n, start):
    r = isqIter(64, n, start)
    return r if r * r <= n else 0


def isqHi(n, start):
    r = isqIter(64, n, start)
    if n <= r * r:
        return r
    if n <= (r + 1) * (r + 1):
        return r + 1
    return n + 1


def cAbsHi(z):
    return isqHi(cAbs2(z), cStart(z))


def cAbsLo(z):
    return isqLo(cAbs2(z), cStart(z))


def mkBl(c, r):
    cc = cN(c)
    return (cc, r, cAbsHi(cc))


def bAdd(a, b):
    return mkBl(cAdd(a[0], b[0]), a[1] + b[1])


def bSub(a, b):
    return mkBl(cSub(a[0], b[0]), a[1] + b[1])


def bMulI(a):
    return (cMulI(a[0]), a[1], a[2])


def bMul(a, b):
    return (cMul(a[0], b[0]),
            ((a[1] * (b[2] + b[1])) >> 40) + ((a[2] * b[1]) >> 40) + 5,
            ((a[2] * b[2]) >> 40) + 4)


def up8(x):
    return (x[0] << 8, x[1] << 8)


def realBl(c, h):
    return mkBl((up8(c), (0, 0)), h << 8)


def cplxBl(cr, ci, hr, hi):
    A = hr << 8
    B = hi << 8
    return mkBl((up8(cr), up8(ci)), isqHi(A * A + B * B, A + B + 1))


def kBl(re, im):
    return mkBl((re, im), 0)


bI = kBl((0, 0), (ONE, 0))
bmI = kBl((0, 0), (0, ONE))
bHalf = kBl((HALF, 0), (0, 0))


def hiOf(B):
    return B[2] + B[1]


def loOf(B):
    return nsub(cAbsLo(B[0]), B[1])


def sqLoN(n):
    return isqLo(n * ONE, n + ONE)


def sqHiN(n):
    return isqHi(n * ONE, n + ONE)


E8 = 8 * ONE ** 3


def modHi(Lb):
    l = loOf(Lb)
    return ndiv(E8, l * sqLoN(l)) + 1


def modLo(Lb):
    h = hiOf(Lb)
    return ndiv(E8, h * sqHiN(h))


def okL(Lb):
    l = loOf(Lb)
    return 0 < l * sqLoN(l)


def balls(box):
    c0, c1, c2, c3, c4, c5, h0, h1, h2, h3, h4, h5 = box
    x2 = realBl(c0, h0)
    x3 = realBl(c1, h1)
    W2 = cplxBl(c2, c3, h2, h3)
    W3 = cplxBl(c4, c5, h4, h5)
    L02 = bMul(bSub(bI, x2), bSub(bI, W2))
    L12 = bMul(bSub(bmI, x2), bSub(bmI, W2))
    L03 = bMul(bSub(bI, x3), bSub(bI, W3))
    L13 = bMul(bSub(bmI, x3), bSub(bmI, W3))
    L23 = bMul(bSub(x2, x3), bSub(W2, W3))
    A = bAdd(bSub(bSub(W2, W3), x2), x3)
    Bb = bSub(bMul(x3, W2), bMul(x2, W3))
    iB = bMulI(Bb)
    d0 = bMul(bHalf, bSub(A, iB))
    d1 = bMul(bHalf, bAdd(A, iB))
    d3 = bSub(x2, W2)
    tl = nsub((c1[0] + c0[1]) << 8, (c1[1] + h1 + c0[0] + h0) << 8)
    x2h = nsub((c0[0] + h0) << 8, c0[1] << 8)
    return dict(L02=L02, L12=L12, L03=L03, L13=L13, L23=L23, d0=d0, d1=d1, d3=d3, B=Bb, tl=tl, x2h=x2h)


def bnd(box):
    q = balls(box)
    ok = all(okL(q[k]) for k in ('L02', 'L12', 'L03', 'L13', 'L23'))
    k = dict(ah=modHi(q['L02']), al=modLo(q['L02']), bh=modHi(q['L12']), bl=modLo(q['L12']),
             ch=modHi(q['L03']), cl=modLo(q['L03']), dh=modHi(q['L13']), dl=modLo(q['L13']),
             eh=modHi(q['L23']), el=modLo(q['L23']),
             d0h=hiOf(q['d0']), d0l=loOf(q['d0']), d1h=hiOf(q['d1']), d1l=loOf(q['d1']),
             d3l=loOf(q['d3']), Bl0=loOf(q['B']), tl=q['tl'], x2h=q['x2h'])
    return ok, k


def killB(k, code):
    ah, al, bh, bl, ch, cl, dh, dl, eh, el = (k[n] for n in ('ah', 'al', 'bh', 'bl', 'ch', 'cl', 'dh', 'dl', 'eh', 'el'))
    d0h, d0l, d1h, d1l, d3l, Bl0, tl, x2h = (k[n] for n in ('d0h', 'd0l', 'd1h', 'd1l', 'd3l', 'Bl0', 'tl', 'x2h'))
    if code == 1:
        return bh < ONE and 0 < d3l and 0 < tl and 2 * x2h * ((eh + ch) * d1h) < nsub(ONE, bh) * d3l * tl
    if code == 2:
        return ah < ONE and 0 < d3l and 0 < tl and 2 * x2h * ((eh + dh) * d0h) < nsub(ONE, ah) * d3l * tl
    if code == 3:
        return (bh + dh) * d0h < max(nsub(al, ch), nsub(cl, ah)) * d1l
    if code == 4:
        return (ah + ch) * d1h < max(nsub(bl, dh), nsub(dl, bh)) * d0l
    if code == 5:
        return (ONE + ch) * (eh + ah) * d1h < nsub(ONE, dh) * max(nsub(el, bh), nsub(bl, eh)) * d0l
    if code == 6:
        return (ONE + dh) * (eh + bh) * d0h < nsub(ONE, ch) * max(nsub(el, ah), nsub(al, eh)) * d1l
    if code == 7:
        return (ONE + bh) * (eh + dh) * d0h < nsub(ONE, ah) * max(nsub(el, ch), nsub(cl, eh)) * d1l
    if code == 8:
        return (ONE + ah) * (eh + ch) * d1h < nsub(ONE, bh) * max(nsub(el, dh), nsub(dl, eh)) * d0l
    if code == 9:
        return ah * (ONE + ch) * d1h + bh * (ONE + dh) * d0h < el * nsub(Bl0 * ONE, ch * d1h + dh * d0h)
    if code == 10:
        return ch * (ONE + ah) * d1h + dh * (ONE + bh) * d0h < el * nsub(Bl0 * ONE, ah * d1h + bh * d0h)
    return False


ORDER = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6)


def first_kill(box):
    ok, k = bnd(box)
    if not ok:
        return 0
    for c in ORDER:
        if killB(k, c):
            return c
    return 0


def all_kills(box):
    ok, k = bnd(box)
    return ok, [c for c in range(11) if ok and killB(k, c)]


S32 = 1 << 32


def Rf(v):
    """float/Fraction -> diff-rep at 2^32 (rounded)."""
    n = int(round(v * S32))
    return (n, 0) if n >= 0 else (0, -n)


def box_from(c, h):
    """c = 6 centres (floats), h = 6 half-widths (floats, rounded UP to 2^-32)."""
    import math
    return tuple(Rf(v) for v in c) + tuple(int(math.ceil(w * S32)) for w in h)


if __name__ == '__main__':
    tb1 = ((34493956096, 0), (51673825280, 0), (47244640256, 0), (30064771072, 0), (0, 55834574848), (38654705664, 0),
           134217728, 134217728, 4294967296, 4294967296, 4294967296, 4294967296)
    tb2 = ((34493956096, 0), (51673825280, 0), (22548578304, 0), (5368709120, 0), (0, 37580963840), (13958643712, 0),
           134217728, 134217728, 1073741824, 1073741824, 1073741824, 1073741824)
    tb3 = ((34493956096, 0), (51673825280, 0), (0, 28991029248), (0, 11811160064), (39728447488, 0), (0, 3221225472),
           134217728, 134217728, 1073741824, 1073741824, 1073741824, 1073741824)
    tb4 = ((17314086912, 0), (51673825280, 0), (90194313216, 0), (21474836480, 0), (0, 4294967296), (0, 21474836480),
           134217728, 134217728, 4294967296, 4294967296, 4294967296, 4294967296)
    for n, t in (('tb1', tb1), ('tb2', tb2), ('tb3', tb3), ('tb4', tb4)):
        print(n, all_kills(t))
