"""Exact twin of the fifth version of the same test."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mf2mirror_v1 import ONE, nsub, ndiv, cN, cAbsLo, rAbs, isqLo, box_from  # noqa: E402
from mf3mirror_v1 import killB3  # noqa: E402
from mf4mirror_v1 import balls4, phaseB, ratHi  # noqa: E402


def cMulX(z, w):
    (zrp, zrq), (zip_, ziq) = z
    (wrp, wrq), (wip, wiq) = w
    return cN(((zrp * wrp + zrq * wrq + ziq * wip + zip_ * wiq, zrp * wrq + zrq * wrp + zip_ * wip + ziq * wiq),
               (zrp * wip + zrq * wiq + zip_ * wrp + ziq * wrq, zrp * wiq + zrq * wip + zip_ * wrq + ziq * wrp)))


def tanAdd(t1, t2):
    return ndiv((t1 + t2) * ONE * ONE, nsub(ONE * ONE, t1 * t2)) + 1


def cnMul(C1, C2):
    return (cMulX(C1[0], C2[0]), tanAdd(C1[1], C2[1]), C1[2] and C2[2] and C1[1] * C2[1] < ONE * ONE)


def cnConj(C):
    (re, im) = C[0]
    return ((re, (im[1], im[0])), C[1], C[2])


def cnNeg(C):
    (re, im) = C[0]
    return (((re[1], re[0]), (im[1], im[0])), C[1], C[2])


def coneB(B):
    c, r, _m = B
    L = cAbsLo(c)
    s = isqLo(nsub(L * L, r * r), L + 1)
    return (c, ndiv(r * ONE, s) + 1, r < L and 0 < s)


ONEC = ((ONE, 0), (0, 0))


def oneC(eta):
    s = isqLo(nsub(ONE * ONE, eta * eta), ONE + 1)
    return (ONEC, ndiv(eta * ONE, s) + 1, eta < ONE and 0 < s)


def cnKill(C):
    u, t, ok = C
    if not ok:
        return False
    re, im = u
    return re[0] < re[1] or t * nsub(re[0], re[1]) < rAbs(im) * ONE


def t1cTest(uh, eta, BD, BN, BL):
    Y = cnNeg(cnMul(cnMul(oneC(eta), oneC(eta)), cnMul(coneB(BD), coneB(BD))))
    Z = cnMul(cnMul(cnMul(oneC(uh), oneC(uh)), cnMul(coneB(BN), coneB(BN))),
              cnMul(cnMul(coneB(BL), coneB(BL)), coneB(BL)))
    return cnKill(cnMul(Z, cnConj(Y)))


def t2cTest(r1, r2, p1, p2, BN1, BN2):
    Y = cnMul(oneC(r1), cnMul(oneC(p2), coneB(BN2)))
    Z = cnMul(oneC(r2), cnMul(oneC(p1), coneB(BN1)))
    return cnKill(cnMul(Z, cnConj(Y)))


def t3cTest(r1, r2, p1, p2, BD, BN1, BN2, BL):
    Y = cnNeg(cnMul(cnMul(oneC(r1), oneC(r2)), cnMul(coneB(BD), coneB(BD))))
    Z = cnMul(cnMul(cnMul(oneC(p1), coneB(BN1)), cnMul(oneC(p2), coneB(BN2))),
              cnMul(cnMul(coneB(BL), coneB(BL)), coneB(BL)))
    return cnKill(cnMul(Z, cnConj(Y)))


def jpcTest(r1, r2, BL1, BL2, BD1, BD0):
    Z = cnMul(cnMul(cnMul(coneB(BL2), coneB(BL2)), coneB(BL2)),
              cnMul(cnMul(oneC(r1), oneC(r1)), cnMul(coneB(BD1), coneB(BD1))))
    Y = cnMul(cnMul(cnMul(coneB(BL1), coneB(BL1)), coneB(BL1)),
              cnMul(cnMul(oneC(r2), oneC(r2)), cnMul(coneB(BD0), coneB(BD0))))
    return cnKill(cnMul(Z, cnConj(Y)))


def coneB5(q, k, f, code):
    g = k
    if code == 31:
        return f['b'] and f['c'] and 0 < g['el'] and t1cTest(g['ch'], ratHi(g['bh'], g['el']), q['d0'], q['d2'], q['L23'])
    if code == 32:
        return f['e'] and f['c'] and 0 < g['bl'] and t1cTest(g['ch'], ratHi(g['eh'], g['bl']), q['d0'], q['d2'], q['L12'])
    if code == 33:
        return f['a'] and f['d'] and 0 < g['el'] and t1cTest(g['dh'], ratHi(g['ah'], g['el']), q['d1'], q['d2'], q['L23'])
    if code == 34:
        return f['e'] and f['d'] and 0 < g['al'] and t1cTest(g['dh'], ratHi(g['eh'], g['al']), q['d1'], q['d2'], q['L02'])
    if code == 35:
        return f['c'] and f['b'] and 0 < g['el'] and t1cTest(g['bh'], ratHi(g['ch'], g['el']), q['d1'], q['d3'], q['L23'])
    if code == 36:
        return f['e'] and f['b'] and 0 < g['cl'] and t1cTest(g['bh'], ratHi(g['eh'], g['cl']), q['d1'], q['d3'], q['L03'])
    if code == 37:
        return f['d'] and f['a'] and 0 < g['el'] and t1cTest(g['ah'], ratHi(g['dh'], g['el']), q['d0'], q['d3'], q['L23'])
    if code == 38:
        return f['e'] and f['a'] and 0 < g['dl'] and t1cTest(g['ah'], ratHi(g['eh'], g['dl']), q['d0'], q['d3'], q['L13'])
    if code == 39:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and
                t2cTest(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], q['d2'], q['d3']))
    if code == 40:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and
                t2cTest(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], q['d2'], q['d3']))
    if code == 41:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and
                t3cTest(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], q['d0'], q['d2'], q['d3'], q['L23']))
    if code == 42:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and
                t3cTest(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], q['d1'], q['d2'], q['d3'], q['L23']))
    if code == 43:
        return (f['c'] and f['d'] and 0 < g['al'] and 0 < g['bl'] and
                jpcTest(ratHi(g['ch'], g['al']), ratHi(g['dh'], g['bl']), q['L02'], q['L12'], q['d1'], q['d0']))
    if code == 44:
        return (f['a'] and f['b'] and 0 < g['cl'] and 0 < g['dl'] and
                jpcTest(ratHi(g['ah'], g['cl']), ratHi(g['bh'], g['dl']), q['L03'], q['L13'], q['d1'], q['d0']))
    if code == 45:
        return (f['c'] and f['b'] and 0 < g['al'] and 0 < g['dl'] and
                jpcTest(ratHi(g['ch'], g['al']), ratHi(g['bh'], g['dl']), q['L02'], q['L13'], q['d1'], q['d0']))
    if code == 46:
        return (f['a'] and f['d'] and 0 < g['cl'] and 0 < g['bl'] and
                jpcTest(ratHi(g['ah'], g['cl']), ratHi(g['dh'], g['bl']), q['L03'], q['L12'], q['d1'], q['d0']))
    return False


ORDER5 = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6) + tuple(range(31, 47))


def first_kill5x(box):
    q, k, f = balls4(box)
    for c in ORDER5:
        if c <= 10:
            if killB3(k, f, c):
                return c
        elif coneB5(q, k, f, c):
            return c
    return 0


def all_kills5(box):
    q, k, f = balls4(box)
    out = []
    for c in range(47):
        if c <= 10:
            ok = killB3(k, f, c)
        elif c <= 26:
            ok = phaseB(q, k, f, c)
        else:
            ok = coneB5(q, k, f, c)
        if ok:
            out.append(c)
    return out


if __name__ == '__main__':
    import random
    random.seed(7)
    xh = (0.03125, 0.03125)
    hits = 0
    for trial in range(400):
        c = (5.03125, 24.03125, random.uniform(-8, 8), random.uniform(-8, 8), random.uniform(-8, 8), random.uniform(-8, 8))
        h = xh + (0.25, 0.25, 0.25, 0.25)
        b = box_from(c, h)
        ks = all_kills5(b)
        if any(k >= 31 for k in ks) and not any(k <= 10 for k in ks):
            hits += 1
            if hits <= 4:
                print('box', c, ks)
                print('  lit', b)
    print('cone-only kills among 400 random boxes:', hits)
