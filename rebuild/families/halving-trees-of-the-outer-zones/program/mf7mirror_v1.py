"""Exact twin of HE2B.MF.DefsV7 on rectangles."""
#!/usr/bin/env python3
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from swt1_rectkit_v2_copy import rect_all  # noqa: E402
from mf2mirror_v1 import ONE, ndiv, sqLoN, sqHiN  # noqa: E402
from mf3mirror_v1 import killB3  # noqa: E402
from mf4mirror_v1 import ratHi  # noqa: E402
from mf5mirror_v1 import cnMul, cnConj, cnNeg, oneC, cnKill  # noqa: E402

E8 = 8 * ONE ** 3


def modHiN(l):
    return ndiv(E8, l * sqLoN(l)) + 1


def modLoN(h):
    return ndiv(E8, h * sqHiN(h))


def okLN(l):
    return 0 < l * sqLoN(l)


def bnd7(r):
    k = dict(ah=modHiN(r['L02l']), al=modLoN(r['L02h']), bh=modHiN(r['L12l']), bl=modLoN(r['L12h']),
             ch=modHiN(r['L03l']), cl=modLoN(r['L03h']), dh=modHiN(r['L13l']), dl=modLoN(r['L13h']),
             eh=modHiN(r['L23l']), el=modLoN(r['L23h']), d0h=r['d0h'], d0l=r['d0l'], d1h=r['d1h'], d1l=r['d1l'],
             d3l=r['d3l'], Bl0=r['Bl'], tl=r['tl'], x2h=r['x2h'])
    f = dict(a=okLN(r['L02l']), b=okLN(r['L12l']), c=okLN(r['L03l']), d=okLN(r['L13l']), e=okLN(r['L23l']))
    return k, f


def cones(r):
    return dict(L02=cnMul(r['cxp2'], r['cp2']), L12=cnMul(r['cxq2'], r['cq2']), L03=cnMul(r['cxp3'], r['cp3']),
                L13=cnMul(r['cxq3'], r['cq3']), L23=cnMul(r['cx23'], r['cg']), d0=r['cdA'], d1=r['cdB'],
                d2=r['cd2'], d3=r['cd3'])


def t1cT(uh, eta, CD, CN, CL):
    Y = cnNeg(cnMul(cnMul(oneC(eta), oneC(eta)), cnMul(CD, CD)))
    Z = cnMul(cnMul(cnMul(oneC(uh), oneC(uh)), cnMul(CN, CN)), cnMul(cnMul(CL, CL), CL))
    return cnKill(cnMul(Z, cnConj(Y)))


def t2cT(r1, r2, p1, p2, CN1, CN2):
    Y = cnMul(oneC(r1), cnMul(oneC(p2), CN2))
    Z = cnMul(oneC(r2), cnMul(oneC(p1), CN1))
    return cnKill(cnMul(Z, cnConj(Y)))


def t3cT(r1, r2, p1, p2, CD, CN1, CN2, CL):
    Y = cnNeg(cnMul(cnMul(oneC(r1), oneC(r2)), cnMul(CD, CD)))
    Z = cnMul(cnMul(cnMul(oneC(p1), CN1), cnMul(oneC(p2), CN2)), cnMul(cnMul(CL, CL), CL))
    return cnKill(cnMul(Z, cnConj(Y)))


def jpcT(r1, r2, CL1, CL2, CD1, CD0):
    Z = cnMul(cnMul(cnMul(CL2, CL2), CL2), cnMul(cnMul(oneC(r1), oneC(r1)), cnMul(CD1, CD1)))
    Y = cnMul(cnMul(cnMul(CL1, CL1), CL1), cnMul(cnMul(oneC(r2), oneC(r2)), cnMul(CD0, CD0)))
    return cnKill(cnMul(Z, cnConj(Y)))


def coneR7(r, k, f, C, code):
    g = k
    if code == 31:
        return f['b'] and f['c'] and 0 < g['el'] and 0 < r['d0l'] and t1cT(g['ch'], ratHi(g['bh'], g['el']), C['d0'], C['d2'], C['L23'])
    if code == 32:
        return f['e'] and f['c'] and 0 < g['bl'] and 0 < r['d0l'] and t1cT(g['ch'], ratHi(g['eh'], g['bl']), C['d0'], C['d2'], C['L12'])
    if code == 33:
        return f['a'] and f['d'] and 0 < g['el'] and 0 < r['d1l'] and t1cT(g['dh'], ratHi(g['ah'], g['el']), C['d1'], C['d2'], C['L23'])
    if code == 34:
        return f['e'] and f['d'] and 0 < g['al'] and 0 < r['d1l'] and t1cT(g['dh'], ratHi(g['eh'], g['al']), C['d1'], C['d2'], C['L02'])
    if code == 35:
        return f['c'] and f['b'] and 0 < g['el'] and 0 < r['d1l'] and t1cT(g['bh'], ratHi(g['ch'], g['el']), C['d1'], C['d3'], C['L23'])
    if code == 36:
        return f['e'] and f['b'] and 0 < g['cl'] and 0 < r['d1l'] and t1cT(g['bh'], ratHi(g['eh'], g['cl']), C['d1'], C['d3'], C['L03'])
    if code == 37:
        return f['d'] and f['a'] and 0 < g['el'] and 0 < r['d0l'] and t1cT(g['ah'], ratHi(g['dh'], g['el']), C['d0'], C['d3'], C['L23'])
    if code == 38:
        return f['e'] and f['a'] and 0 < g['dl'] and 0 < r['d0l'] and t1cT(g['ah'], ratHi(g['eh'], g['dl']), C['d0'], C['d3'], C['L13'])
    if code == 39:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and 0 < r['d3l'] and
                t2cT(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], C['d2'], C['d3']))
    if code == 40:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and 0 < r['d3l'] and
                t2cT(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], C['d2'], C['d3']))
    if code == 41:
        return (f['b'] and f['d'] and f['c'] and f['a'] and 0 < g['el'] and 0 < r['d0l'] and
                t3cT(ratHi(g['bh'], g['el']), ratHi(g['dh'], g['el']), g['ch'], g['ah'], C['d0'], C['d2'], C['d3'], C['L23']))
    if code == 42:
        return (f['a'] and f['c'] and f['d'] and f['b'] and 0 < g['el'] and 0 < r['d1l'] and
                t3cT(ratHi(g['ah'], g['el']), ratHi(g['ch'], g['el']), g['dh'], g['bh'], C['d1'], C['d2'], C['d3'], C['L23']))
    if code == 43:
        return (f['c'] and f['d'] and 0 < g['al'] and 0 < g['bl'] and 0 < r['L02l'] and 0 < r['d0l'] and
                jpcT(ratHi(g['ch'], g['al']), ratHi(g['dh'], g['bl']), C['L02'], C['L12'], C['d1'], C['d0']))
    if code == 44:
        return (f['a'] and f['b'] and 0 < g['cl'] and 0 < g['dl'] and 0 < r['L03l'] and 0 < r['d0l'] and
                jpcT(ratHi(g['ah'], g['cl']), ratHi(g['bh'], g['dl']), C['L03'], C['L13'], C['d1'], C['d0']))
    if code == 45:
        return (f['c'] and f['b'] and 0 < g['al'] and 0 < g['dl'] and 0 < r['L02l'] and 0 < r['d0l'] and
                jpcT(ratHi(g['ch'], g['al']), ratHi(g['bh'], g['dl']), C['L02'], C['L13'], C['d1'], C['d0']))
    if code == 46:
        return (f['a'] and f['d'] and 0 < g['cl'] and 0 < g['bl'] and 0 < r['L03l'] and 0 < r['d0l'] and
                jpcT(ratHi(g['ah'], g['cl']), ratHi(g['dh'], g['bl']), C['L03'], C['L12'], C['d1'], C['d0']))
    return False


ORDER7 = (1, 2, 10, 9, 3, 4, 7, 8, 5, 6) + tuple(range(31, 47))


def first_kill7(tc, box):
    r = rect_all(tc, (list(box[:6]), list(box[6:])))
    k, f = bnd7(r)
    C = None
    for c in ORDER7:
        if c <= 10:
            if killB3(k, f, c):
                return c
        else:
            if C is None:
                C = cones(r)
            if coneR7(r, k, f, C, c):
                return c
    return 0


def all_kills7(tc, box):
    r = rect_all(tc, (list(box[:6]), list(box[6:])))
    k, f = bnd7(r)
    C = cones(r)
    return [c for c in range(47) if (c <= 10 and killB3(k, f, c)) or (c > 10 and coneR7(r, k, f, C, c))]
