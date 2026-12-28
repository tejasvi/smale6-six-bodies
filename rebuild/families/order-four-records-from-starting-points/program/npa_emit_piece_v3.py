import os, sys, json, math
from fractions import Fraction as F
os.environ.setdefault("OMP_NUM_THREADS", "1")
import gk_aa_v1 as GA
import npa_ce_v1 as C
import npa_tm2_gen_v1 as G
import npa_utube_v1 as UTB

SC = GA.SC
KEYS = ["PNa", "PNb", "PNeP", "PNeM", "PNf"]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU6 = MENU8[:6]
SG = [False, False, False, False, True, True, True]
EXQ = [(48, 24), (42, 24), (28, 16), (6, 0), (20, 8), (14, 8)]

def iabs(a):
    return a if a >= 0 else -a

def aff(D, j, im):
    n, k = D["n"], D["k"]
    if im:
        return (D["cI"][j], list(D["V"][n + j][:k]), D["rI"][j])
    return (D["cR"][j], list(D["V"][j][:k]), D["rR"][j])

def sepA(h, a, b):
    return GA.arad(GA.asub(a, b), h) < iabs(a[0] - b[0])

def disjA(D, E):
    h = D["h"]
    return any(sepA(h, aff(D, j, False), aff(E, j, False)) or sepA(h, aff(D, j, True), aff(E, j, True)) for j in range(D["n"]))

def flipK(E):
    n = E["n"]
    F2 = dict(E)
    F2["cR"] = [-E["cR"][j] if SG[j] else E["cR"][j] for j in range(n)]
    F2["cI"] = [-E["cI"][j] if SG[j] else E["cI"][j] for j in range(n)]
    F2["V"] = [([-x for x in E["V"][a]] if SG[a if a < n else a - n] else list(E["V"][a])) for a in range(2 * n)]
    return F2

def sepRect(D, E, c, neg):
    hD, hE = D["h"], E["h"]
    aR, bR = aff(D, c, False), aff(E, c, False)
    aI, bI = aff(D, c, True), aff(E, c, True)
    eR = -E["cR"][c] if neg else E["cR"][c]
    eI = -E["cI"][c] if neg else E["cI"][c]
    return (GA.arad(aR, hD) + GA.arad(bR, hE) < iabs(D["cR"][c] - eR)) or (GA.arad(aI, hD) + GA.arad(bI, hE) < iabs(D["cI"][c] - eI))

def commQ(a, b, c):
    return ((a == 2 and b == 3) or (a == 3 and b == 2)) and 3 <= c <= 6

def pairOK(D, E, same, a, b, N=7):
    p1 = (same and disjA(D, E)) or any(commQ(a, b, c) and sepRect(D, E, c, False) for c in range(N))
    if not p1:
        return False
    return (same and disjA(D, flipK(E))) or any(commQ(a, b, c) and sepRect(D, E, c, SG[c]) for c in range(N))

def maxabsQ(D, c):
    h = D["h"]
    return (iabs(D["cR"][c]) + GA.arad(aff(D, c, False), h)) + (iabs(D["cI"][c]) + GA.arad(aff(D, c, True), h))

def minabsQ(D, c):
    h = D["h"]
    return max(iabs(D["cR"][c]) - GA.arad(aff(D, c, False), h), iabs(D["cI"][c]) - GA.arad(aff(D, c, True), h))

def magOK(D, E, c, c2, ln, ld):
    return 0 <= ln and 0 < ld and ln * maxabsQ(D, c) < ld * minabsQ(E, c2)

def tieQ(a, b):
    T = {(0, 1): (6, True), (1, 0): (6, False), (0, 2): (6, True), (2, 0): (6, False), (0, 3): (6, True), (3, 0): (6, False),
         (0, 4): (6, True), (4, 0): (6, False), (2, 1): (4, True), (1, 2): (4, False), (3, 1): (4, True), (1, 3): (4, False),
         (4, 1): (6, True), (1, 4): (6, False), (4, 2): (6, True), (2, 4): (6, False), (4, 3): (6, True), (3, 4): (6, False)}
    t = T.get((a, b))
    return None if t is None else (t[0], t[0], t[1])

def magPair(t, D, E, ln, ld):
    if t is None:
        return False
    c, c2, rev = t
    return magOK(E, D, c2, c, ln, ld) if rev else magOK(D, E, c, c2, ln, ld)

def addPair(a, b, D, E, kap):
    if (a, b) not in ((2, 3), (3, 2)):
        return False
    return maxabsQ(D, 2) + maxabsQ(E, 2) < kap

def zbound(lo, hi, a):
    return hi ** a if a >= 0 else F(1) / (lo ** (-a))

ET3 = ('mul', ('var', 2), ('mul', ('var', 2), ('var', 2)))
ESI = ('cst', 0, SC)

def ePh3(cR, cI, a):
    d = ('sub', ('mul', ('var', 3), ('add', ET3, ESI)), ('mul', ('cst', cR, cI), ('sub', ET3, ESI)))
    return ('sub', ('mul', ('cst', a, 0), ('add', ('mul', ET3, ET3), ('cst', SC, 0))), ('mul', d, ('conj', d)))

def li(xs):
    return "[" + ", ".join("(%d)" % int(x) for x in xs) + "]"

def li2(xss):
    return "[" + ", ".join(li(r) for r in xss) + "]"

def li3(xsss):
    return "[" + ", ".join(li2(m) for m in xsss) + "]"

def zc(x):
    x = int(x)
    return 2 * abs(x) + (1 if x < 0 else 0)

def pw(flat):
    return max([1] + [zc(x).bit_length() for x in flat])

def pkn(flat, w):
    n = 0
    for i, x in enumerate(flat):
        n |= zc(x) << (w * i)
    return n

def p1(xs, v):
    w = pw(xs)
    return "(NPAL1.Pack.decI %d %d %d).getD %s 0" % (w, len(xs), pkn(xs, w), v)

def p2(xss, v1, v2):
    cols = len(xss[0]) if xss else 0
    assert all(len(r) == cols for r in xss), "ragged 2-D table"
    flat = [x for r in xss for x in r]
    w = pw(flat)
    return "((NPAL1.Pack.decI2 %d %d %d %d).getD %s []).getD %s 0" % (w, cols, len(xss), pkn(flat, w), v1, v2)

def p3(xsss, v1, v2, v3):
    rows = len(xsss[0]) if xsss else 0
    cols = len(xsss[0][0]) if rows else 0
    assert all(len(m) == rows and all(len(r) == cols for r in m) for m in xsss), "ragged 3-D table"
    flat = [x for m in xsss for r in m for x in r]
    w = pw(flat)
    return "(((NPAL1.Pack.decI3 %d %d %d %d %d).getD %s []).getD %s []).getD %s 0" % (w, rows, cols, len(xsss), pkn(flat, w), v1, v2, v3)

def qlean(q):
    q = F(q)
    return "(%d / %d : ℚ)" % (q.numerator, q.denominator) if q.denominator != 1 else "(%d : ℚ)" % q.numerator

HDR = """set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
"""
