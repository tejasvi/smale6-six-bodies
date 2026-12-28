"""Bounds for the ratio of two unknowns of different classes, used to tell the roots of two classes apart."""
from fractions import Fraction as Fr

SC = 2 ** 80
DEN = 2 ** 64
SG = [False, False, False, False, True, True, True]
EXP = [(14, 6), (12, 12), (54, 30), (26, 18), (48, 24), (42, 18)]
TIEE = {}
for (s, b_, c, k) in [((2, 3), (0, 1), 5, 0), ((0, 1), (4,), 4, 1), ((0, 1), (5,), 4, 2), ((2, 3), (4,), 5, 3), ((2, 3), (5,), 4, 4),
                      ((4,), (5,), 4, 5)]:
    for x in s:
        for y in b_:
            TIEE[(x, y)] = (c, True, k)
            TIEE[(y, x)] = (c, False, k)
ALL7 = frozenset(range(7))


def bounds(w1, q1, den=DEN):
    w1, q1 = Fr(w1), Fr(q1)
    LE, DE = [], []
    for a, b in EXP:
        x = w1 ** a * q1 ** b * den
        LE.append(-((-x.numerator) // x.denominator))
        DE.append(den)
    for (a, b), l, d in zip(EXP, LE, DE):
        assert w1 ** a * q1 ** b * d <= l and d > 0
    return LE, DE


def sepC(RA, RB, c, neg):
    a, b = RA[c], RB[c]
    if neg:
        return a[1] < -b[1] or -b[0] < a[0] or a[3] < -b[3] or -b[2] < a[2]
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def maxabsR(R, c):
    x = R[c]
    return max(abs(x[0]), abs(x[1])) + max(abs(x[2]), abs(x[3]))


def minabsR(R, c):
    x = R[c]
    return max(max(max(x[0], -x[1]), 0), max(max(x[2], -x[3]), 0))


def commF(a, b, c):
    if (a, b) in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if (a, b) in ((2, 3), (3, 2)):
        return c < 7 and c != 3
    return False


def magok(RA, RB, c, rev, ln, ld):
    if not (0 <= ln and 0 < ld):
        return False
    if rev:
        return ln * maxabsR(RB, c) < ld * minabsR(RA, c)
    return ln * maxabsR(RA, c) < ld * minabsR(RB, c)


def addslot(a, b):
    if (a, b) in ((0, 1), (1, 0)):
        return 2, 'kac'
    if (a, b) in ((2, 3), (3, 2)):
        return 3, 'kad'
    return None


def pairM(RA, RB, a, b, LE, DE, KAC, KAD, SA=ALL7, SB=ALL7):
    same = a == b
    p1 = any((same or commF(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, False) for c in range(7))
    p2 = any((same or commF(a, b, c)) and c in SA and c in SB and sepC(RA, RB, c, SG[c]) for c in range(7))
    if p1 and p2:
        return 'rect'
    t = TIEE.get((a, b))
    if t is not None:
        c, rev, k = t
        if c in SA and c in SB and magok(RA, RB, c, rev, LE[k], DE[k]):
            return 'mag'
    ad = addslot(a, b)
    if ad is not None:
        c, w = ad
        kap = KAC if w == 'kac' else KAD
        if c in SA and c in SB and maxabsR(RA, c) + maxabsR(RB, c) < kap:
            return 'add'
    return None


def pair_alts(RA, RB, a, b, LE, DE, KAC, KAD):
    same = a == b
    alts = []
    C1 = [c for c in range(7) if (same or commF(a, b, c)) and sepC(RA, RB, c, False)]
    C2 = [c for c in range(7) if (same or commF(a, b, c)) and sepC(RA, RB, c, SG[c])]
    for c in C1:
        for c2 in C2:
            m = (1 << c) | (1 << c2)
            alts.append((m, m))
    t = TIEE.get((a, b))
    if t is not None:
        c, rev, k = t
        if magok(RA, RB, c, rev, LE[k], DE[k]):
            alts.append((1 << c, 1 << c))
    ad = addslot(a, b)
    if ad is not None:
        c, w = ad
        kap = KAC if w == 'kac' else KAD
        if maxabsR(RA, c) + maxabsR(RB, c) < kap:
            alts.append((1 << c, 1 << c))
    return frozenset(alts)


def lean_defs(LE, DE):
    return ['def LE : Nat → Int := fun k => [%s].getD k 0' % ', '.join(str(x) for x in LE),
            'def DE : Nat → Int := fun k => [%s].getD k 1' % ', '.join(str(x) for x in DE)]
