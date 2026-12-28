"""direct.py: the boxes of the two members in the direct form of a certificate (HD45.FS5R.mem5r and HD45.FS5RX.mem5rX), in exact fractions.

k = (scale, root of H, then for both members the centres of X1/X2, 1/X2, X5/X2), all whole numbers over the scale; eps = the error of the root; pm = which of two denominators is used."""
import math
from fractions import Fraction as F

SC = 2 ** 80
PLAIN = False          # the norms of the older form (HD45.FS5Q.mem5q): |x| + |y| and max(|x|, |y|)

def norms(plain):
    global PLAIN
    PLAIN = plain

def hullC(d):
    cr, ci, e, rr, ri = d
    return (F(cr, 2 ** e), F(ci, 2 ** e))

def add(z, w):
    return (z[0] + w[0], z[1] + w[1])

def sub(z, w):
    return (z[0] - w[0], z[1] - w[1])

def mul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

def box(k):
    c, r = k
    return (math.floor((c[0] - r) * SC), math.ceil((c[0] + r) * SC), math.floor((c[1] - r) * SC), math.ceil((c[1] + r) * SC))

def qcOf(sc, q):
    return (F(q[0], sc), F(q[1], sc))

def members(k):
    sc, hh, q0p, q1p, q4p, q0m, q1m, q4m = k
    return [(hh, q0p, q1p, q4p, 'p'), ((-hh[0], -hh[1]), q0m, q1m, q4m, 'm')]

def nUs(x, y):
    x, y = (abs(x), abs(y))
    return x + y if PLAIN else max(x, y) + F(29, 70) * min(x, y)

def nU2(z):
    return nUs(z[0], z[1])

def nL2(z):
    x, y = (abs(z[0]), abs(z[1]))
    return max(x, y) if PLAIN else max(max(x, y), F(12, 17) * (x + y))

def hullK2(S, d):
    cr, ci, e, rr, ri = d
    return (hullC(d), nUs(F(rr, 2 ** S), F(ri, 2 ** S)))

def upK2(k):
    return nU2(k[0]) + k[1]

def lin2(a, b, h):
    return (add(a[0], mul(b[0], h[0])), a[1] + (nU2(b[0]) * h[1] + nU2(h[0]) * b[1] + b[1] * h[1]))

def splitR(S, h5, k, eps):
    sc, hh = (k[0], k[1])
    if not 0 <= eps:
        return False
    if hh == (0, 0):
        return upK2(hullK2(S, h5)) <= eps * eps
    h0 = qcOf(sc, hh)
    L0 = nL2(h0)
    K5 = hullK2(S, h5)
    return 0 < L0 and K5[1] + nU2(sub(K5[0], mul(h0, h0))) <= eps * max(L0, 2 * L0 - eps)

def split_eps(S, h5, k):
    sc, hh = (k[0], k[1])
    K5 = hullK2(S, h5)
    if hh == (0, 0):
        t = math.sqrt(float(upK2(K5)))
    else:
        h0 = qcOf(sc, hh)
        L0 = float(nL2(h0))
        rH = float(K5[1] + nU2(sub(K5[0], mul(h0, h0))))
        t = L0 - math.sqrt(L0 * L0 - rH) if rH < L0 * L0 else rH / L0
    e = F(math.ceil(t * 2 ** 90) + 1, 2 ** 90)
    while not splitR(S, h5, k, e):
        e = e * F(1025, 1024) + F(1, 2 ** 90)
    return e

def memberR(S, hulls, regs, sc, c, q0, q1, q4, eps, pm, tag):
    if not 0 < sc:
        return None
    hk = (qcOf(sc, c), eps)
    out = [None] * 5
    if pm:
        Km = hullK2(S, regs['dm'])
        LX = nL2(add(Km[0], qcOf(sc, c))) - (Km[1] + eps)
        if not 0 < LX:
            return None
        out[0] = (qcOf(sc, q0), (upK2(hullK2(S, regs['d0x' + tag])) / (sc * sc) + (upK2(hullK2(S, regs['dc11'])) + nU2(qcOf(sc, q0))) * eps) / LX)
        out[1] = (qcOf(sc, q1), (upK2(hullK2(S, regs['d1x' + tag])) / (sc * sc) + (0 + nU2(qcOf(sc, q1))) * eps) / LX)
        out[4] = (qcOf(sc, q4), (upK2(hullK2(S, regs['d4x' + tag])) / (sc * sc) + (upK2(hullK2(S, regs['dc51'])) + nU2(qcOf(sc, q4))) * eps) / LX)
    else:
        KD = hullK2(S, regs['dD'])
        LD = nL2(KD[0]) - KD[1]
        if not 0 < LD:
            return None
        out[0] = (qcOf(sc, q0), (upK2(hullK2(S, regs['d0' + tag])) / sc + upK2(hullK2(S, regs['dP1'])) * eps) / LD)
        out[1] = (qcOf(sc, q1), (upK2(hullK2(S, regs['d1' + tag])) / sc + eps) / LD)
        out[4] = (qcOf(sc, q4), (upK2(hullK2(S, regs['d4' + tag])) / sc + upK2(hullK2(S, regs["dP1'"])) * eps) / LD)
    out[2] = lin2(hullK2(S, hulls[8]), hullK2(S, hulls[9]), hk)
    out[3] = lin2(hullK2(S, hulls[10]), hullK2(S, hulls[11]), hk)
    return out

def memberRXD(S, regs, sc, q0, q1, q4, eps, tag):
    KD = hullK2(S, regs['dD'])
    LD = nL2(KD[0]) - KD[1]
    if not 0 < LD:
        return None
    return [(qcOf(sc, q0), (upK2(hullK2(S, regs['d0' + tag])) / sc + upK2(hullK2(S, regs['dP1'])) * eps) / LD), (qcOf(sc, q1), (upK2(hullK2(S, regs['d1' + tag])) / sc + upK2(hullK2(S, regs['dc21'])) * eps) / LD), (qcOf(sc, q4), (upK2(hullK2(S, regs['d4' + tag])) / sc + upK2(hullK2(S, regs['dQ1'])) * eps) / LD)]

def memberRXX(S, regs, sc, q0, q1, q4, eps, tag):
    KY = hullK2(S, regs['dY' + tag])
    UF = upK2(hullK2(S, regs['dc21']))
    LX = (nL2(KY[0]) - KY[1]) / sc - UF * eps
    if not 0 < LX:
        return None
    return [(qcOf(sc, q0), (upK2(hullK2(S, regs['d0x' + tag])) / (sc * sc) + (1 + nU2(qcOf(sc, q0)) * UF) * eps) / LX), (qcOf(sc, q1), (upK2(hullK2(S, regs['d1x' + tag])) / (sc * sc) + (0 + nU2(qcOf(sc, q1)) * UF) * eps) / LX), (qcOf(sc, q4), (upK2(hullK2(S, regs['d4x' + tag])) / (sc * sc) + (upK2(hullK2(S, regs['dc51'])) + nU2(qcOf(sc, q4)) * UF) * eps) / LX)]

def memberRX(S, hulls, regs, sc, c, q0, q1, q4, eps, pm, tag):
    if not 0 < sc:
        return None
    part = memberRXX(S, regs, sc, q0, q1, q4, eps, tag) if pm else memberRXD(S, regs, sc, q0, q1, q4, eps, tag)
    if part is None:
        return None
    hk = (qcOf(sc, c), eps)
    return [part[0], part[1], lin2(hullK2(S, hulls[8]), hullK2(S, hulls[9]), hk), lin2(hullK2(S, hulls[10]), hullK2(S, hulls[11]), hk), part[2]]

def boxes(S, H, regs, k, eps, pm, split):
    """the five rectangles (2^-80) of both members, rounded outward"""
    hulls = {5: H[4], 8: H[0], 9: H[1], 10: H[2], 11: H[3]}
    f = memberRX if split else memberR
    return [[list(box(d)) for d in f(S, hulls, regs, k[0], c, q0, q1, q4, eps, p, tag)] for (c, q0, q1, q4, tag), p in zip(members(k), pm)]
