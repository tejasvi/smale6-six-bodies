#!/usr/bin/env python3
""
import math
from fractions import Fraction as Fr

CB0 = (Fr(0), Fr(0), Fr(0), Fr(0))


def getD(bs, k):
    return bs[k] if 0 <= k < len(bs) and bs[k] is not None else CB0


def imul(a, b, c, d):
    return (min(min(a * c, a * d), min(b * c, b * d)), max(max(a * c, a * d), max(b * c, b * d)))


def cmul(A, B):
    p1, p2 = imul(A[0], A[1], B[0], B[1]), imul(A[2], A[3], B[2], B[3])
    p3, p4 = imul(A[0], A[1], B[2], B[3]), imul(A[2], A[3], B[0], B[1])
    return (p1[0] - p2[1], p1[1] - p2[0], p3[0] + p4[0], p3[1] + p4[1])


def add1(A):
    return (A[0] + 1, A[1] + 1, A[2], A[3])


def ear_bs(b, m, c, r):
    m4 = cmul(cmul(m, m), cmul(m, m))
    return [cmul(cmul(b, b), b), CB0, CB0, cmul(c, m4), cmul(add1(r), m4)]


def uB(b):
    return max(abs(b[0]), abs(b[1])) + max(abs(b[2]), abs(b[3]))


def lB(b):
    return max(max(b[0], -b[1]), max(b[2], -b[3]))


def loM(c, A, B): return min(c * A, c * B)
def hiM(c, A, B): return max(c * A, c * B)


def segOK(bs, wl, wh):
    if not (0 <= wl and wl <= wh):
        return False
    P = [(wl ** k, wh ** k) for k in range(11)]
    reLo = sum(loM(getD(bs, k)[0], *P[k]) for k in range(11))
    reHi = sum(hiM(getD(bs, k)[1], *P[k]) for k in range(11))
    imLo = sum(loM(getD(bs, k)[2], *P[k]) for k in range(11))
    imHi = sum(hiM(getD(bs, k)[3], *P[k]) for k in range(11))
    return 0 < reLo or reHi < 0 or 0 < imLo or imHi < 0


def startOK(bs, w1):
    return 0 < w1 and w1 ** 3 * (uB(getD(bs, 4)) * w1 + uB(getD(bs, 3))) < lB(getD(bs, 0))


def tail4OK(bs, wn):
    return 0 < wn and uB(getD(bs, 0)) + uB(getD(bs, 3)) * wn ** 3 < lB(getD(bs, 4)) * wn ** 4


def segs4OK(bs, wl, ws):
    for wh in ws:
        if not segOK(bs, wl, wh):
            return False
        wl = wh
    return tail4OK(bs, wl)


def eaOK(bs, w1, ws):
    return startOK(bs, w1) and segs4OK(bs, w1, ws)


def segs4bOK(bsA, bsB, wl, ws):
    for wh in ws:
        if not (segOK(bsA, wl, wh) or segOK(bsB, wl, wh)):
            return False
        wl = wh
    return tail4OK(bsA, wl)


def eabOK(bsA, bsB, w1, ws):
    return (startOK(bsA, w1) or (0 < w1 and segOK(bsB, Fr(0), w1))) and segs4bOK(bsA, bsB, w1, ws)


def segs4cOK(bsA, bsB, bsR, wl, ws):
    """E0EP.EAKindV5.segs4cOK: each segment by E_A, E_B or R; tail by E_A"""
    for wh in ws:
        if not (segOK(bsA, wl, wh) or segOK(bsB, wl, wh) or segOK(bsR, wl, wh)):
            return False
        wl = wh
    return tail4OK(bsA, wl)


def eabrOK(bsA, bsB, bsR, w1, ws):
    """E0EP.EAKindV5.eabrOK: start by E_A (startOK) or by E_B or R on [0, w1]"""
    return ((startOK(bsA, w1) or (0 < w1 and (segOK(bsB, Fr(0), w1) or segOK(bsR, Fr(0), w1))))
            and segs4cOK(bsA, bsB, bsR, w1, ws))


def search_eabr(bsA, bsB, bsR):
    """(w1, ws) passing eabrOK, greedy dyadic; None if not found"""
    okS = lambda w: startOK(bsA, w) or (bool(bsB) and segOK(bsB, Fr(0), w)) or (bool(bsR) and segOK(bsR, Fr(0), w))  # noqa: E731
    lo, hi = None, Fr(1, 2 ** 30)
    while okS(hi):
        lo, hi = hi, hi * 2
        if hi > 2 ** 40:
            break
    if lo is None:
        w = Fr(1, 2 ** 30)
        for _ in range(60):
            w /= 2
            if okS(w):
                lo, hi = w, w * 2
                break
        if lo is None:
            return None
    for _ in range(30):
        mid = (lo + hi) / 2
        if okS(mid):
            lo = mid
        else:
            hi = mid
    w1 = lo
    seg = lambda a, b: segOK(bsA, a, b) or (bool(bsB) and segOK(bsB, a, b)) or (bool(bsR) and segOK(bsR, a, b))  # noqa: E731
    ws, wl = [], w1
    while not tail4OK(bsA, wl):
        if len(ws) >= 200:
            return None
        step, best = wl, None
        while step >= wl / 2 ** 40:
            c = wl + step
            if seg(wl, c):
                best = c
                if tail4OK(bsA, c):
                    break
                step *= 2
                if step > 2 ** 40 * max(wl, 1):
                    break
                continue
            if best is not None:
                break
            step /= 2
        if best is None:
            return None
        ws.append(best)
        wl = best
    return (w1, ws) if eabrOK(bsA, bsB, bsR, w1, ws) else None


def dy(x, k=24, up=False):
    """dyadic m / 2^k next to the float x (down, or up)"""
    f = math.ceil if up else math.floor
    return Fr(f(x * 2 ** k), 2 ** k)


def _start(bsA, bsB):
    """largest dyadic w1 with startOK(bsA) or segOK(bsB, 0, w1); None if none"""
    ok = lambda w: startOK(bsA, w) or (bool(bsB) and segOK(bsB, Fr(0), w))  # noqa: E731
    lo, hi = None, Fr(1, 2 ** 30)
    while ok(hi):
        lo, hi = hi, hi * 2
        if hi > 2 ** 40:
            return lo
    if lo is None:
        # shrink
        w = Fr(1, 2 ** 30)
        for _ in range(60):
            w /= 2
            if ok(w):
                lo, hi = w, w * 2
                break
        if lo is None:
            return None
    for _ in range(30):
        mid = (lo + hi) / 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    return lo


def _greedy(bsA, bsB, w1, maxseg=200):
    ws, wl = [], w1
    seg = lambda a, b: segOK(bsA, a, b) or (bool(bsB) and segOK(bsB, a, b))  # noqa: E731
    while not tail4OK(bsA, wl):
        if len(ws) >= maxseg:
            return None
        step, best = wl, None
        while step >= wl / 2 ** 40:
            c = wl + step
            if seg(wl, c):
                best = c
                if tail4OK(bsA, c):
                    break
                step *= 2
                if step > 2 ** 40 * max(wl, 1):
                    break
                continue
            if best is not None:
                break
            step /= 2
        if best is None:
            return None
        ws.append(best)
        wl = best
    return ws


def search_ea(bs):
    w1 = _start(bs, [])
    if w1 is None:
        return None
    ws = _greedy(bs, [], w1)
    if ws is None or not eaOK(bs, w1, ws):
        return None
    return w1, ws


def search_eab(bsA, bsB):
    w1 = _start(bsA, bsB)
    if w1 is None:
        return None
    ws = _greedy(bsA, bsB, w1)
    if ws is None or not eabOK(bsA, bsB, w1, ws):
        return None
    return w1, ws


def rect_out(z, rad, k=40):
    z = complex(z)
    return (dy(z.real - rad, k), dy(z.real + rad, k, True), dy(z.imag - rad, k), dy(z.imag + rad, k, True))


def rrect_out(x, rad, k=40):
    return (dy(x - rad, k), dy(x + rad, k, True), Fr(0), Fr(0))


if __name__ == '__main__':
    import cmath
    # synthetic label: b, bm5 complex, alpha^3 complex, rK real; relative radius d on the registers
    for (b, m, c, r, d, want) in [(0.8 + 0.5j, 1.3 - 0.2j, -0.4 + 0.9j, 0.3, 0.01, True),
                                  (0.8 + 0.5j, 1.3 - 0.2j, -0.4 + 0.9j, 0.3, 0.2, None),
                                  (1.0 + 0.0j, 1.0 + 0.0j, -3.0 + 0.0j, 0.0, 0.001, False)]:   # E_A = 1 - 3 w^3 + w^4 has roots w > 0
        bs = ear_bs(rect_out(b, abs(b) * d), rect_out(m, abs(m) * d), rect_out(c, abs(c) * d) if c.imag else rrect_out(c.real, abs(c) * d),
                    rrect_out(r, max(abs(r), 1e-3) * d))
        res = search_ea(bs)
        W = b ** 3 / m ** 4
        ea = lambda w: w ** 3 * ((1 + r) * w + c) + W  # noqa: E731
        sgn = min(abs(ea(10 ** (j / 50))) / (abs(W) + abs(c) * 10 ** (3 * j / 50) + (1 + r) * 10 ** (4 * j / 50)) for j in range(-300, 301))
        print('d', d, 'closes' if res else 'open', '| w1 %.4g segs %d' % (float(res[0]), len(res[1])) if res else '',
              '| min relative |E_A| on w > 0 (grid) %.3g' % sgn, '| expected', want)
