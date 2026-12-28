"""The test of one limit position ("label") over a range of the mass ratio n = m5/m1.

At a possible end of a curve two end equations hold, whose coefficients are polynomials in n with coefficients in known rectangles:
 (I)  W n^3 + (1 + r) x^4 + n Y x^3 = 0        (II)  n^2 t0 - n x t1 - n x^2 t2 - x^3 (Gam - n G2) = 0        with x > 0 real.
A test names a direction in which the real part of (I), or of (I) and (II) together, is positive for all x > 0; then there is no such end.
Results are tuples: ('F', c, d) one direction for (I); ('R', e) for the labels 0 and 1; ('G', ..), ('H', ..) split at x = ta n and use (II) too;
('GT', ..), ('HT', ..) the same with another first piece; ('V', ..) a bound by sizes.  All numbers in them are rational, and every
condition is checked exactly here (okF, okG, okH, okT, okV) as it is later checked by Lean.  Directions are found with ordinary floating-point numbers.
label(..) cuts the range of n until every piece has a test; at most MAXP pieces."""
import math

import numpy as np

import rectangles as X1
from rationals import Fr
from rectangles import DC, DD, DIR, dy, reB, reLo
from rectangles import mulB as m, negB as neg, subB as sub


no0 = lambda r: r[0] > 0 or r[1] < 0 or r[2] > 0 or (r[3] < 0)
addB = lambda a, b: tuple((x + y for x, y in zip(a, b)))
one = reB(1, 1)
zB = reB(0, 0)


def shq(Rs, a):
    o = []
    for j in range(len(Rs)):
        s = Rs[j]
        for i in range(j + 1, len(Rs)):
            c = math.comb(i, j) * a ** (i - j)
            s = addB(s, tuple(c * x for x in Rs[i]) if c >= 0 else m(reB(c, c), Rs[i]))
        o.append(s)
    return o

ladd = lambda P, Q: [addB(P[i] if i < len(P) else zB, Q[i] if i < len(Q) else zB) for i in range(max(len(P), len(Q)))]
lmul = lambda q, P: [m(q, x) for x in P]
negs = lambda Rs: [neg(x) for x in Rs]
WR = [None]


def lab(r0, r1, T1, R, n, a=Fr(0)):
    g = lambda s, k: shq([R['%s%d' % (s, q)] for q in range(k)], a)
    Y = X1.YOf(T1, r0, r1, n)
    w1 = sub(R['cl'], m(R['Ut'], Y))
    e = m(m(X1.COf(r0, r1, n), reB(Fr(1, 3), Fr(1, 3))), w1)
    e3 = m(m(e, e), e)
    W = lmul(e3, g('Z', 4))
    WR[0] = lmul(m(m(w1, w1), w1), g('Z', 4)) if n < 2 else None
    if 'U0' not in R:
        return (Y, W, None)
    om = X1.omB(r0, r1, n)
    ov = m(om, w1)
    GG = ladd(g('ap', 3), negs(lmul(X1.rzB(r0, r1, n), g('am', 3))))
    return (Y, W, (lmul(ov, g('U', 4)), lmul(ov, g('V', 4)), lmul(Y, GG), ladd(lmul(reB(1 + r0, 1 + r1), GG), negs(lmul(om, g('bg', 3)))), lmul(om, ladd(lmul(w1, g('bl', 2)), lmul(sub(one, Y), g('bb', 3))))))

plo = lambda c, d, Rs, dl: reLo(c, d, Rs[0]) + sum((min(reLo(c, d, x), 0) * dl ** (j + 1) for j, x in enumerate(Rs[1:])))
lo = lambda R: np.minimum(DC * float(R[0]), DC * float(R[1])) + np.minimum(-DD * float(R[2]), -DD * float(R[3]))
los = lambda Rs, dl: lo(Rs[0]) + sum((np.minimum(lo(x), 0) * float(dl) ** (j + 1) for j, x in enumerate(Rs[1:])))
mg = lambda R: math.hypot(max(abs(float(R[0])), abs(float(R[1]))), max(abs(float(R[2])), abs(float(R[3]))))
mgs = lambda Rs, dl: max(1e-300, sum((mg(x) * float(dl) ** q for q, x in enumerate(Rs))))


def okF(r0, a, b, Y, W, c, d):
    w, y = (plo(c, d, W, b - a), reLo(c, d, Y))
    return c > 0 and w > 0 and (y >= 0 or b * 27 * y ** 4 < 256 * w * (c * (1 + r0)) ** 3)


def ok1(r1, b, w1, y1, c1, ta):
    return ta > 0 and w1 > 0 and (y1 + min(c1, 0) * (1 + r1) * ta >= 0 or w1 + b * ta ** 3 * (min(y1, 0) + min(c1, 0) * (1 + r1) * ta) > 0)


def okG(r1, a, b, Y, W, Q, c1, d1, tt, c3, d3, U, c4, d4, first_=None):
    t0, t1, t2, Gm, G2 = Q
    dl = b - a
    return (tt > 0 and first_ if first_ is not None else ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, tt)) and c3 >= 0 and (reLo(c3, d3, Y) > 0) and (U >= 0) and (plo(c3, d3, W, dl) + U * reLo(c3, d3, Y) >= 0) and (plo(c4, d4, negs(t1), dl) >= 0) and (plo(c4, d4, t0, dl) + U / tt * min(plo(c4, d4, negs(t2), dl), 0) + U * (min(plo(c4, d4, negs(Gm), dl), 0) + b * min(plo(c4, d4, G2, dl), 0)) > 0)


def okH(r0, r1, a, b, Y, W, Q, c1, d1, ta, c5, d5, tb, c4, d4, first_=None):
    t0, t1, t2, Gm, G2 = Q
    dl = b - a
    k = c5 * (1 + r0) * tb + reLo(c5, d5, Y)
    f = lambda q, u, v: q * u if q >= 0 else q * v
    return tb > 0 and a > 0 and (ta > 0 and first_ if first_ is not None else ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, ta)) and (c5 >= 0) and (k > 0) and (plo(c5, d5, W, dl) + a * tb ** 3 * k > 0) and (tb <= ta or plo(c4, d4, t0, dl) + f(plo(c4, d4, negs(t1), dl), ta, tb) + f(plo(c4, d4, negs(t2), dl), a * ta ** 2, b * tb ** 2) + f(plo(c4, d4, negs(Gm), dl), a * ta ** 3, b * tb ** 3) + f(plo(c4, d4, G2, dl), a ** 2 * ta ** 3, b ** 2 * tb ** 3) > 0)


def first(w, y, r1, b):
    f1 = float(1 + r1)
    cm = np.minimum(DC, 0)
    fb = float(b)
    with np.errstate(all='ignore'):
        A1 = np.where((w > 0) & (y >= 0), np.where(cm < 0, y / (np.maximum(-cm, 1e-300) * f1), 1000000000000.0), 0.0)
        lo_, hi = (np.full_like(w, 1e-12), np.full_like(w, 1000000000000.0))
        for _ in range(90):
            md = np.sqrt(lo_ * hi)
            g = (w > 0) & (w * 0.999 + fb * power(md, 3) * (np.minimum(y, 0) + cm * f1 * md) > 0)
            lo_, hi = (np.where(g, md, lo_), np.where(g, hi, md))
    return np.where(w > 0, np.maximum(A1, np.where(lo_ > 1.1e-12, lo_, 0)), -1.0) * 0.9999


def last(w, y, r0, a):
    f0 = float(1 + r0)
    fa = float(a)
    with np.errstate(all='ignore'):
        lo_, hi = (np.full_like(w, 1e-12), np.full_like(w, 10000000000000.0))
        for _ in range(95):
            md = np.sqrt(lo_ * hi)
            k = DC * f0 * md + y
            g = (DC >= 0) & (k > 1e-12 * abs(y)) & (w * np.where(w < 0, 1.001, 1) + fa * power(md, 3) * k > 0)
            lo_, hi = (np.where(g, lo_, md), np.where(g, md, hi))
    return np.where(hi < 1000000000000.0, hi * 1.000001, 1e+300)

NOT = False
MOVED = {}      # {n: (numbers x in rising order, steps)} for the small box at hand, see power
each_power = np.frompyfunc(math.pow, 2, 1)


def power(x, n):
    """x^n for each number of an array, by pow of the C library.  Many parts were made on processors where numpy takes another function, whose last
    binary digit is not always that of pow.  In few small boxes a digit of the text hangs on this: data/last_digits.tsv names for them the numbers x at
    which x^n is moved by one unit in the last place, up or down (MOVED, set by texts.py)."""
    r = each_power(x, float(n)).astype(float)
    if n in MOVED:
        xs, steps = MOVED[n]; i = np.minimum(np.searchsorted(xs, x), len(xs) - 1); hit = xs[i] == x
        if hit.any(): r = np.where(hit, np.nextafter(r, steps[i] * np.inf), r)
    return r


def moved(rows):
    """[(n, x, step)] -> MOVED"""
    out = {}
    for n in {r[0] for r in rows}: q = sorted((x, s) for m, x, s in rows if m == n); out[n] = (np.array([x for x, _ in q]), np.array([float(s) for _, s in q]))
    return out


mg2 = lambda R: max(R[0] ** 2, R[1] ** 2) + max(R[2] ** 2, R[3] ** 2)
WHY_ = ['']


def up(x):
    return dy(float(x) * (1 + 1e-09) + 1e-200, 40, True)


def tco(r0, r1, a, b, T1, R, n):
    Y = X1.YOf(T1, r0, r1, n)
    w1 = sub(R['cl'], m(R['Ut'], Y))
    e = m(m(X1.COf(r0, r1, n), reB(Fr(1, 3), Fr(1, 3))), w1)
    om = X1.omB(r0, r1, n)
    ov = m(om, w1)
    return (m(m(m(e, e), e), R['zl']), m(ov, R['ul']), m(ov, R['vl']), sub(R['gp'], m(X1.rzB(r0, r1, n), R['gm'])), m(m(om, R['g3']), addB(R['bt0'], m(reB(a, b), R['bt1']))))


def G2B(Q, dl):
    o = Q[4][0]
    [(o := addB(o, m(reB(0, dl ** (j + 1)), x))) for j, x in enumerate(Q[4][1:])]
    return o


def okT(r1, b, Y, V, g2, c, d, y0, z1, e0, e1, c2, d2, m1, m0, y1, m2, m4, ta):
    om0, A0, A1, sg, B = V
    k = (1 + r1) * ta
    C_ = [(lambda: ta > 0)(), (lambda: y0 > 0)(), (lambda: min(z1, e0, e1, m1, m0, m2, m4) >= 0)(), (lambda: c * c + d * d <= 1)(), (lambda: c2 * c2 + d2 * d2 <= 1)(), (lambda: reLo(c, d, Y) + min(c, 0) * k >= y0)(), (lambda: mg2(om0) <= (z1 * y0) ** 2)(), (lambda: z1 * b ** 2 <= e0 ** 3)(), (lambda: z1 ** 2 * b <= e1 ** 3)(), (lambda: mg2(A1) <= m1 ** 2)(), (lambda: mg2(sg) <= m0 ** 2)(), (lambda: y1 >= k)(), (lambda: mg2(Y) <= (y1 - k) ** 2)(), (lambda: mg2(B) <= m2 ** 2)(), (lambda: mg2(g2) <= m4 ** 2)(), (lambda: reLo(c2, d2, A0) > ta * m1 + m0 * e0 * ta * y1 + m2 * e1 * ta + b * z1 * m4)()]
    WHY_[0] = 'T' + ','.join((str(q) for q, x in enumerate(C_) if not x))
    return all(C_)


def findT(r1, b, Y, V, g2, cap=1000000000000.0):
    om0, A0, A1, sg, B = V
    f1, fb = (float(1 + r1), float(b))
    y = lo(Y)
    cm = np.minimum(DC, 0)
    u = lo(A0)
    l = int(np.argmax(u))
    M0, M1, MS, MB, MG, MY = (math.sqrt(float(mg2(x))) for x in (om0, A1, sg, B, g2, Y))
    if u[l] <= 0:
        return (None, 'T: A0 %.2f' % (float(u[l]) / max(1e-300, math.sqrt(float(mg2(A0))))))

    def h(t):
        k = y + cm * f1 * t
        i = int(np.argmax(k))
        if k[i] <= 0:
            return None
        z1 = M0 / k[i]
        e0, e1 = ((z1 * fb ** 2) ** (1 / 3), (z1 ** 2 * fb) ** (1 / 3))
        q_ = (t * M1, MS * e0 * t * (MY + f1 * t), MB * e1 * t, fb * z1 * MG)
        return (i, k[i], z1, e0, e1, q_) if sum(q_) < 0.998 * u[l] else None
    a_, b_ = (1e-09, cap)
    if h(a_) is None:
        k = y + cm * f1 * a_
        i = int(np.argmax(k))
        return (None, 'T: y0 %.3g A0 %.3g om0 %.3g A1 %.3g sg %.3g B %.3g G2 %.3g' % (k[i], u[l], M0, M1, MS, MB, MG))
    if h(b_) is not None:
        a_ = b_
    else:
        for _ in range(70):
            c_ = math.sqrt(a_ * b_)
            a_, b_ = (c_, b_) if h(c_) is not None else (a_, c_)
    ta = dy(a_ * 0.998, 40)
    i, k, z1, e0, e1, q_ = h(float(ta))
    sc = lambda v: tuple((x / max(Fr(1), v[0] ** 2 + v[1] ** 2) for x in v))
    c, d = sc(DIR[i])
    c2, d2 = sc(DIR[l])
    y0 = dy(float(reLo(c, d, Y) + min(c, 0) * (1 + r1) * ta) * (1 - 1e-09), 40)
    z1 = up(M0 / float(y0))
    e0, e1 = (up(float(z1 * b ** 2) ** (1 / 3)), up(float(z1 ** 2 * b) ** (1 / 3)))
    z = (c, d, y0, z1, e0, e1, c2, d2, up(M1), up(MS), up(MY + float((1 + r1) * ta)), up(MB), up(MG))
    return ((z, ta), None) if okT(r1, b, Y, V, g2, *z, ta) else (None, 'T: not exact (%s) at ta %.3g' % (WHY_[0], float(ta)))


def midE(a, b, ta, tb, V, g2, KB):
    om0, A0, A1, sg, B = V
    nB = reB(a, b)
    return addB(m(m(m(KB, KB), KB), sub(A0, m(reB(ta, tb), A1))), m(m(nB, reB(ta ** 3, tb ** 3)), addB(m(B, KB), m(nB, g2))))


def okV(r0, r1, a, b, Y, V, g2, KB, hd, cK, dK, k, kU, mo, tc, tb, c4, d4):
    om0, A0, A1, sg, B = V
    m1, m0, m2, m4, ta = (hd[8], hd[9], hd[11], hd[12], hd[13])
    y = mg2(Y)
    f = lambda t, r: (1 + r) * t
    yu = hd[10] - (1 + r1) * ta
    v2 = tb <= ta or (ta <= tc <= tb and (tc == ta or a * ta ** 3 * (reLo(hd[0], hd[1], Y) + min(hd[0], 0) * (1 + r1) * tc) > mo * kU ** 3) and (c4 * c4 + d4 * d4 <= 1) and (reLo(c4, d4, midE(a, b, tc, tb, V, g2, KB)) * tc > m0 * mo * kU ** 5))
    C_ = [a > 0, k > 0, tb > 0, tb <= max(ta, tb), okT(r1, b, Y, V, g2, *hd), cK * cK + dK * dK <= 1, reLo(cK, dK, KB) >= k, mg2(KB) <= kU ** 2, mg2(om0) <= mo ** 2, yu >= 0 and yu * yu >= y, (1 + r0) * tb >= yu, tb ** 3 * ((1 + r0) * tb - yu) * a > mo * kU ** 3, v2]
    WHY_[0] = 'V' + ','.join((str(q) for q, x in enumerate(C_) if not x)) + ' ' + WHY_[0]
    return all(C_)


def testV(r0, r1, a, b, Y, V, g2, KB):
    if a <= 0:
        return (None, 'V: n from 0')
    u = lo(KB)
    i = int(np.argmax(u))
    if u[i] <= 0:
        return (None, 'V: K %.2f' % (float(u[i]) / max(1e-300, math.sqrt(float(mg2(KB))))))
    tT, wT = findT(r1, b, Y, V, g2, 1000000.0)
    if tT is None:
        return (None, 'V: ' + wT)
    hd = tT[0] + (tT[1],)
    ta = tT[1]
    sc = lambda v: tuple((x / max(Fr(1), v[0] ** 2 + v[1] ** 2) for x in v))
    cK, dK = sc(DIR[i])
    k = dy(float(reLo(cK, dK, KB)) * (1 - 1e-09), 40)
    kU, mo = (up(math.sqrt(float(mg2(KB)))), up(math.sqrt(float(mg2(V[0])))))
    yu = float(hd[10] - (1 + r1) * ta)
    f0 = float(1 + r0)
    rhs = float(mo) * float(kU) ** 3 / float(a)
    lo_, hi = (yu / f0, max(2 * yu / f0, 1.0) + (rhs / f0) ** 0.25 * 2)
    for _ in range(80):
        md = (lo_ + hi) / 2
        lo_, hi = (lo_, md) if md ** 3 * (f0 * md - yu) > rhs * 1.000001 else (md, hi)
    tb = max(ta, dy(hi * (1 + 1e-07), 60, True))
    tc = ta
    if tb > ta:
        cm = float(min(hd[0], 0) * (1 + r1))
        ry = float(reLo(hd[0], hd[1], Y))
        nd = rhs * 1.00001 / float(ta) ** 3
        if cm < 0 and (ry - nd) / -cm > float(ta):
            tc = max(ta, dy((ry - nd) / -cm * (1 - 1e-07), 60))
    E_ = midE(a, b, tc, tb, V, g2, KB)
    w = lo(E_)
    l = int(np.argmax(w))
    c4, d4 = sc(DIR[l])
    z = (cK, dK, k, kU, mo, tc, tb, c4, d4)
    if okV(r0, r1, a, b, Y, V, g2, KB, hd, *z):
        return (('V',) + hd + z, None)
    return (None, 'V: (' + WHY_[0] + ') E %.2f small %.2g k/n %.2g ta %.3g tc %.4g tb %.4g' % (w[l] / math.sqrt(float(mg2(E_))), float(hd[9] * mo * kU ** 5 / tc) / math.sqrt(float(mg2(E_))), float(k) / float(b), float(ta), float(tc), float(tb)))

NOV = True


def testGH(r0, r1, a, b, Y, W, Q, V=None):
    dl = b - a
    w, y = (los(W, dl), lo(Y))
    t0, t1, t2, Gm, G2 = Q
    g = lambda Rs: los(Rs, dl)
    fst = first(w, y, r1, b)
    i = int(np.argmax(fst))
    tT, wT = findT(r1, b, Y, V, G2B(Q, dl)) if V is not None and (not NOT) else (None, '')
    if fst[i] <= 1e-11 and tT is None:
        return (None, 'first piece (W %.2f) %s' % (np.max(w / mgs(W, dl)), wT))
    t_ = dy(min(fst[i], 1000000000000.0), 60) if fst[i] > 1e-11 else Fr(0)
    useT = tT is not None and tT[1] > t_
    t_ = tT[1] if useT else t_
    hd = tT[0] + (t_,) if useT else tuple(DIR[i]) + (t_,)
    ot = okT if useT else None
    b0, b1, b2, b3, b4 = (g(t0), g(negs(t1)), g(negs(t2)), g(negs(Gm)), g(G2))
    why = ''
    with np.errstate(all='ignore'):
        u = np.where((DC >= 0) & (y > 0), np.maximum(-w, 0) / np.maximum(y, 1e-300), 1e+300)
        j = int(np.argmin(u))
    if a > 0:
        lst = last(w, y, r0, a)
        k = int(np.argmin(lst))
        if lst[k] < 1000000000000.0:
            tb_ = dy(lst[k], 60, True)
            ta, tB, fa, fb = (float(t_), float(tb_), float(a), float(b))
            f = lambda q, x, z: np.where(q >= 0, q * x, q * z)
            s = b0 + f(b1, ta, tB) + f(b2, fa * ta ** 2, fb * tB ** 2) + f(b3, fa * ta ** 3, fb * tB ** 3) + f(b4, fa ** 2 * ta ** 3, fb ** 2 * tB ** 3)
            l = int(np.argmax(s))
            if s[l] > 0 or tB <= ta:
                z = tuple(DIR[k]) + (tb_,) + tuple(DIR[l])
                if okH(r0, r1, a, b, Y, W, Q, None if useT else hd[0], None if useT else hd[1], t_, *z, first_=okT(r1, b, Y, V, G2B(Q, dl), *hd) if useT else None):
                    return (('HT' if useT else 'H',) + hd + z, None)
            sz = mgs(t0, dl) + mgs(t1, dl) * tB + mgs(t2, dl) * fb * tB ** 2 + mgs(Gm, dl) * fb * tB ** 3 + mgs(G2, dl) * fb ** 2 * tB ** 3
            why += 'H %.3f at %.3g .. %.3g' % (np.max(s) / sz, ta, tB)
    if u[j] < 1e+300:
        U = dy(u[j] * 1.001 + 1e-60, 90, True)
        s = b0 + float(U / t_) * np.minimum(b2, 0) + float(U) * (np.minimum(b3, 0) + float(b) * np.minimum(b4, 0))
        s = np.where(b1 >= 0, s, -1.0)
        l = int(np.argmax(s))
        if s[l] > 0:
            z = tuple(DIR[j]) + (U,) + tuple(DIR[l])
            if okG(r1, a, b, Y, W, Q, None if useT else hd[0], None if useT else hd[1], t_, *z, first_=okT(r1, b, Y, V, G2B(Q, dl), *hd) if useT else None):
                return (('GT' if useT else 'G',) + hd + z, None)
        why += ' G4 t0 & -t1 %.2f' % np.max(np.minimum(b0 / mgs(t0, dl), b1 / mgs(t1, dl)))
    return (None, why + ' ta %.3g%s %s' % (float(t_), 'T' if useT else '', wT or ''))


def label1(r0, r1, a, b, T1, R, n):
    Y, W, Q = lab(r0, r1, T1, R, n, a)
    dl = b - a
    w, y = (los(W, dl), lo(Y))
    k = DC * float(1 + r0)
    sz = mgs(W, dl)
    if WR[0] is not None:
        for e in (1, -1):
            if plo(Fr(0), Fr(e), WR[0], dl) > 0:
                return (('R', Fr(e)), Y, W, Q)
    with np.errstate(all='ignore'):
        v = np.where((DC > 0) & (w > 0) & ((y >= 0) | (float(b) * 27 * power(y, 4) * 1.0001 < 256 * w * power(k, 3))), w / sz, -1.0)
    i = int(np.argmax(v))
    if v[i] > 0 and okF(r0, a, b, Y, W, *DIR[i]):
        return (('F',) + tuple(DIR[i]), Y, W, Q)
    for e in (1, -1):
        if plo(Fr(0), Fr(e), W, dl) > 0:
            for kk in range(8, 72, 8):
                if okF(r0, a, b, Y, W, Fr(1, 2 ** kk), Fr(e)):
                    return (('F', Fr(1, 2 ** kk), Fr(e)), Y, W, Q)
    if Q is None:
        return (None, 'F (W %.2f)' % (np.max(w) / sz), Y, W)
    VV = tco(r0, r1, a, b, T1, R, n) if 'zl' in R else None
    wV = ''
    if VV is not None and (not NOV):
        g, wV = testV(r0, r1, a, b, Y, VV, G2B(Q, b - a), addB(R['K0'], m(reB(a, b), R['k1'])))
        if g is not None:
            return (g, Y, W, Q)
    g, why = testGH(r0, r1, a, b, Y, W, Q, VV)
    why = (wV or '') + ' | ' + (why or '')
    return (g, Y, W, Q) if g is not None else (None, 'W %.2f; %s' % (np.max(w) / sz, why), Y, W)

MAXP = 24


def label(r0, r1, n0, n1, T1, R, n):
    o = []
    st = [(n0, n1)]
    why = ''
    while st:
        a, b = st.pop()
        x = label1(r0, r1, a, b, T1, R, n)
        if x[0]:
            o.append((b, x[0]))
            continue
        if len(o) + len(st) + 2 > MAXP or b - a < Fr(1, 2 ** 60):
            return (None, '%d pieces, at %.1e .. %.1e: %s' % (len(o), float(a), float(b), x[1]), x[2], x[3])
        c = b / 8 if a == 0 else dy(math.sqrt(float(a) * float(b)), 70) if b > 2 * a else (a + b) / 2
        c = c if a < c < b else (a + b) / 2
        st.append((c, b))
        st.append((a, c))
    return (tuple(o), None, None, None)

TV = ('GT', 'HT', 'V')
