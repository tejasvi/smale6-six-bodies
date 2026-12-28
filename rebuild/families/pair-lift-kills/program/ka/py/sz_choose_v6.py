""
import math
from fractions import Fraction as Fr

lo1 = lambda a, b: max(Fr(0), a, -b)  # noqa: E731


def dy(x, n=12, up=False):
    """short dyadic below (above) the float x"""
    if x == 0: return Fr(0)
    m, e = math.frexp(abs(x)); s = m * 2 ** n; k = (math.ceil if (up == (x > 0)) else math.floor)(s); r = Fr(int(k)) * Fr(2) ** (e - n); return r if x > 0 else -r


def choose(R):
    """data of the leaf from the five rectangles: (dict, room) or (None, room, why)"""
    R2, R3, Rs, Rm, Rq = R
    if not (Rs[0] > 0 and R2[0] >= 0 and R3[0] >= 0): return None, 0.0, 's or masses'
    ml, mh = max(Fr(0), Rm[0]), Rm[1]; Ml, Mh = 1 + R2[0] + R3[0], 1 + R2[1] + R3[1]
    if mh <= 0: return None, 0.0, 'mu negative'
    c = dy(float(max((1 + Rs[0] ** 2) / Rs[0], (1 + Rs[1] ** 2) / Rs[1])) * (1 + 1e-9), 16, True); d = min(Fr(1, 2), dy(float(Rs[1] / (1 + Rs[1] ** 2)) * (1 + 1e-9), 16, True)) if Rs[1] <= 1 else Fr(1, 2)
    if not (1 + Rs[0] ** 2 <= c * Rs[0] and 1 + Rs[1] ** 2 <= c * Rs[1] and (d >= Fr(1, 2) or Rs[1] <= 1 and Rs[1] <= d * (1 + Rs[1] ** 2))): return None, 0.0, 'range of s'
    h = mh + Mh; g = dy(max(float((d ** 2 * h + 2 * c * mh) / 3), math.sqrt(float((2 * d * h * mh + c ** 2 * mh ** 2) / 3)), float(h * mh ** 2) ** (1 / 3)) * (1 + 1e-6), 16, True); w = ml + Ml - g
    if w <= 0: return None, 1e-9 * float((ml + Ml) / g), 'k0'
    kl = min(R2[0] + R3[0] + R2[0] * R3[0], 3 * w * (ml + Ml) - Mh * mh)
    if kl < 0: return None, 1e-8 * float((3 * w * (ml + Ml)) / (Mh * mh)), 'k0 A'
    kl = dy(float(kl) * (1 - 1e-9), 20) if kl > 0 else Fr(0)
    l2 = lo1(Rq[0], Rq[1]) ** 2 + lo1(Rq[2], Rq[3]) ** 2; u2 = max(Rq[0] ** 2, Rq[1] ** 2) + max(Rq[2] ** 2, Rq[3] ** 2); ql = dy(math.sqrt(float(l2)) * (1 - 1e-6), 20) if l2 > 0 else Fr(0); qh = dy(math.sqrt(float(u2)) * (1 + 1e-6), 20, True); best = None
    room = lambda t: float((Ml * ml + kl + t * w) ** 3 / (qh * (mh + Mh + t)))  # noqa: E731
    cand = [(room(Fr(0)), Fr(0), Fr(1, 2), Fr(0))]
    if ql > 0:
        ka = None
        if Rq[1] <= 0: ka, ta = Fr(0), Fr(4, 7)
        else:
            lo = lo1(Rq[2], Rq[3])
            if lo > 0:
                ka = dy(float(Rq[1] / lo) * (1 + 1e-9), 20, True); ta = dy(math.tan((math.pi / 2 - math.atan(float(ka))) / 3) * (1 - 1e-5), 16)
        if ka is not None and ta > 0 and 3 * ta ** 2 < 1 and ka * (3 * ta - ta ** 3) < 1 - 3 * ta ** 2 and Rq[1] <= ka * lo1(Rq[2], Rq[3]):
            V0 = float(ta) ** 3 * float(ql) / (1 + float(ta) ** 2) ** 1.5; a, b = 0.0, 1.0; f = lambda t: t ** 3 * (float(d) ** 3 * t + float(mh)) ** 2  # noqa: E731
            while f(b) < V0: b *= 2
            for _ in range(80): m = (a + b) / 2; a, b = (m, b) if f(m) < V0 else (a, m)
            for i in (1.0, .7, .5, .35, .25, .15, .1, .05):
                t = dy(a * i * (1 - 1e-6), 20)
                if t > 0: cand.append((room(t), t, ta, ka))
    cand.sort(key=lambda x: -x[0])
    for r, t1, ta, ka in cand:
        if r <= 1: break
        x = dict(c=c, d=d, g=g, t1=t1, ta=ta, ka=ka, kl=kl, ql=ql, qh=qh)
        if ok(x, R): return x, r, ''
    return None, cand[0][0], 'room %.3g' % cand[0][0]


def ok(x, R):
    """= P1SZE.szOK"""
    R2, R3, Rs, Rm, Rq = R; c, d, g, t1, ta, ka, kl, ql, qh = (x[k] for k in ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh')); ml = max(Fr(0), Rm[0]); Ml, Mh = 1 + R2[0] + R3[0], 1 + R2[1] + R3[1]; w = ml + Ml - g; mh = Rm[1]
    return (0 < Rs[0] and 0 <= R2[0] and 0 <= R3[0] and 0 <= c and 0 <= d and 1 + Rs[0] ** 2 <= c * Rs[0] and 1 + Rs[1] ** 2 <= c * Rs[1] and (d >= Fr(1, 2) or Rs[1] <= 1 and Rs[1] <= d * (1 + Rs[1] ** 2)) and 0 <= kl <= R2[0] + R3[0] + R2[0] * R3[0] and 0 <= ql and 0 <= qh and 0 < g and 0 <= t1 and 0 <= ka
            and ql ** 2 <= lo1(Rq[0], Rq[1]) ** 2 + lo1(Rq[2], Rq[3]) ** 2 and max(Rq[0] ** 2, Rq[1] ** 2) + max(Rq[2] ** 2, Rq[3] ** 2) <= qh ** 2 and d ** 2 * (mh + Mh) + 2 * c * mh <= 3 * g and 2 * d * (mh + Mh) * mh + c ** 2 * mh ** 2 <= 3 * g ** 2 and (mh + Mh) * mh ** 2 <= g ** 3
            and 0 < w and Mh * mh + kl <= 3 * w * (ml + Ml) and qh * (mh + Mh + t1) < (Ml * ml + kl + t1 * w) ** 3
            and (t1 == 0 or (0 < ta and 3 * ta ** 2 < 1 and ka * (3 * ta - ta ** 3) < 1 - 3 * ta ** 2 and Rq[1] <= ka * lo1(Rq[2], Rq[3]) and (t1 ** 3 * (d ** 3 * t1 + mh) ** 2) ** 2 * (1 + ta ** 2) ** 3 < ta ** 6 * ql ** 2)))


