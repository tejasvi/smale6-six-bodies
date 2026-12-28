"""The search for the trees: a box of (p, y, w) is refuted by one of a dozen tests, or it is halved.

p and y are the two real parameters, w the complex unknown; everything is a whole number at 2^-52. Lean checks every tree again, so nothing here has to be trusted.
A tree is a nested tuple: ('skip',) ('eqBall',) ('eqBall2',) ('infeas',) ('bipolar', numbers) ('ct2', leaf) ('prune', signs left, leaf, tree) ('rebindPC', polynomials with their proofs, bundle, tree) ('split', axis, middle, tree, tree)."""
import math
import arithmetic as A
from arithmetic import S, B, Z, ONE, add, sub, mul, mulw, sqr, cube, cubew, neg, plus1, minus1, abs_hi, abs_lo, re_hi, re_lo, im_abs_hi, im_abs_lo
import steps as F
S2, S3, S4, S5, S6 = S ** 2, S ** 3, S ** 4, S ** 5, S ** 6
SF = float(S); RATIO = 21797422196473200                                     # 121/25 at 2^-52
isqrt, total = math.isqrt, math.fsum                                       # fsum: exactly rounded, the same in every version of Python
def ceil(a, b): return (a + b - 1) // b
def root_up(n): r = isqrt(n) if n > 0 else 0; return r if r * r >= n else r + 1


def cbrt_down(n):
    if n <= 0: return 0
    r = int(round(n ** (1.0 / 3.0)))
    while (r + 1) ** 3 <= n: r += 1
    while r ** 3 > n: r -= 1
    return r


def cbrt_up(n): r = cbrt_down(n); return r if n <= 0 or r ** 3 >= n else r + 1


# ---------------------------------------------------------------- functions of a polynomial: a guess in double precision, its error proved exactly
def middle(a): return complex(float(a[0][0]) / SF, float(a[0][1]) / SF)


def compose(x, f0, f1, f2, only_real=False, w_only=False):
    """f(x) to second order around the middle value, f0, f1, f2 = f and its derivatives there, rounded to whole numbers"""
    q = [complex(float(a) / SF, float(b) / SF) for a, b in x[1:15]]; g = q[:4]; h = 0.5 * f2; out = [f0] + [F.fused(f1, v) for v in q]; k = 5
    for i in range(4):
        for j in range(i, 4): out[k] = out[k] + h * (g[i] * g[i] if i == j else 2.0 * g[i] * g[j]); k += 1
    out = [(int(round(v.real * SF)), 0 if only_real else int(round(v.imag * SF))) for v in out]
    if w_only:
        for k in (1, 2, 5, 6, 7, 8, 9, 10, 11): out[k] = Z
    return tuple(out)


def inverse(d, w_only=False):
    """((polynomial, error), quantity) of 1 / d, or None"""
    lo = abs_lo(d); c = middle(d)
    if lo == 0 or F.size(c.real, c.imag) < 1e-15: return None
    i = 1.0 / c; p = compose(d, i, -i * i, 2.0 * i * i * i, w_only=w_only); e = abs_hi(minus1((mulw if w_only else mul)(d, p + (0,)))) * S; r = ceil(e, lo); return (p, r), p + (r,)


def square_root(t, w_only=False):
    c = middle(t)
    if F.size(c.real, c.imag) < 1e-15: return None
    s = F.root(c); p = compose(t, s, F.quotient(complex(0.5), s), F.quotient(complex(-0.25), s * c), w_only=w_only); q = p + (0,); lo = abs_lo(q)
    if lo == 0: return None
    d = abs_hi(sub((mulw if w_only else mul)(q, q), t)); disc = lo * lo - d * S
    if disc <= 0: return None
    r = lo - isqrt(disc)
    while r * (2 * lo - r) < d * S: r += 1
    return None if 2 * lo <= r or d * S > r * (2 * lo - r) else ((p, r), p + (r,))


def real_cube_root(t):
    c = middle(t).real
    if c < 0.5: return None
    p = compose(t, complex(c ** (1.0 / 3.0)), complex((1.0 / 3.0) * (c ** (-2.0 / 3.0))), complex((-2.0 / 9.0) * (c ** (-5.0 / 3.0))), only_real=True); q = p + (0,); lo = re_lo(q)
    if lo < S // 2: return None
    den = (lo * lo) // S + lo + S; r = ceil(abs_hi(sub(cube(q), t)) * S, den); return (p, r), p + (r,)


def cube_root(t, t0, last=0):
    """the cube root near 1 when it is known to lie within t0 of 1; last: see steps.angle"""
    if t0 >= S // 2: return None
    c = middle(t); a = F.size(c.real, c.imag)
    if a < 1e-12 or c.real <= 0: return None
    th = F.angle(c.imag, c.real, last) / 3.0; r0 = (a ** (1.0 / 3.0)) * complex(math.cos(th), math.sin(th))
    p = compose(t, r0, F.quotient((1.0 / 3.0) * r0, c), F.quotient((-2.0 / 9.0) * r0, c * c)); q = p + (0,); lo = re_lo(q)
    if lo <= 0: return None
    a = S - t0; b = im_abs_hi(q); u = a * a + a * lo + lo * lo; v = t0 * t0 + t0 * b + b * b
    if u <= v or (u - v) // S == 0: return None
    r = ceil(abs_hi(sub(cube(q), t)) * S, (u - v) // S); return (p, r), p + (r,)


# ---------------------------------------------------------------- what depends on the box of (p, y) only
WITNESSES = 'invP invPmq invCp1 m2 m3 invM2 invM3 invQ invIp1 invW invM2s invM3s invS invSp1 beS etS'.split()
def bundle(r1, p0, p1, y0, y1):
    """(polynomials with their errors, dictionary of the quantities) of a box of (p, y), or None; r1 = the second root of the quadratic equation for c"""
    if p0 <= S or p0 > p1 or y0 <= 0 or y0 > y1: return None
    w = {}; none = ((Z,) * 15, 0)
    def certify(name, r):
        if r is None: raise ArithmeticError
        w[name] = r[0]; return r[1]
    try:
        p = A.interval(p0, p1, 0); y = A.interval(y0, y1, 1); c = sub(sqr(p), y) if r1 else y
        if (re_lo(c) < S // 2) if r1 else (re_hi(c) > S): return None
        ip = certify('invP', inverse(p)); q = mul(c, ip); pmq = mul(y, ip) if r1 else sub(p, q); cp = plus1(c); ipmq = certify('invPmq', inverse(pmq)); icp = certify('invCp1', inverse(cp))
        f2 = mul(plus1(sqr(p)), icp); m2c = mul(mul(q, sqr(f2)), mul(ipmq, icp)); f3 = mul(mul(p, plus1(sqr(q))), icp); m3c = mul(mul(mul(p, icp), sqr(f3)), ipmq)
        m2 = certify('m2', real_cube_root(m2c)); m3 = certify('m3', real_cube_root(m3c)); ip1 = plus1(A.times_i(p))
        if r1:
            sig = mul(mul(pmq, cp), mul(certify('invQ', inverse(q)), sqr(certify('invIp1', inverse(ip1))))); s = ONE; sp = plus1(sig); m2s = minus1(mul(m2, sig)); m3s = plus1(mul(plus1(m3), sig)); m2e = mul(m2, sig); m3e = mul(m3, sig); m23e = mul(mul(m2, m3), sig); w['invS'] = none; ins = ONE
        else:
            w['invQ'] = w['invIp1'] = none; sig = ONE; s = mul(mul(mul(q, sqr(ip1)), ipmq), icp); sp = plus1(s); m2s = sub(m2, s); m3s = add(m3, sp); m2e, m3e, m23e = m2, m3, mul(m2, m3); ins = certify('invS', inverse(s))
        W = add(mul(m2, sp), mul(m3, s)); im2 = certify('invM2', inverse(m2)); im3 = certify('invM3', inverse(m3)); iw = certify('invW', inverse(W)); im2s = certify('invM2s', inverse(m2s)); im3s = certify('invM3s', inverse(m3s)); isp = certify('invSp1', inverse(sp))
        req = mul(A.const((RATIO, 0)), sqr(plus1(add(m2, m3)))); be = certify('beS', square_root(mul(mul(neg(W), im3), im2s))); et = certify('etS', square_root(mul(mul(neg(W), im2), im3s)))
    except ArithmeticError: return None
    ws = mul(W, sig) if r1 else W; m2sp = mul(m2, sp); m3ss = mul(m3, s); l56 = mul(neg(cube(mul(m3, im2))), mul(s, isp))
    d = dict(p=p, c=c, q=q, m2=m2, m3=m3, sig=sig, m2_e=m2e, m3_e=m3e, m23_e=m23e, s=s, sp1=sp, W23=W, invW=iw, invM2s=im2s, invM3s=im3s, invS=ins, invSp1=isp, Mreq2=req, beS=be, etS=et, preQ=mul(mul(ws, isp), im2s),
             preR=mul(mul(neg(ws), ins), im3s), L56=l56, m2sp1=m2sp, m3s_c=m3ss, cU1=mul(m2sp, im2s), cU2=mul(mul(neg(sp), m3), im3s), uConst=mul(neg(sp), mul(mul(mul(m2, m2e), m3), iw)))
    v = max(re_hi(m2), 0), max(re_hi(m3), 0)
    if 0 in v: return None
    d.update(m2Lo=max(re_lo(m2), S), m2Hi=v[0], m3Lo=max(re_lo(m3), S), m3Hi=v[1], sigHi=abs_hi(sig), m2eHi=abs_hi(m2e), m3eLo=abs_lo(m3e), m3eHi=abs_hi(m3e), m23eLo=abs_lo(m23e), m23eHi=abs_hi(m23e), WsigHi=abs_hi(ws), sLo=abs_lo(s),
             sHi=abs_hi(s), sp1Lo=abs_lo(sp), sp1Hi=abs_hi(sp), WLo=abs_lo(W), WHi=abs_hi(W), m2sLo=abs_lo(m2s), m2sHi=abs_hi(m2s), m3sLo=abs_lo(m3s), m3sHi=abs_hi(m3s), MreqLo=max(re_lo(req), 0), L56Hi=abs_hi(l56), L56m1Lo=abs_lo(minus1(l56)),
             isR1=r1, pLo=p0, pHi=p1, yLo=y0, yHi=y1); return w, d


def pole(d, second):
    """a disc around w = 0 (or around w = -1 for second = True) in which there is no solution"""
    m, n, ms, ns, s, t = ('m3', 'm2', 'm3s', 'm2s', 'sp1', 's') if second else ('m2', 'm3', 'm2s', 'm3s', 's', 'sp1'); g = lambda k, e: d[k + e]
    if 0 in (g(n, 'Lo'), g(ms, 'Lo'), d['WLo'], g(t, 'Lo'), g(ns, 'Lo')): return None
    for f in (0.45, 0.35, 0.25, 0.18, 0.12, 0.08, 0.05, 0.03, 0.02, 0.01, 0.005, 0.002):
        rad = int(round(f * SF)); other = root_up(ceil(d['WHi'] * S6, g(n, 'Lo') * g(ms, 'Lo') * (S - rad) ** 3)); near = isqrt((d['WLo'] * S6) // (g(m, 'Hi') * g(ns, 'Hi') * rad ** 3))
        if not d['isR1'] and other < g(n, 'Lo') and near > 0:
            rho = ceil(other * (near + g(m, 'Hi')) * S, (g(n, 'Lo') - other) * near)
            if rho < S:
                rm = ceil(S3, (S - rho) ** 2)
                for a in (0.1, 0.25, 0.45, 0.65, 0.8):
                    al = int(round(a * SF))
                    if rm * g(s, 'Hi') * S4 < g(m, 'Lo') * near ** 2 * al ** 3:
                        rc = cbrt_up(ceil(rm * g(s, 'Hi') * g(ns, 'Hi') * S, d['WLo'])); u = ceil(S * (S - al) + rc * (S + rad), S - al)
                        if (near + g(m, 'Hi')) ** 2 * g(t, 'Hi') * u ** 3 < d['MreqLo'] * near ** 2 * g(ns, 'Lo') * S2: return dict(useNoW=True, rad=rad, otherH=other, nearL=near, rho=rho, uHi=u, alpha=al, rmax=rm, rcub=rc)
        if near > g(m, 'Hi'):
            rho = cbrt_up(ceil(g(n, 'Hi') * (other + g(n, 'Hi')) ** 2 * g(s, 'Hi') * S3, g(m, 'Lo') * (near - g(m, 'Hi')) ** 2 * g(t, 'Lo')))
            if rho < S:
                u = ceil(S2, S - rho)
                if g(n, 'Hi') * (other + g(n, 'Hi')) ** 2 * g(s, 'Hi') * u ** 3 < d['MreqLo'] * d['WLo'] * S5: return dict(useNoW=False, rad=rad, otherH=other, nearL=near, rho=rho, uHi=u, alpha=0, rmax=0, rcub=0)
    return None


def outer(d):
    """a circle outside of which there is no solution"""
    if 0 in [d[k] for k in ('m2Lo', 'm3Lo', 'm2sLo', 'm3sLo', 'WLo', 'sLo', 'sp1Lo')]: return None
    for f in (1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0, 18.0, 28.0, 45.0, 80.0):
        R = int(round(f * SF)); a, b = R - S, R + S; be = root_up(ceil(d['WHi'] * S6, d['m3Lo'] * d['m2sLo'] * a ** 3)); et = root_up(ceil(d['WHi'] * S6, d['m2Lo'] * d['m3sLo'] * R ** 3))
        u6 = cbrt_down((d['MreqLo'] * d['WLo'] * S5) // (d['m2Hi'] * (et + d['m2Hi']) ** 2 * d['sp1Hi'])); u5 = cbrt_down((d['MreqLo'] * d['WLo'] * S5) // (d['m3Hi'] * (be + d['m3Hi']) ** 2 * d['sHi'])); u0 = v0 = 0
        if not d['isR1']:
            du = ceil(be * d['m2Hi'] * d['sp1Hi'] + et * d['m3Hi'] * d['sHi'] + d['m2Hi'] * d['m3Hi'] * S, S2); t3 = (d['m2Lo'] * d['m2Lo'] * d['m3Lo']) // (d['WHi'] * S); t1 = ceil(d['m2Hi'] * (ceil(R * be, S) * d['sHi'] + d['m2Hi'] * be), d['m2sLo'] * S)
            t2 = ceil(d['m3Hi'] * d['sHi'] * ceil(R * et, S), d['m3sLo'] * S); u0 = (d['sp1Lo'] * (t3 - t1 - t2)) // du if t3 > t1 + t2 and du > 0 else 0
            t3 = (d['m2Lo'] * d['m3Lo'] * d['m3Lo'] * d['sLo']) // (d['WHi'] * S2); t1 = ceil(d['m2Hi'] * d['sHi'] * d['sp1Hi'] * ceil(a * be, S), d['m2sLo'] * S2); t2 = ceil(d['m3Hi'] * d['sHi'] * (d['m3Hi'] * et + d['sp1Hi'] * ceil(b * et, S)), d['m3sLo'] * S2)
            v0 = ((t3 - t1 - t2) * S) // du if t3 > t1 + t2 and du > 0 else 0
        u, x = (u0, True) if u0 > u6 else (u6, False); v, z = (v0, True) if v0 > u5 else (u5, False)
        if u == 0 or v == 0: continue
        q = ceil(d['WsigHi'] * (R + u) ** 3 * S5, d['sp1Lo'] * d['m2sLo'] * a ** 3 * u ** 3); r = ceil(d['WsigHi'] * (b + v) ** 3 * S5, d['sLo'] * d['m3sLo'] * R ** 3 * v ** 3); aq, br = root_up(q * S), root_up(r * S)
        if aq + br < S: return dict(rOut=R, beH=be, etH=et, uL=u, um1L=v, useR0u=x, useR0um1=z, qH=q, rH=r, aQ=aq, bR=br)
    return None


# ---------------------------------------------------------------- one box: the tests from the cheapest to the dearest
def near(lo, hi): return 0 if lo <= 0 <= hi else min(abs(lo), abs(hi))
def far(lo, hi): return max(abs(lo), abs(hi))


BIP = 'r0Lo r0Hi r1Lo r1Hi abeLo abeHi aetLo aetHi uMin um1Min mode qH rH aQ bR'.split()
def bipolar(d, box):
    """the test with absolute values only: the numbers of the proof (mode 0 .. 9), or None"""
    if 0 in [d[k] for k in ('m2Lo', 'm3Lo', 'WLo', 'sLo', 'sp1Lo', 'm2sLo', 'm3sLo')]: return None
    x0, x1, y0, y1 = box[4:]; yl, yh = near(y0, y1), far(y0, y1); a, b = near(x0, x1), far(x0, x1); r0l, r0h = isqrt(a * a + yl * yl), root_up(b * b + yh * yh); a, b = near(x0 + S, x1 + S), far(x0 + S, x1 + S); r1l, r1h = isqrt(a * a + yl * yl), root_up(b * b + yh * yh)
    if r0l == 0 or r1l == 0: return None
    m2l, m2h, m3l, m3h, wl, wh, sl, sh, tl, th, nl, nh, ol, oh, req = [d[k] for k in ('m2Lo', 'm2Hi', 'm3Lo', 'm3Hi', 'WLo', 'WHi', 'sLo', 'sHi', 'sp1Lo', 'sp1Hi', 'm2sLo', 'm2sHi', 'm3sLo', 'm3sHi', 'MreqLo')]
    beh = root_up(ceil(wh * S6, m3l * nl * r1l ** 3)); bel = isqrt((wl * S6) // (m3h * nh * r1h ** 3)); eth = root_up(ceil(wh * S6, m2l * ol * r0l ** 3)); etl = isqrt((wl * S6) // (m2h * oh * r0h ** 3))
    t1h, t1l = ceil(beh * m2h * th, S2), (bel * m2l * tl) // S2; t2h, t2l = ceil(eth * m3h * sh, S2), (etl * m3l * sl) // S2; t3h, t3l = d['m23eHi'], d['m23eLo']; duh = t1h + t2h + t3h; dul = max(0, t1l - t2h - t3h, t2l - t1h - t3h, t3l - t1h - t2h)
    u1 = ceil(th * m2h * (ceil(r0h * sh, S) + d['m2eHi']) * beh, nl * S2); u2 = ceil(th * m3h * sh * r0h * eth, ol * S2 * S); u3 = ceil(th * m2h * d['m2eHi'] * m3h, wl * S2); unh = u1 + u2 + u3; unl = max(0, (tl * m2l * d['m23eLo']) // (wh * S) - u1 - u2)
    v1 = ceil(m2h * sh * th * r1h * beh, nl * S2 * S); v2 = ceil(m3h * sh * (d['m3eHi'] + ceil(th * r1h, S)) * eth, ol * S2); v3 = ceil(m2h * m3h * d['m3eHi'] * sh, wl * S2); vmh = v1 + v2 + v3; vml = max(0, (d['m23eLo'] * m3l * sl) // (wh * S) - v1 - v2)
    pwh = ceil(m2h * d['m2eHi'] * th * r1h * beh, nl * S2 * S) + ceil(m3h * d['m3eHi'] * sh * r0h * eth, ol * S2 * S) + ceil(d['m23eHi'] * (ceil(m2h * th, wl) + r0h), S)
    eh, el = eth + m2h, max(0, m2l - eth, etl - m2h); bh, bl = beh + m3h, max(0, m3l - beh, bel - m3h); ch = ceil(m2h * beh + m3h * eth, S); cl = max(0, (m2l * bel) // S - ceil(m3h * eth, S), (m3l * etl) // S - ceil(m2h * beh, S))
    u = max(cbrt_down((req * wl * S5) // (m2h * eh ** 2 * th)), (unl * S) // duh if duh > 0 else 0); v = max(cbrt_down((req * wl * S5) // (m3h * bh ** 2 * sh)), (vml * S) // duh if duh > 0 else 0)
    def proof(mode, *n): return (r0l, r0h, r1l, r1h, bel, beh, etl, eth, u, v, mode) + (n or (0, 0, 0, 0))
    if dul > 0 and m2h * eh ** 2 * th * unh ** 3 < req * wl * dul ** 3 * S2: return proof(0)
    if dul > 0 and m3h * bh ** 2 * sh * vmh ** 3 < req * wl * dul ** 3 * S2: return proof(1)
    if dul > 0 and d['m23eHi'] * ch ** 2 * pwh ** 3 < req * wl * dul ** 3 * S: return proof(2)
    if m3l * bl ** 2 * sl * vml ** 3 > m2h * eh ** 2 * th * unh ** 3: return proof(3)
    if m2l * el ** 2 * tl * unl ** 3 > m3h * bh ** 2 * sh * vmh ** 3: return proof(4)
    if (u > 0 and unh * S < dul * u) or (v > 0 and vmh * S < dul * v): return proof(5)
    if u > 0 and d['m3eHi'] * ch ** 2 * (u + r0h) ** 3 < el ** 2 * tl * u ** 3: return proof(6)
    if u > r0h and d['m3eLo'] * cl ** 2 * (u - r0h) ** 3 > eh ** 2 * th * u ** 3: return proof(7)
    ws = d['WsigHi']; q = min(ceil(ws * pwh ** 3 * S5, tl * nl * unl ** 3 * r1l ** 3) if unl > 0 else 10 ** 30, ceil(ws * (u + r0h) ** 3 * S5, tl * nl * u ** 3 * r1l ** 3) if u > 0 else 10 ** 30)
    r = min(ceil(ws * pwh ** 3 * S5, sl * ol * vml ** 3 * r0l ** 3) if vml > 0 else 10 ** 30, ceil(ws * (v + r1h) ** 3 * S5, sl * ol * v ** 3 * r0l ** 3) if v > 0 else 10 ** 30)
    if q < 10 ** 25 and r < 10 ** 25:
        a, b = root_up(q * S), root_up(r * S)
        if a + b < S: return proof(8, q, r, a, b)
    if v > 0:
        a = ceil(2 * beh * m3l * S + beh * beh * S, m3l * m3l); b = ceil(2 * eth * m2l * S + eth * eth * S, m2l * m2l); c = ceil(3 * S2 * v * v + 3 * S2 * S * v + S2 * S2, v * v * v)
        if d['L56m1Lo'] * S > d['L56Hi'] * a + (b + c) * S + b * c: return proof(9)
    return None


def rest23(a, b, t):
    x, y, z = ceil(a * a, S), ceil(b * b, S), ceil(a * b, S)
    return ceil(t * (x + 6 * z + 3 * y), S) + ceil(t * t * ceil(3 * x * b + 6 * a * y + y * b, S), S2) + ceil(t * t * t * ceil(3 * x * y + 2 * z * y, S), S3) + ceil(t * t * t * t * ceil(x * y * b, S2), S4)


def killer(r1, box, d, w, wp, be, et, du, un, comb, fix):
    """the cheapest of the tests 10, 11, 5, 0 .. 4, 6 .. 9 that excludes one choice of the two signs: (number, uMin, mode, five inverses, cube root, multipliers), or None"""
    bem, etp = sub(be, d['m3']), add(et, d['m2']); eh = abs_hi(etp); u = cbrt_down((d['MreqLo'] * d['WLo'] * S5) // (d['m2Hi'] * eh ** 2 * d['sp1Hi'])) if eh > 0 and d['sp1Hi'] > 0 else 0
    def proof(k, u=0, mode=0, i1=None, i2=None, i3=None, i4=None, i5=None, cc=None, far=()): return k, u, mode, i1, i2, i3, i4, i5, cc, far
    if not r1 and box[1] > 0 and 1000000 * box[1] * box[1] <= 3000001 * S2:
        ul, el, wl = abs_lo(un), abs_lo(etp), abs_lo(sub(w, d['s']))
        if ul > 0 and el > 0 and wl > 0 and d['m3Lo'] > 0 and d['sLo'] > 0:
            t = ceil(abs_hi(du) * S, ul); a = ceil(ceil(abs_hi(un) * S, el) * S, d['m3Lo']); b = ceil(a * S, d['sLo'])
            if 300 * wl * S > (2 * b + 3 * S) * S + 100 * rest23(a, abs_hi(w), t) * S + (100 * d['sHi'] + S) * rest23(b, S, t): return proof(10)
    if 0 < box[0] <= box[1] and 0 < box[2] <= box[3]:
        ul = abs_lo(un); t1 = ceil(abs_hi(du) * S, ul) if ul > 0 else None; t2 = ceil(S * S, u) if u > 0 else None; t = t2 if t1 is None else t1 if t2 is None else min(t1, t2); use = u if t2 is not None and (t1 is None or t2 < t1) else 0
        if t is not None:
            ok = True; cl, ch = box[2], box[3]
            if r1: cl = box[0] * box[0] - box[3] * S; ch = box[1] * box[1] - box[2] * S; ok = cl > 0 and ch >= cl; cl, ch = cl // S, (ch + S - 1) // S
            if ok:
                wh = abs_hi(w); wt = ceil(wh * t, S)
                if 16 * t <= S and 16 * wt <= S and (S + ch) * (3 * wt) + (S + box[1]) * (3 * t) < 2 * min(S + cl, box[0]) * S:
                    x = near(box[4] + S * S // (S + ch), box[5] + ceil(S * S, S + cl)); y = near(box[6] - ceil(box[1] * S, S + cl), box[7] - (box[0] * S) // (S + ch))
                    if 3 * max(x, y) * S > 2 * (ceil((S + box[1]) * S, S + cl) * (11 * t) + ceil(11 * wh * wt, S) * S): return proof(11, use)
    if u > 0 and d['m3eHi'] * abs_hi(comb) ** 2 * (u + abs_hi(w)) ** 3 < abs_lo(etp) ** 2 * d['sp1Lo'] * u ** 3: return proof(5, u)
    dl = abs_lo(du); u1 = sub(un, du); up = add(un, mul(w, du)); e2, b2, c2 = sqr(etp), sqr(bem), sqr(comb); lim = d['MreqLo'] * d['WLo'] * dl ** 3; un3 = cube(un); n6 = mul(mul(d['m2sp1'], e2), un3)
    if dl > 0 and abs_hi(n6) * S4 < lim: return proof(0)
    n5 = mul(mul(d['m3s_c'], b2), cube(u1))
    if dl > 0 and abs_hi(n5) * S4 < lim: return proof(1)
    up3 = cube(up); n4 = mul(mul(d['m23_e'], c2), up3)
    if dl > 0 and abs_hi(n4) * S4 < lim: return proof(2)
    r56 = add(n5, n6)
    if abs_lo(r56) > 0: return proof(3)
    r46 = add(mul(mul(d['m3_e'], c2), up3), mul(mul(e2, d['sp1']), un3))
    if abs_lo(r46) > 0: return proof(4)
    M = None; wd = None; r = inverse(du)
    if r is not None:
        wd, i = r; M = []
        for k, (a, sq, num, sign) in enumerate(((d['m2sp1'], e2, un, 1), (d['m3s_c'], b2, u1, -1), (d['m23_e'], c2, up, -1))):
            m = mul(mul(mul(a if sign > 0 else neg(a), sq), cube(mul(num, i))), d['invW']); M.append(m)
            if re_hi(sub(m, d['Mreq2'])) < 0 or im_abs_lo(m) > 0: return proof(6, mode=k, i1=wd)
    r46t = z6 = wd56 = wcc = wd6 = None
    if u > 0 and ceil(S2, u) < S // 2:
        r = inverse(mul(d['m3s_c'], b2))
        if r is not None:
            wd56, i = r; cc = cube_root(mul(mul(neg(d['m2sp1']), e2), i), ceil(S2, u), sum(v for r, _, v in fix or () if r < 0))
            if cc is not None:
                wcc = cc[0]; t = sub(ONE, cc[1]); r46t = add(mul(mul(d['m3_e'], c2), cube(plus1(mul(w, t)))), mul(e2, d['sp1']))
                if abs_lo(r46t) > 0: return proof(7, u, 0, wd56, cc=wcc)
                if abs_lo(sub(mul(t, un), du)) > 0: return proof(7, u, 1, wd56, cc=wcc)
                r = inverse(mul(d['m2sp1'], e2))
                if r is not None:
                    wd6, i = r; z6 = mul(mul(d['W23'], cube(t)), i)
                    if im_abs_lo(z6) > 0 or re_hi(z6) <= 0 or re_lo(minus1(mul(z6, d['Mreq2']))) > 0: return proof(7, u, 2, wd56, wd6, cc=wcc)
    qrp = w1 = w2 = None; a, b = inverse(mul(un, wp)), inverse(mul(u1, w))
    if a is not None and b is not None:
        w1, i1 = a; w2, i2 = b; q = mul(d['preQ'], cube(mul(up, i1))); r = mul(d['preR'], cube(mul(up, i2))); qrp = sub(sqr(minus1(add(q, r))), mul(A.scale(4, q), r))
        if abs_lo(qrp) > 0: return proof(8, i1=w1, i2=w2)
    eqs = [(0, A.real(r56)), (1, A.imag(r56)), (2, A.real(r46)), (3, A.imag(r46))]
    if qrp is not None: eqs += [(4, A.real(qrp)), (5, A.imag(qrp))]
    if M is not None: eqs += [(6, A.imag(M[0])), (7, A.imag(M[1])), (8, A.imag(M[2]))]
    if r46t is not None: eqs += [(9, A.real(r46t)), (10, A.imag(r46t))]
    if z6 is not None: eqs.append((11, A.imag(z6)))
    for row in multipliers(eqs, fix):
        nz = [(e, k, q) for (e, q), k in zip(eqs, row) if k]
        if not nz: continue
        s = A.ZERO
        for _, k, q in nz: s = add(s, A.scale(k, q))
        if re_lo(s) > 0 or re_hi(s) < 0:
            ids = {e for e, _, _ in nz}; c = bool(ids & {9, 10, 11}); return proof(9, u if c else 0, 0, wd if ids & {6, 7, 8} else None, w1 if ids & {4, 5} else None, w2 if ids & {4, 5} else None, wd56 if c else None, wd6 if 11 in ids else None, wcc if c else None, tuple((e, k) for e, k, _ in nz))
    return None


def multipliers(eqs, fix):
    """whole-number multipliers for which the sum of the real equations may keep one sign: least squares over the four variables, five candidates.
    fix: where a value stood so near to one half that the search, with other last digits, rounded it the other way: (row, place, difference)"""
    L = [[q[0][0] / SF] + [q[1 + j][0] / SF for j in range(4)] for _, q in eqs]; qn = [total(abs(q[5 + j][0] / SF) for j in range(10)) for _, q in eqs]; R = [q[15] / SF for _, q in eqs]; sc = [max(abs(l[0]), total(abs(v) for v in l[1:]), a + b, 1e-30) for l, a, b in zip(L, qn, R)]
    W = [1.0 / ((a + b) / s + 1e-6) for a, b, s in zip(qn, R, sc)]; C = [l[0] / s * w for l, s, w in zip(L, sc, W)]; G = [[v / s * w for v in l[1:]] for l, s, w in zip(L, sc, W)]
    M = [[total(g[i] * g[j] for g in G) + (1e-12 if i == j else 0.0) for j in range(4)] for i in range(4)]; X = [[-total(g[i] * c for g, c in zip(G, C))] + [1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
    for j in range(4):
        p = max(range(j, 4), key=lambda i: abs(M[i][j])); M[j], M[p] = M[p], M[j]; X[j], X[p] = X[p], X[j]
        if M[j][j] == 0: return
        for i in range(j + 1, 4):
            f = M[i][j] / M[j][j]
            for k in range(j, 4): M[i][k] -= f * M[j][k]
            for k in range(5): X[i][k] -= f * X[j][k]
    for j in range(3, -1, -1):
        for k in range(5): X[j][k] = (X[j][k] - total(M[j][i] * X[i][k] for i in range(j + 1, 4))) / M[j][j]
    for r in range(5):
        v = [(total(g[i] * X[i][0] for i in range(4)) + c) * w / s for g, c, w, s in zip(G, C, W, sc)] if r == 0 else [total(X[r - 1][1 + i] * g[i] for i in range(4)) * w / s for g, w, s in zip(G, W, sc)]; m = max(abs(x) for x in v)
        if m < 1e-30 or not math.isfinite(m): continue
        v = [int(round(x / m * 4096.0)) for x in v]
        for a, b, c in fix or ():
            if a == r: v[b] += c
        yield v


def leaf(r1, d, box, mask, fix):
    """tries to exclude every choice of signs that is left in mask: (choices still open, proof or None, axis for the next cut)"""
    a, b = box[5] - box[4], box[7] - box[6]; ax = 2 if a >= b else 3; wide = max(a / SF, b / SF); w = A.rectangle(*box[4:]); wp = plus1(w); r = square_root(w, True), square_root(wp, True)
    if None in r: return mask, None, ax
    (w0, s0), (w1, s1) = r; r = inverse(s0, True), inverse(s1, True)
    if None in r: return mask, None, ax
    (v0, i0), (v1, i1) = r; be = mul(d['beS'], cubew(i1)); et = mul(d['etS'], cubew(i0)); ws = w if r1 else mul(w, d['s'])
    P = [(q, neg(q)) for q in (be, et, mul(d['m2'], be), mul(d['m3'], et), mul(be, d['m2sp1']), mul(et, d['m3s_c']), mul(mul(d['cU1'], add(ws, d['m2_e'])), be), mul(mul(d['cU2'], ws), et))]; done = []; left = mask; E = [0.0] * 4
    for k in range(4):
        if not mask >> k & 1: continue
        i, j = k >> 1, k & 1; b_, e_ = P[0][i], P[1][j]; du = sub(add(P[4][i], P[5][j]), d['m23_e']); un = add(add(P[6][i], P[7][j]), d['uConst']); r = killer(r1, box, d, w, wp, b_, e_, du, un, add(P[2][i], P[3][j]), fix and fix.get(k))
        if r is not None: done.append((k, r)); left &= ~(1 << k); continue
        for q in (du, un, b_, e_):
            c = max(S // 10, A.up(*q[0])); g = [A.up(*v) for v in q[1:5]]; z = [A.up(*v) for v in q[5:15]]
            for n, e in enumerate((g[0] + z[0] // 2 + z[1] + z[2] + z[3], g[1] + z[4] // 2 + z[1] + z[5] + z[6], g[2] + z[7] // 2 + z[2] + z[5] + z[8], g[3] + z[9] // 2 + z[3] + z[6] + z[8])): E[n] += e / c
    proof = (w0, v0, w1, v1, tuple(done)) if done else None
    if left == 0: return 0, proof, 2
    if wide > 0.30 or sum(E) == 0: return left, proof, ax
    f = 1.5 if wide > 0.05 else 1.0; E = [E[0], E[1], E[2] * f, E[3] * f]; return left, proof, max(range(4), key=lambda n: E[n])


OM = (-2251799813685248, 3900231685776981); OMC = (-2251799813685248, -3900231685776981)     # the two cube roots of 1 at 2^-52
def equilateral(r1, box):
    """is the box near the masses of the equilateral triangle?"""
    return 200 * box[2] >= 399 * S if r1 else 10000 * box[1] * box[1] <= 30001 * S2


def impossible(r1, p0, p1, y0, y1):
    """no positive masses belong to this box of (p, y)"""
    if p0 <= S or p0 > p1 or y0 <= 0 or y0 > y1: return False
    a, b = p0 * p0, p1 * p1
    if r1: h, l = b - y0 * S, a - y1 * S; return h <= S2 or (l >= S2 and h * (S2 + b) ** 2 * S < y0 * (S2 + l) ** 3) or (h > 0 and y0 * y0 * S2 * S2 > h * (h + S2) ** 2)
    m = a - y1 * S; return m > 0 and y1 * (S2 + b) ** 2 < m * (S + y0) ** 3


def large(d): return 25000 * d['m3Hi'] ** 4 * d['sigHi'] <= d['m2Lo'] ** 3 * d['sLo'] * S


class Search:
    """the tree over one box; r0, r1, R = radii of the discs that are excluded already; fix = {leaf number: {signs: corrections}}, see texts.py"""
    def __init__(s, second, r0, r1, R, fix=None): s.second, s.r0, s.r1, s.R, s.fix, s.n = second, r0, r1, R, fix, 0
    def tree(s, d, box, mask, depth):
        x0, x1, y0, y1 = box[4:]; xf, yf, zf = far(x0, x1), far(y0, y1), far(x0 + S, x1 + S); xn, yn = near(x0, x1), near(y0, y1)
        if xf * xf + yf * yf <= s.r0 * s.r0 or zf * zf + yf * yf <= s.r1 * s.r1 or s.R * s.R <= xn * xn + yn * yn: return ('skip',)
        if box[0] > 0 and box[1] > 0 and equilateral(s.second, box):
            w = A.rectangle(x0, x1, y0, y1)
            if (abs_hi(sub(w, A.const(OM))) + 1) * 80 <= S if s.second else abs_hi(sub(w, d['s'])) * 50 <= S: return ('eqBall',)
            if (abs_hi(sub(w, A.const(OMC))) + 1) * 50 <= S: return ('eqBall2',)
        if box[0] > S and box[2] > 0 and (large(d) or impossible(s.second, *box[:4])): return ('infeas',)
        b = bipolar(d, box)
        if b is not None: return ('bipolar', b)
        n = s.n; s.n += 1; left, proof, ax = leaf(s.second, d, box, mask, s.fix and s.fix.get(n))
        if left == 0: return ('ct2', proof)
        prune = proof is not None and left < mask and bin(mask ^ left).count('1') >= 2 and depth <= 18; m = left if prune else mask; lo, hi = box[2 * ax:2 * ax + 2]
        if hi - lo < 2: ax = max(range(4), key=lambda k: box[2 * k + 1] - box[2 * k]); lo, hi = box[2 * ax:2 * ax + 2]
        c = (lo + hi) // 2; t = ('split', ax, c, s.child(d, box[:2 * ax + 1] + (c,) + box[2 * ax + 2:], m, depth + 1, ax), s.child(d, box[:2 * ax] + (c,) + box[2 * ax + 1:], m, depth + 1, ax)); return ('prune', left, proof, t) if prune else t
    def child(s, d, box, mask, depth, ax):
        """the tree of a half: after a cut in p or y the quantities of the smaller box are made anew"""
        if ax < 2:
            if impossible(s.second, *box[:4]): return ('infeas',)
            r = bundle(s.second, *box[:4])
            if r is not None: return ('rebindPC', r[0], r[1], s.tree(r[1], box, mask, depth))
        return s.tree(d, box, mask, depth)
