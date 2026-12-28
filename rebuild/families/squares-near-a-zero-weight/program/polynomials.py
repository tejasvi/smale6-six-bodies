"""Polynomials in the two variables of a box, coefficients in units of 2^-128, with a bound for the rest: the same whole-number steps as in the Lean library.

A complex number is (a, b, c, d) = (a - b) + i (c - d) in whole numbers that are not negative (`Pt`); a disc has a radius as fifth number (`CB`). A function on the box is
(blocks, linear parts, bound) (`TK`): block d holds the coefficients of x^(d-j) y^j. D = (half width of x, half width of y, [])."""
import math
import mpmath as mp
P, K, ONE = 128, 6, 1 << 128            # precision, order
TWO_P = mp.mpf(2) ** P; SQRT3_HALF = math.isqrt(3 << 2 * (P - 1)); PT0 = (0, 0, 0, 0)

def pt_add(a, b):
    r = a[0] + b[0] - a[1] - b[1]; i = a[2] + b[2] - a[3] - b[3]; return (r if r > 0 else 0, -r if r < 0 else 0, i if i > 0 else 0, -i if i < 0 else 0)

def pt_neg(a): return (a[1], a[0], a[3], a[2])

def pt_conj(a):
    return (a[0], a[1], a[3], a[2])

def pt_mul(P, a, b):
    ap, aq, bp, bq = a; cp, cq, dp, dq = b
    rp = ap * cp + aq * cq + (bp * dq + bq * dp)
    rq = ap * cq + aq * cp + (bp * dp + bq * dq)
    ip = ap * dp + aq * dq + (bp * cp + bq * cq)
    iq = ap * dq + aq * dp + (bp * cq + bq * cp)
    rp_ = rp >> P; rq_ = rq >> P; ip_ = ip >> P; iq_ = iq >> P
    return (nsub(rp_, rq_), nsub(rq_, rp_), nsub(ip_, iq_), nsub(iq_, ip_))

def pt_mod(a): return modub(a[0], a[1], a[2], a[3])

def pt_inv(P, a):
    x = nsub(a[0], a[1]); x_ = nsub(a[1], a[0]); y = nsub(a[2], a[3]); y_ = nsub(a[3], a[2])
    ax = x + x_; ay = y + y_; X = ax * ax + ay * ay
    S = 1 << (P + P)
    return (ndiv(S * x, X), ndiv(S * x_, X), ndiv(S * y_, X), ndiv(S * y, X))

def cdivP(P, a): return (a >> P) + 1

def lsAdd(a, b):
    i = min(len(a), len(b)); return [pt_add(p, q) for p, q in zip(a, b)] + (b[i:] if i >= len(a) else a[i:])

def lsNeg(a): return [pt_neg(x) for x in a]

def lsMul(P, cf, cg, a, b):
    """the linear part of a product"""
    out = []; n = max(len(a), len(b))
    for i in range(n):
        x = a[i] if i < len(a) else PT0
        y = b[i] if i < len(b) else PT0
        out.append(pt_add(pt_mul(P, cf, y), pt_mul(P, cg, x)))
    return out

def lsBound(a, ds):
    s = 0
    for x, d in zip(a, ds): s += pt_mod(x) * d
    return s

def supS(P, D, f): return cdivP(P, lsBound(f[1], D[2]))

def nsub(a, b):
    return a - b if a > b else 0

def ndiv(a, b):
    return a // b if b != 0 else 0

def absN(p, q): return abs(p - q)

def modub(p1, q1, p2, q2):
    """an upper bound for the length of a complex number"""
    x = abs(p1 - q1); y = abs(p2 - q2); return (x + (y * 425 >> 10) if x >= y else y + (x * 425 >> 10)) + 1

def cb_up(a):
    """upper bound for the absolute value on the disc"""
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    return modub(ap, aq, bp, bq) + ar

def cb_lo2(a):
    """lower bound for its square"""
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq); X = ax * ax + ay * ay
    if not (ar * ar < X): return 0
    return nsub(X + ar * ar, 2 * ar * modub(ap, aq, bp, bq))

def cb_nz(a):
    """the disc does not hold 0"""
    if a is None: return False
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq)
    return ar * ar < ax * ax + ay * ay

def cb_reNeg(a):
    """the real part is negative on the disc"""
    if a is None: return False
    return a[0] + a[4] < a[1]

def distInf(a, b):
    return max(abs((a[0] - a[1]) - (b[0] - b[1])), abs((a[2] - a[3]) - (b[2] - b[3])))

def takeN(n, A): return list(A[:n])

def cutCo(d, F): return [takeN(d + 1 + i, A) for i, A in enumerate(F)]

def coAdd(F, G):
    out = [lsAdd(A, B) for A, B in zip(F, G)]
    return out + [list(x) for x in (F[len(G):] if len(F) > len(G) else G[len(F):])]

def coNeg(F): return [lsNeg(A) for A in F]

def _sshr(v, P): return v >> P if v >= 0 else -((-v) >> P)

def _canon(re, im): return (re if re > 0 else 0, -re if re < 0 else 0, im if im > 0 else 0, -im if im < 0 else 0)

def gMulShr_fast(P, L, F, G):
    """the product of two polynomials, cut at order L - 1 and shifted back by P places toward zero"""
    m, n = len(F), len(G); tot = 0
    for i in range(min(m, L)): tot = max(tot, i + min(L - i, n))
    Fs = [[(a[0] - a[1], a[2] - a[3]) for a in A] for A in F]
    Gs = [[(b[0] - b[1], b[2] - b[3]) for b in B] for B in G]
    sre = [[] for _ in range(tot)]; sim = [[] for _ in range(tot)]
    for i in range(min(m, L)):
        A = Fs[i]
        if not A: continue
        for j in range(min(L - i, n)):
            B = Gs[j]
            if not B: continue
            p = i + j
            size = len(A) + len(B) - 1
            R = sre[p]; I = sim[p]
            if len(R) < size:
                R.extend([0] * (size - len(R))); I.extend([0] * (size - len(I)))
            for a, (ar, ai) in enumerate(A):
                for b, (br, bi) in enumerate(B):
                    R[a + b] += ar * br - ai * bi
                    I[a + b] += ar * bi + ai * br
    return [[_canon(_sshr(r, P), _sshr(q, P)) for r, q in zip(sre[p], sim[p])] for p in range(tot)]

def dmax(D): return D[1] if D[0] <= D[1] else D[0]

def wpow(P, dl, n, v):
    for _ in range(n): v = (v * dl >> P) + 1
    return v

def modSum(n, A):
    s = 0
    for a, b, c, d in A[:n + 1]:
        x = abs(a - b); y = abs(c - d); s += (x + (y * 425 >> 10) if x >= y else y + (x * 425 >> 10)) + 1
    return s

def normsG(P, dl, d, F): return [wpow(P, dl, d + i, modSum(d + i, A)) for i, A in enumerate(F)]

def dropSum(k, a, b):
    s = 0
    for x in a:
        s += x * sum(b[k:]); k = max(k - 1, 0)
    return s

def cen(f):
    co = f[0]
    return co[0][0] if co and co[0] else PT0

def norms(P, D, f): return normsG(P, dmax(D), 0, f[0])

def rndCo(P, dl, K):
    s = 2
    for n in range(K): s += wpow(P, dl, n + 1, 2 * (n + 2))
    return s

def rndK(P, K, D): return rndCo(P, dmax(D), K) + cdivP(P, 4 * sum(D[2]))

def tk_add(f, g): return (coAdd(f[0], g[0]), lsAdd(f[1], g[1]), f[2] + g[2])

def tk_neg(f): return (coNeg(f[0]), lsNeg(f[1]), f[2])

def tk_sub(f, g): return tk_add(f, tk_neg(g))

def tk_ofPt(c): return ([[c]], [], 0)

def tk_cst(P, b, n):
    v = n << P
    return tk_ofPt((0, v, 0, 0) if b else (v, 0, 0, 0))

def tk_mul(P, K, D, f, g):
    """product: polynomial part cut at order K, the rest and all roundings go into the bound"""
    sf = norms(P, D, f); sg = norms(P, D, g)
    aS = supS(P, D, f); bS = supS(P, D, g)
    aN = sum(sf[1:]); bN = sum(sg[1:])
    dropped = (dropSum(K + 1, sf, sg) + aN * bS) + (aS * bN + aS * bS)
    supf = sum(sf) + aS + f[2]
    supg = sum(sg) + bS
    co = gMulShr_fast(P, K + 1, cutCo(0, f[0]), cutCo(0, g[0]))
    return (co, lsMul(P, cen(f), cen(g), f[1], g[1]), cdivP(P, dropped + supf * g[2] + supg * f[2]) + rndK(P, K, D))

def cbRad(P, D, f): return sum(norms(P, D, f)[1:]) + supS(P, D, f) + f[2]

def tk_toCB(P, D, f):
    """the disc of all values on the box"""
    c = cen(f)
    return (c[0], c[1], c[2], c[3], cbRad(P, D, f))

def noE(f): return (f[0], f[1], 0)

def nbits(fuel, n):
    c = 0
    while fuel > 0 and n > 0:
        c += 1; n >>= 1; fuel -= 1
    return c

def newton(P, K, D, g, n, u):
    """approximate inverse by Newton steps"""
    one = tk_cst(P, False, 1)
    for _ in range(n):
        u = noE(tk_add(u, tk_mul(P, K, D, u, tk_sub(one, tk_mul(P, K, D, g, u)))))
    return u

def invCand(P, K, D, g): return noE(newton(P, K, D, g, nbits(K, K), tk_ofPt(pt_inv(P, cen(g)))))

def fx(x):
    return int(mp.nint(mp.mpf(x) * TWO_P))

def ptc(z):
    z = mp.mpc(z)
    a = fx(mp.re(z))
    b = fx(mp.im(z))
    return (max(a, 0), max(-a, 0), max(b, 0), max(-b, 0))

def ptr(x):
    a = fx(mp.mpf(x))
    return (max(a, 0), max(-a, 0), 0, 0)

def pt_re(a):
    return (a[0], a[1], 0, 0)

def tk_conj(f):
    return ([[pt_conj(a) for a in row] for row in f[0]], [pt_conj(a) for a in f[1]], f[2])

def tk_re(f):
    return ([[pt_re(a) for a in row] for row in f[0]], [pt_re(a) for a in f[1]], f[2])

def tk_half():
    return ([[(1 << (P - 1), 0, 0, 0)]], [], 0)

def tk_omg():
    return ([[(0, 1 << (P - 1), SQRT3_HALF, 0)]], [], 1)

def tk_omg2():
    return ([[(0, 1 << (P - 1), 0, SQRT3_HALF)]], [], 1)

def drop_order(Kout, D, f):
    """cut at a lower order, the rest goes into the bound"""
    k1 = Kout + 1
    ns = norms(P, D, f)
    return (f[0][:k1], f[1], f[2] + sum(ns[k1:]))

def tk_sq(Kv, D, f):
    return tk_mul(P, Kv, D, f, f)

def tk_cube(Kv, D, f):
    return tk_mul(P, Kv, D, f, tk_mul(P, Kv, D, f, f))

def tk_normSq(Kv, D, f):
    return tk_mul(P, Kv, D, f, tk_conj(f))

def cert_inv(Kv, D, g, cand):
    """from an approximate inverse to one with a proved bound"""
    c = noE(cand)
    dm = tk_sub(tk_cst(P, False, 1), tk_mul(P, Kv, D, g, c))
    d = cb_up(tk_toCB(P, D, dm))
    if not (d < ONE):
        return None
    rad = (cb_up(tk_toCB(P, D, c)) * d) // (ONE - d) + 1
    return (c[0], c[1], rad)

def cert_cbrt(Kv, D, g, cand):
    """the same for the cube root"""
    c = noE(cand)
    res = tk_sub(g, tk_cube(Kv, D, c))
    rRes = cb_up(tk_toCB(P, D, res))
    cLo2 = cb_lo2(tk_toCB(P, D, c))
    if not (0 < cLo2):
        return None
    rad = ((rRes << (P + P)) // cLo2) + 1
    if not (64 * rad * rad < cLo2):
        return None
    return (c[0], c[1], rad)

def cert_rsqrt(Kv, D, g, cand):
    """the same for one over the square root"""
    c = noE(cand)
    res = tk_sub(tk_cst(P, False, 1), tk_mul(P, Kv, D, tk_sq(Kv, D, c), g))
    d = cb_up(tk_toCB(P, D, res))
    if not (2 * d < ONE):
        return None
    rad = (cb_up(tk_toCB(P, D, c)) * d) // (ONE - d) + 1
    cLo2 = cb_lo2(tk_toCB(P, D, c))
    if not (4 * rad * rad < cLo2):
        return None
    return (c[0], c[1], rad)

def make_inv_cand(Kv, D, g):
    """approximate inverse"""
    return noE(invCand(P, Kv, D, g))

def make_cbrt_cand(Kv, g, u0):
    """approximate cube root next to the number u0"""
    D0 = (0, 0, [])
    u = tk_ofPt(ptc(u0))
    inv3 = tk_ofPt(ptr(mp.mpf(1) / 3))
    c2 = tk_cst(P, False, 2)
    for _ in range(5):
        u2 = noE(tk_sq(Kv, D0, u))
        iu2 = noE(invCand(P, Kv, D0, u2))
        num = tk_add(tk_mul(P, Kv, D0, c2, u), tk_mul(P, Kv, D0, g, iu2))
        u = noE(tk_mul(P, Kv, D0, inv3, num))
    return u

def make_rsqrt_cand(Kv, g, u0):
    """approximate inverse of the square root next to u0"""
    D0 = (0, 0, [])
    p = tk_ofPt(ptc(u0))
    half = tk_half()
    three = tk_cst(P, False, 3)
    for _ in range(5):
        gp2 = noE(tk_mul(P, Kv, D0, g, tk_sq(Kv, D0, p)))
        p = noE(tk_mul(P, Kv, D0, half, tk_mul(P, Kv, D0, p, tk_sub(three, gp2))))
    return p
