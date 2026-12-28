#!/usr/bin/env python3
#
import math, sys
def absN(p, q): return p - q if p > q else q - p
def modub(a, b, c, e):
    x = a - b if a > b else b - a; y = c - e if c > e else e - c
    return (x + ((y * 425) >> 10) + 1) if x > y else (y + ((x * 425) >> 10) + 1)
def add(A, B):
    if A is None: return B
    if B is None: return A
    a, b, c, e, r = A; a2, b2, c2, e2, r2 = B; x = a + a2 - b - b2; y = c + c2 - e - e2
    return (x if x > 0 else 0, -x if x < 0 else 0, y if y > 0 else 0, -y if y < 0 else 0, r + r2)
def neg(A): return None if A is None else (A[1], A[0], A[3], A[2], A[4])
def sub(A, B): return add(A, neg(B))
def mul(P, A, B):
    if A is None or B is None: return None
    a, b, c, e, r = A; a2, b2, c2, e2, r2 = B
    rp = (a * a2 + b * b2 + c * e2 + e * c2) >> P; rq = (a * b2 + b * a2 + c * c2 + e * e2) >> P; ip = (a * c2 + b * e2 + c * a2 + e * b2) >> P; iq = (a * e2 + b * c2 + c * b2 + e * a2) >> P
    x = rp - rq; y = ip - iq; er = modub(a, b, c, e) * r2 + modub(a2, b2, c2, e2) * r + r * r2
    return (x if x > 0 else 0, -x if x < 0 else 0, y if y > 0 else 0, -y if y < 0 else 0, (er >> P) + 3)
def cst1(P): return (1 << P, 0, 0, 0, 0)
def up(A): return 0 if A is None else modub(A[0], A[1], A[2], A[3]) + A[4]
def lo2(A):
    if A is None: return 0
    a, b, c, e, r = A; x = a - b; y = c - e; X = x * x + y * y
    return 0 if not r * r < X else max(0, X + r * r - 2 * r * modub(a, b, c, e))
def im_nz(A): return A is not None and A[4] < absN(A[2], A[3])
def conj(A): return None if A is None else (A[0], A[1], A[3], A[2], A[4])
def nz(A):
    if A is None: return False
    x = A[0] - A[1]; y = A[2] - A[3]; return A[4] * A[4] < x * x + y * y
def down(d, A): return None if A is None else (A[0] >> d, A[1] >> d, A[2] >> d, A[3] >> d, (A[4] >> d) + 3)
def isqrt(n):
    if n == 0: return 0
    x = 1 << (((n.bit_length() - 1) >> 1) + 1)
    for _ in range(5): x = (x + n // x) >> 1
    return x
def low(A):
    if A is None: return 0
    x = A[0] - A[1]; y = A[2] - A[3]; X = x * x + y * y; q = isqrt(X); m = min(q, X // q if q else 0)
    return max(0, m - A[4]) if m * m <= X else 0
def rsq(P, T):
    if T is None: return None
    a, b, c, e, r = T; x = absN(a, b); y = absN(c, e); m = isqrt(x * x + y * y); p = isqrt((max(0, m + a - b) << P) >> 1); q = isqrt((max(0, m + b - a) << P) >> 1); p1 = (p << P) // m if m else 0; q1 = (q << P) // m if m else 0
    X = (p1, 0, 0, q1, 0) if e <= c else (p1, 0, q1, 0, 0); d = up(sub(cst1(P), mul(P, mul(P, X, X), T))); one = 1 << P
    return (X[0], X[1], X[2], X[3], up(X) * d // (2 * (one - d)) + 1) if 2 * d < one else None
def cinv(P, T):
    if T is None: return None
    a, b, c, e, r = T; x = absN(a, b); y = absN(c, e); Z = x * x + y * y; S = 1 << (2 * P); dv = lambda n: n // Z if Z else 0
    X = (dv(S * max(0, a - b)), dv(S * max(0, b - a)), dv(S * max(0, e - c)), dv(S * max(0, c - e)), 0); d = up(sub(cst1(P), mul(P, X, T))); one = 1 << P
    return (X[0], X[1], X[2], X[3], up(X) * d // (one - d) + 1) if d < one else None
def cbrt_up(n):
    x = 1 << (((n.bit_length() - 1) if n else 0) // 3 + 1)
    for _ in range(6): x = (2 * x + n // (x * x)) // 3 if x else 0
    c = x + 1; return c if n <= c * c * c else None
def rb(r): return (0, 0, 0, 0, r)
def half(u): h = (u + 1) >> 1; return (h, 0, 0, 0, h)
def pos_ball(b):
    u = up(b); return b if b is not None and 2 * b[4] <= u else half(u)
def sgn(b, x): return neg(x) if b else x
def cube(P, x): return mul(P, mul(P, x, x), x)
def dom(Q, al, rest, T): t = up(T); return rest * rest * t * t * t < lo2(al) << (3 * Q)
def comb(Q, w, x, y): return add(add(x, y), mul(Q, w, mul(Q, x, y)))
class CD: pass
def mk_data(Q, sg3, s3h, A2, A3, a2, a3, w1, w2b, mu2b, w3):
    one = cst1(Q); c = CD(); c.Q = Q; c.sg3 = sg3; c.A2, c.A3, c.a2, c.a3, c.w1, c.w3 = A2, A3, a2, a3, w1, w3; c.w2 = pos_ball(w2b); w2u = up(c.w2); c.oA2 = sub(one, A2); c.oA3 = sub(one, A3); c.dA = sub(A2, A3); a23 = cube(Q, a2); a33 = cube(Q, a3); c.w1l = low(w1); c.w3l = low(w3)
    w1i = cinv(Q, w1); ci = cinv(Q, sub(one, mul(Q, c.w2, c.oA2)))
    if w1i is None or ci is None: return None
    al = mul(Q, A2, w1i); c.w2u = w2u; c.w3u = up(w3); c.uMl = (c.w1l * c.w3l) >> Q; c.A22 = mul(Q, A2, A2); c.A32 = mul(Q, A3, A3); c.m2A2 = mul(Q, pos_ball(mu2b), A2); c.w3A3 = mul(Q, w3, A3); c.w3A2 = mul(Q, w3, A2); c.q12 = mul(Q, c.oA2, a23); c.q13 = mul(Q, c.oA3, a33); c.q23 = mul(Q, c.dA, mul(Q, a23, a33)); c.wA = ((w2u * up(A2)) >> Q) + 1
    c.e12 = comb(Q, c.w2, comb(Q, c.w2, al, comb(Q, c.w2, al, al)), mul(Q, c.oA2, ci)); H = 1 << (Q - 1); c.om = (0, H, s3h, 0, 2); c.om2 = (0, H, 0, s3h, 2); return c
def near_cell(cd, kb, xp, xq, yp, yq, h):
    Q = cd.Q; one = cst1(Q); M = lambda a, b: mul(Q, a, b); s = (xp, xq, yp, yq, ((h * 1449) >> 10) + 1); s2 = M(s, s); s3 = M(s2, s); x = M(cd.m2A2, sub(one, s3)); dx = up(x)
    if not 4 * dx <= 1 << Q: return False
    t = add(add(one, M(((1 << Q) // 3, 0, 0, 0, 1), x)), rb(((11 * dx * dx) >> (Q + 6)) + 1)); v3 = add(one, x); al23 = M(s, sub(cd.A32, M(cd.A22, s2))); T23 = sgn(cd.sg3, M(cd.dA, sub(cd.A3, M(cd.A2, s2)))); x23 = rsq(Q, T23)
    for v in ((t,) if kb == 0 else (M(cd.om, t),) if kb == 1 else (M(cd.om2, t),)):
        v2 = M(v, v); T12 = M(cd.oA2, sub(M(cd.A2, s2), v2)); T13 = sgn(cd.sg3, M(cd.oA3, sub(cd.A3, v2))); al12 = M(M(M(cd.a3, s), v), sub(M(cd.A22, s2), v2)); al13 = neg(M(M(cd.a2, v), sub(cd.A32, v2))); x13 = rsq(Q, T13)
        if x13 is None: return False
        X13 = cube(Q, x13); t2 = M(al13, X13); x12 = rsq(Q, T12)
        if x12 is None and x23 is None: return False
        if x12 is None:
            if not dom(Q, al12, up(t2) + up(M(al23, cube(Q, x23))), T12): return False
            continue
        if x23 is None:
            if not dom(Q, al23, up(t2) + up(M(al12, cube(Q, x12))), T23): return False
            continue
        X12 = cube(Q, x12); X23 = cube(Q, x23); t1 = M(al12, X12); t3 = M(al23, X23); pre = None
        for e12, e13 in ((0, 0), (0, 1), (1, 0), (1, 1)):
            if nz(add(add(sgn(e12, t1), sgn(e13, t2)), t3)): continue
            if pre is None:
                P12 = M(cd.q12, X12); P13 = M(cd.q13, X13); P23 = M(cd.q23, X23); n3 = M(cd.A2, sub(s3, v3)); nl = low(n3); nu = up(n3); n3c = conj(n3); c = up(add(M(s2, add(cd.w1, M(cd.w3, v2))), M(cd.w2, v2))); g1 = neg(M(cd.w3A3, P12)); g2 = M(cd.w3A2, P13); g3 = M(cd.w3, P23)
                m1 = neg(M(M(cd.A3, M(s3, v3)), P12)); m2 = M(M(cd.A2, v3), P13); m3 = M(s3, P23); pre = 1
            g = sub(add(sgn(e12, g1), sgn(e13, g2)), g3); n5 = sub(add(sgn(e12, m1), sgn(e13, m2)), m3)
            if im_nz(M(n5, n3c)): continue
            gu = up(g); ml = (cd.w3l * low(n5)) >> Q; mu = ((cd.w3u * up(n5)) >> Q) + 1; b = cd.uMl * nl * nl + ((9 * ml * nl + 24 * ml * ml) << Q)
            if not c * c * c * gu * gu * nu * nu * nu * (nu + 9 * mu) < b * b * b: return False
    return True
def far_cell(cd, rho, xp, xq, yp, yq, h):
    Q = cd.Q; one = cst1(Q); M = lambda a, b: mul(Q, a, b); v = (xp, xq, yp, yq, ((h * 1449) >> 10) + 1); v2 = M(v, v); v3 = M(v2, v); Dl = low(add(M(cd.w1, v3), cd.w3A3)); ru = rho
    if Dl:
        c = cbrt_up((cd.wA << (3 * Q)) // Dl + 1)
        if c is not None and c <= rho: ru = c
    yu = ((up(v) * ru) >> Q) + 1; y2 = rb(((yu * yu) >> Q) + 1); r2 = rb(((ru * ru) >> Q) + 1); x12 = rsq(Q, M(cd.oA2, sub(cd.A2, y2)))
    if x12 is None: return False
    x23 = rsq(Q, sgn(cd.sg3, M(cd.dA, sub(M(cd.A3, r2), cd.A2))))
    if x23 is None: return False
    X12 = cube(Q, x12); X23 = cube(Q, x23); T13 = sgn(cd.sg3, M(cd.oA3, sub(cd.A3, v2))); t1 = M(M(v, cd.a3), M(sub(cd.A22, y2), X12)); al13 = M(M(v, cd.a2), sub(v2, cd.A32)); t3 = M(sub(cd.A22, M(cd.A32, r2)), X23); x13 = rsq(Q, T13)
    if x13 is None: return dom(Q, al13, up(t1) + up(t3), T13)
    X13 = cube(Q, x13); t2 = M(al13, X13); pre = None
    for e12, e13 in ((0, 0), (0, 1), (1, 0), (1, 1)):
        if nz(sub(add(sgn(e12, t1), sgn(e13, t2)), t3)): continue
        if pre is None:
            Di = cinv(Q, M(cd.w3A3, sub(one, v3))); Gi = cinv(Q, M(cd.w3, sub(v2, cd.A3))); P13 = M(cd.q13, X13); Wi = cinv(Q, P13)
            if Di is None or Gi is None or Wi is None: return False
            P12 = M(cd.q12, X12); P23 = M(cd.q23, X23); vP = M(M(cd.A2, v3), P13); b0 = M(cd.A3, P12); b1 = M(v3, b0); gm = M(sub(y2, cd.A2), Gi); w = cd.w2; e3 = comb(Q, w, gm, comb(Q, w, gm, gm)); pre = 1
        q1 = M(sub(sub(sgn(e13, vP), sgn(e12, b1)), P23), Di)
        if im_nz(q1): continue
        lam = neg(sgn(e13, M(M(sub(sub(sgn(e13, vP), sgn(e12, b0)), P23), Di), Wi))); L = comb(Q, w, cd.e12, comb(Q, w, e3, comb(Q, w, lam, lam)))
        if L is None: return False
        ex = ((9 * cd.w2u * up(q1) * max(0, L[0] + L[4] - L[1])) >> (2 * Q)) + 1
        if not L[0] + L[4] + ex < L[1] + (12 << Q) + 27 * low(q1): return False
    return True
def outer_ok(cd, Vi):
    Q = cd.Q; one = cst1(Q); M = lambda a, b: mul(Q, a, b); s3 = ((up(cd.w3A3) * Vi ** 3) >> (3 * Q)) + 1
    if not s3 < cd.w1l: return False
    yu = cbrt_up((cd.wA << (3 * Q)) // (cd.w1l - s3) + 1)
    if yu is None: return False
    ru = ((yu * Vi) >> Q) + 1; y2 = rb(((yu * yu) >> Q) + 1); r2 = rb(((ru * ru) >> Q) + 1); b2 = rb(((Vi * Vi) >> Q) + 1); x12 = rsq(Q, M(cd.oA2, sub(cd.A2, y2))); x23 = rsq(Q, sgn(cd.sg3, M(cd.dA, sub(M(cd.A3, r2), cd.A2)))); x13 = rsq(Q, sgn(cd.sg3, M(cd.oA3, sub(M(cd.A3, b2), one))))
    if x12 is None or x23 is None or x13 is None: return False
    return (up(M(M(cd.a2, cube(Q, x13)), sub(one, M(cd.A32, b2)))) + up(M(sub(cd.A22, M(cd.A32, r2)), cube(Q, x23)))) * Vi < low(M(cd.a3, M(sub(cd.A22, y2), cube(Q, x12)))) << Q
class Open(Exception): pass
def cover(test, n, xp, xq, yp, yq, h, tree=None, lim=None):
    """number of squares looked at; raises Open if a square stays open or the count passes lim[0]"""
    if lim is not None:
        lim[0] -= 1
        if lim[0] < 0: raise Open("too many squares")
    if test(xp, xq, yp, yq, h): return 1
    if n == 0: raise Open("open at depth")
    k = (h + 1) >> 1; return 1 + sum(cover(test, n - 1, *q, k, None, lim) for q in ((xp + k, xq, yp + k, yq), (xp + k, xq, yp, yq + k), (xp, xq + k, yp + k, yq), (xp, xq + k, yp, yq + k)))
def box_data(E, u0f, v0f, hx, sg3, tv, K, Q):
    """mirror of covBox; returns (cd, dict of numbers) or None"""
    G = E.G; mp = E.mp; TK = E.TK; P = G.P; d = P - Q; u0f, v0f = mp.mpf(u0f), mp.mpf(v0f); hf = mp.mpf(2) ** -hx
    mu = lambda x, y: TK.tk_mul(P, K, D, x, y); ad, sb, ng = TK.tk_add, TK.tk_sub, TK.tk_neg; sq = lambda x: G.tk_sq(K, D, x); cu = lambda x: G.tk_cube(K, D, x); one = TK.tk_cst(P, False, 1)
    t0, v0 = G.ptr(u0f), G.ptr(v0f); dx = G.fx(hf); D = (dx, dx, []); x = ad(TK.tk_ofPt(t0), G.tk_varX()); v = ad(TK.tk_ofPt(v0), G.tk_varY())
    u = (cu(x) if sg3 else ng(cu(x))) if tv else x; a2 = ad(u, mu(G.tk_I(), v)); R2 = ad(sq(u), sq(v)); N1 = sb(sq(R2), u); N2 = mu(R2, sb(one, mu(u, R2))); Qf = ad(sb(one, mu(TK.tk_cst(P, False, 2), mu(u, R2))), cu(R2))
    if tv: f = mu(sq(v), sq(Qf)); c0 = G.base_tv_num(u0f, v0f, sg3)["cVQ"]
    else: f = mu(mu(u if sg3 else ng(u), sq(v)), sq(Qf)); c0 = G.base_uv_num(u0f, v0f, sg3)["N3"]
    cb = G.make_cbrt_cand(K, f, c0, real_only=True); r = G.cert_cbrt(K, D, f, cb)
    if r is None: return None
    N3 = mu(x, r) if tv else r; ic = lambda z: G.make_inv_cand(K, D, z); ci = lambda z, c: G.cert_inv(K, D, z, c); den = ad(mu(N1, a2), N2); zs = (ad(ad(N1, N2), N3), N2, N3, den, a2); bc = [ic(z) for z in zs]; iv = [ci(z, c) for z, c in zip(zs, bc)]
    if None in iv: return None
    iS, i2, i3, iD, b2 = iv; B2 = sq(b2); b3 = ng(mu(N3, iD)); B3 = ng(mu(ad(mu(N1, B2), N2), i3)); F = lambda t: down(d, tuple(TK.tk_toCB(P, D, t)) if len(TK.tk_toCB(P, D, t)) == 5 else (*TK.tk_toCB(P, D, t)[0], TK.tk_toCB(P, D, t)[1]))
    s3h = math.isqrt(3 * 4 ** (Q - 1)); cd = mk_data(Q, sg3, s3h, F(B2), F(B3), F(b2), F(b3), F(mu(N2, iS)), F(mu(N1, iS)), F(mu(N1, i2)), F(mu(N3, iS)))
    return cd, dict(bc=[cb] + bc, t0=t0, v0=v0, dx=dx, s3h=s3h, P=P, D=D)
