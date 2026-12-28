"""Exact twin of the Lean arithmetic HE4B.TK2V4."""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import tk2mirror_v1 as K
from tk2mirror_v1 import TK2, S, ONE, OP, MAXPROD

K160x100 = 100 * (1 << 160)


def t6_addc(a, zr, zi):
    """t3_addc with the no-carry guard |zr| < 2^76, |zi| < 2^76 (p + q of the diff-rep parts)."""
    t = K.t3_addc(a, zr, zi)
    return TK2(t.re, t.im, t.a0, t.al, t.aq, t.e, t.ok and abs(zr) < K.MAXMAJ and abs(zi) < K.MAXMAJ)


def t6_const(zr, zi):
    return t6_addc(TK2(OP, OP, 0, 0, 0, 0, True), zr, zi)


def t6_var(cr, ci, h, j):
    return t6_addc(TK2(OP + (h << K.OFF[j]), OP, 0, h + 1, 0, 0, True), cr, ci)


def t6_mulr(a, k):
    ak = abs(k)
    re = K.sscal(a.re, k); im = K.sscal(a.im, k)
    ok = a.ok and K.sscalok(a.re, k) and K.sscalok(a.im, k) and (a.maj() * ak < MAXPROD)
    return K.mk3(re, im, ((a.al * ak) >> S) + 8, ((a.aq * ak) >> S) + 20, ((a.e * ak) >> S) + 32, ok)


def t6_mulc(a, zr, zi):
    r1 = K.sscal(a.re, zr); r2 = K.sscal(a.im, zi); i1 = K.sscal(a.re, zi); i2 = K.sscal(a.im, zr)
    az = K.cabs_oct(abs(zr), abs(zi))
    ok = (a.ok and K.sscalok(a.re, zr) and K.sscalok(a.im, zi) and K.sscalok(a.re, zi) and K.sscalok(a.im, zr)
          and r2 <= r1 + OP and OP <= i1 + i2 and (a.maj() * az < MAXPROD))
    return K.mk3(K.nsub(r1 + OP, r2), K.nsub(i1 + i2, OP), ((a.al * az) >> S) + 16, ((a.aq * az) >> S) + 40,
                 ((a.e * az) >> S) + 64, ok)


def t6_recip(u):
    c0r, c0i = u.coef(0)
    if c0r == 0 and c0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False)
    i0r, i0i = K.c_recip(c0r, c0i)
    d = t6_addc(t6_mulc(u, i0r, i0i), -ONE, 0)
    dm = d.maj() + d.e
    d2 = K.t3_mul(d, d)
    P = t6_mulc(K.t3_add(K.t3_sub(t6_const(ONE, 0), d), d2), i0r, i0i)
    ok = P.ok and d.ok and dm < ONE
    if not ok:
        return TK2(P.re, P.im, P.a0, P.al, P.aq, P.e, False)
    ai = K.c_absceil(i0r, i0i)
    dm3 = (dm * dm * dm + (1 << 64) - 1) >> 64
    den = ONE - dm
    rem = (ai * dm3 + den - 1) // den + 2
    return TK2(P.re, P.im, P.a0, P.al, P.aq, P.e + rem, ok)


def t6_pow32(u):
    c0r, c0i = u.coef(0)
    s0r, s0i = K.c_sqrt(c0r, c0i)
    if s0r == 0 and s0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False), (0, 0)
    qr2 = s0r * s0r - s0i * s0i; qi2 = 2 * s0r * s0i
    q2n = qr2 * qr2 + qi2 * qi2
    ivr = (qr2 << (3 * S)) // q2n if qr2 >= 0 else -(((-qr2) << (3 * S)) // q2n)
    ivi = (-qi2 << (3 * S)) // q2n if -qi2 >= 0 else -(((qi2) << (3 * S)) // q2n)
    pr = qr2 * ivr - qi2 * ivi; pi = qr2 * ivi + qi2 * ivr
    dl = K.c_absceil((1 << (3 * S)) - pr, -pi)
    d = t6_addc(t6_mulc(u, ivr, ivi), -ONE, 0)
    qlo = K.isqrt_floor(q2n)
    wid = ((u.maj() + u.e) * dl) // max(qlo, 1) // (1 << S) + 2
    d = TK2(d.re, d.im, d.a0, d.al, d.aq, d.e + wid, d.ok)
    dm = d.maj() + d.e
    d2 = K.t3_mul(d, d)
    inner = K.t3_add(t6_addc(t6_mulr(d, 3 * (ONE >> 1)), ONE, 0), t6_mulr(d2, 3 * (ONE >> 3)))
    s2r, s2i = K.c_mul(s0r, s0i, s0r, s0i)
    s3r, s3i = K.c_mul(s2r, s2i, s0r, s0i)
    V = t6_mulc(inner, s3r, s3i)
    ok = V.ok and d.ok and 2 * dm <= ONE and qlo > 0
    as0 = K.c_absceil(s0r, s0i)
    x3r = qr2 * s0r - qi2 * s0i; x3i = qr2 * s0i + qi2 * s0r          # exact s0^3 * 2^96
    err3 = K.c_absceil(x3r - (s3r << 64), x3i - (s3i << 64))        # |s0^3 - s3| * 2^96 (ceil)
    rem = (31 * (as0 * as0 * as0) * (dm * dm * dm)) // K160x100 + ((err3 * (inner.maj() + inner.e)) >> 96) + 3
    return TK2(V.re, V.im, V.a0, V.al, V.aq, V.e + rem, ok), (s0r, s0i)


def test_phase6(N, D):
    if not (N.ok and D.ok):
        return False
    n0 = N.coef(0); d0 = D.coef(0)
    P0r, P0i = K.c_mul(n0[0], n0[1], d0[0], -d0[1])
    reR = 0; imR = 0
    for j in range(4):
        nr, ni = N.coef(1 + j); dr, di = D.coef(1 + j)
        ar, ai = K.c_mul(nr, ni, d0[0], -d0[1])
        br, bi = K.c_mul(n0[0], n0[1], dr, -di)
        if j < 2:
            reR += K.c_absceil(ar + br, ai - bi) + 4
            imR += K.c_absceil(ar - br, ai + bi) + 4
        else:
            reR += abs(ar + br) + 4
            imR += abs(ai + bi) + 4
    nq = N.aq; dq = D.aq; nl = N.al; dl = D.al
    an0 = K.c_absceil(n0[0], n0[1]); ad0 = K.c_absceil(d0[0], d0[1])
    R = ((an0 * (dq + D.e)) >> S) + (((nq + N.e) * ad0) >> S) + (((nl + nq + N.e) * (dl + dq + D.e)) >> S) + 8
    return (P0r + reR + R < 0) or (P0i - imR - R > 0) or (P0i + imR + R < 0)
