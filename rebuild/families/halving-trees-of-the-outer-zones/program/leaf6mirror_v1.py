"""Exact twin of the main test HE4B.E4LeafV6: for each choice of signs it finds the number of the condition that closes the box."""
import sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import tk2mirror_v1 as K
import tk6mirror_v1 as K6

U = K.ONE
U3 = U ** 3
U8 = U ** 8


def leaf_setup6(box, tc):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    rho2 = K.isqrt_ceil(H2 * H2 + H3 * H3); rho3 = K.isqrt_ceil(H4 * H4 + H5 * H5)
    x2 = K6.t6_var(C0, 0, H0, 3)
    if tc:
        t = K6.t6_var(C1, 0, H1, 4)
        x3 = K.t3_add(x2, t)
        x23 = K.t3_neg(t)
    else:
        x3 = K6.t6_var(C1, 0, H1, 4)
        t = K.t3_sub(x3, x2)
        x23 = K.t3_sub(x2, x3)
    W2 = K6.t6_var(C2, C3, rho2, 1); W3 = K6.t6_var(C4, C5, rho3, 2)
    mx2 = K.t3_neg(x2); mx3 = K.t3_neg(x3); mW2 = K.t3_neg(W2); mW3 = K.t3_neg(W3)
    L = [K.t3_mul(K6.t6_addc(mx2, 0, U), K6.t6_addc(mW2, 0, U)),
         K.t3_mul(K6.t6_addc(mx2, 0, -U), K6.t6_addc(mW2, 0, -U)),
         K.t3_mul(K6.t6_addc(mx3, 0, U), K6.t6_addc(mW3, 0, U)),
         K.t3_mul(K6.t6_addc(mx3, 0, -U), K6.t6_addc(mW3, 0, -U)),
         K.t3_mul(x23, K.t3_sub(W2, W3))]
    ok = True; roots = []
    for Lk in L:
        iL = K6.t6_recip(Lk)
        z = K6.t6_mulr(iL, -4 * U)
        a, s0 = K6.t6_pow32(z)
        ok = ok and iL.ok and z.ok and a.ok
        roots.append(a)
    one = K6.t6_const(U, 0)
    ix3 = K.t3_mulI(x3); ix2 = K.t3_mulI(x2)
    p3 = K.t3_add(one, ix3); p2 = K.t3_add(one, ix2); m3 = K.t3_sub(one, ix3); m2 = K.t3_sub(one, ix2)
    half = U >> 1
    d1 = K6.t6_mulr(K.t3_add(K.t3_sub(K.t3_mul(p3, W2), K.t3_mul(p2, W3)), t), half)
    d0 = K6.t6_mulr(K.t3_add(K.t3_sub(K.t3_mul(m3, W2), K.t3_mul(m2, W3)), t), half)
    d2 = K.t3_sub(W3, x3); d3 = K.t3_sub(x2, W2)
    ok = ok and all(q.ok for q in roots) and d0.ok and d1.ok
    return dict(roots=roots, d0=d0, d1=d1, d2=d2, d3=d3, one=one), ok


def box_q(box, tc):
    """(x2hi, x3hi, tlo, thi, ok) at scale U."""
    (C0, H0), (C1, H1) = box[0], box[1]
    x2hi = C0 + H0
    if tc:
        tlo = C1 - H1; thi = C1 + H1; x3hi = (C0 + H0) + (C1 + H1)
    else:
        tlo = (C1 - H1) - (C0 + H0); thi = (C1 + H1) - (C0 - H0); x3hi = C1 + H1
    ok = x2hi >= 0 and x3hi >= 0 and tlo >= 0 and thi >= 0
    return x2hi, x3hi, tlo, thi, ok


def w_hi(C, D, HC, HD):
    a = abs(C) + HC; b = abs(D) + HD
    return K.isqrt_ceil(a * a + b * b)


def tk_lo(T):
    c0r, c0i = T.coef(0)
    v = K.c_absfloor(c0r, c0i) - (T.al + T.aq + T.e)
    return v if v > 0 else 0


def tk_hi(T):
    c0r, c0i = T.coef(0)
    return K.c_absceil(c0r, c0i) + (T.al + T.aq + T.e)


def cap_mass(N, D):
    nl = tk_lo(N); nh = tk_hi(N); dl = tk_lo(D); dh = tk_hi(D)
    if not (N.ok and D.ok and dl > 0):
        return (0, 0, False)
    return ((nl * U) // dh, (nh * U + dl - 1) // dl, True)


def cap_y(N, D):
    nh = tk_hi(N); dl = tk_lo(D)
    if not (N.ok and D.ok and dl > 0):
        return (0, False)
    return ((nh * U + dl - 1) // dl, True)


def cap_final(m2, m3, y, x2hi, x3hi, tlo, thi, w2hi, w3hi):
    if not (m2[2] and m3[2] and y[1]):
        return False
    g = (2 * (2 * U + m2[1] + m3[1]) * U3 + m2[1] * max(0, 2 * x2hi * U - m3[0] * tlo) * w2hi
         + m3[1] * (2 * x3hi * U + m2[1] * thi) * w3hi)
    n = U * U + 2 * m2[0] * U + 2 * m3[0] * U + m2[0] * m3[0]
    return y[0] * y[0] * g * g * g <= 64 * n * n * n * U8


class Cap:
    """lazy tables: masses keyed (nb, nc, ne), |y| keyed (na, nd, ne)."""

    def __init__(s, F, P, box, tc):
        s.F = F; s.P = P; s.ms = {}; s.ys = {}; s.AD = None
        s.x2hi, s.x3hi, s.tlo, s.thi, _ = box_q(box, tc)
        s.w2hi = w_hi(box[2][0], box[3][0], box[2][1], box[3][1])
        s.w3hi = w_hi(box[4][0], box[5][0], box[4][1], box[5][1])

    def mass(s, nb, nc, ne):
        k = (nb, nc, ne)
        if k not in s.ms:
            P = s.P
            NA = K.comb2_3(P['C0d2'], nc, P['d2'], True); DA = K.comb2_3(P['E0d0'], ne, P['B0d0'], not nb)
            NC = K.comb2_3(P['B0d3'], nb, P['d3'], True); DC = K.comb2_3(P['E0d1'], ne, P['C0d1'], not nc)
            s.ms[k] = (cap_mass(NA, DA), cap_mass(NC, DC))
        return s.ms[k]

    def yv(s, na, nd, ne):
        k = (na, nd, ne)
        if k not in s.ys:
            A0, B0, C0, D0, E0 = s.F['roots']
            if s.AD is None:
                s.AD = K.t3_mul(A0, D0)
            YN = K.comb2_3(E0, ne, s.AD, not (na ^ nd))
            YD = K.combn_3([(s.F['one'], False), (E0, ne), (A0, not na), (D0, not nd)])
            s.ys[k] = cap_y(YN, YD)
        return s.ys[k]

    def test(s, mask):
        na, nb, nc, nd, ne = [(mask >> i) & 1 == 1 for i in range(5)]
        m2, m3 = s.mass(nb, nc, ne)
        return cap_final(m2, m3, s.yv(na, nd, ne), s.x2hi, s.x3hi, s.tlo, s.thi, s.w2hi, s.w3hi)


def leaf_test6(P, cap, box, tc, mask, code):
    if code == 8:
        return cap.test(mask)
    if code > 8:
        return False
    x2hi, x3hi, tlo, thi, _ = box_q(box, tc)
    N, D = K.leaf_forms4(P, mask, code)
    if code <= 3:
        return K6.test_phase6(N, D)
    if code <= 5:
        return K.test_scope(N, D, tlo, x2hi)
    return K.test_identity(N)


def leaf_status6(box, tc, codes=range(9)):
    """v5 leaf: (setup_ok, per-mask passing codes)."""
    if not box_q(box, tc)[4]:
        return False, None
    F, ok = leaf_setup6(box, tc)
    if not ok:
        return False, None
    P = K.leaf_shared(F)
    cap = Cap(F, P, box, tc)
    return True, [[c for c in codes if leaf_test6(P, cap, box, tc, m, c)] for m in range(32)]


def leaf_yf6(box, tc, pay):
    """the Lean leafYF5 decision (for tests)."""
    if not box_q(box, tc)[4]:
        return False
    F, ok = leaf_setup6(box, tc)
    if not ok:
        return False
    P = K.leaf_shared(F)
    cap = Cap(F, P, box, tc)
    return all(leaf_test6(P, cap, box, tc, m, (pay >> (4 * m)) & 15) for m in range(32))


def box_of(x2, x3, hx2, hx3, W2, hW2, W3, hW3, tc=False):
    f = lambda v: int(round(v * U))
    c1 = (x3 - x2) if tc else x3
    return [(f(x2), f(hx2)), (f(c1), f(hx3)), (f(W2.real), f(hW2)), (f(W2.imag), f(hW2)),
            (f(W3.real), f(hW3)), (f(W3.imag), f(hW3))]


if __name__ == '__main__':
    pts = [(6.5, 16.25, 3.8063, -0.4836), (5.0, 12.0, None, None)]
    import time
    for (x2, x3, w2, w3) in pts[:1]:
        for h in (0.25, 0.125, 0.0625, 0.03125):
            for hw in (0.125, 0.0625, 0.03125):
                for tc in (False, True):
                    box = box_of(x2, x3, h, h, complex(w2, 0), hw, complex(w3, 0), hw, tc)
                    t0 = time.time()
                    ok, st = leaf_status6(box, tc)
                    dt = time.time() - t0
                    if not ok:
                        print('h %.4f hw %.4f tc %d setup FAIL' % (h, hw, tc)); continue
                    nk = sum(1 for x in st if x)
                    ncap = sum(1 for x in st if 8 in x)
                    nonly = sum(1 for x in st if x == [8])
                    print('h %.4f hw %.4f tc %d killed %2d/32 cap-pass %2d cap-only %2d  (%.2fs)' % (h, hw, tc, nk, ncap, nonly, dt))
