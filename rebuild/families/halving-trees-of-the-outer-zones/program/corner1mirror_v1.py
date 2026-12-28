"""Exact twin of the corner test HE4B.E4CornerV1."""
import sys, math, cmath
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import tk2mirror_v1 as K
import tk6mirror_v1 as K6
import leaf6mirror_v1 as L6

U = K.ONE


def corn_setup(box, tc):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    rho2 = K.isqrt_ceil(H2 * H2 + H3 * H3); rho3 = K.isqrt_ceil(H4 * H4 + H5 * H5)
    x2 = K6.t6_var(C0, 0, H0, 3)
    if tc:
        t = K6.t6_var(C1, 0, H1, 4); x3 = K.t3_add(x2, t)
    else:
        x3 = K6.t6_var(C1, 0, H1, 4); t = K.t3_sub(x3, x2)
    W2 = K6.t6_var(C2, C3, rho2, 1); W3 = K6.t6_var(C4, C5, rho3, 2)
    mx2 = K.t3_neg(x2); mx3 = K.t3_neg(x3); mW2 = K.t3_neg(W2); mW3 = K.t3_neg(W3)
    roots = []; ok = True
    for Lk in (K.t3_mul(K6.t6_addc(mx2, 0, -U), K6.t6_addc(mW2, 0, -U)),
               K.t3_mul(K6.t6_addc(mx3, 0, -U), K6.t6_addc(mW3, 0, -U))):
        iL = K6.t6_recip(Lk)
        z = K6.t6_mulr(iL, -4 * U)
        a, s0 = K6.t6_pow32(z)
        ok = ok and iL.ok and z.ok and a.ok
        roots.append(a)
    one = K6.t6_const(U, 0)
    m3 = K.t3_sub(one, K.t3_mulI(x3)); m2 = K.t3_sub(one, K.t3_mulI(x2))
    d0 = K6.t6_mulr(K.t3_add(K.t3_sub(K.t3_mul(m3, W2), K.t3_mul(m2, W3)), t), U >> 1)
    d2 = K.t3_sub(W3, x3); d3 = K.t3_sub(x2, W2)
    rb, rd = roots
    ok = ok and rb.ok and rd.ok and d0.ok
    return dict(rb=rb, rd=rd, d0=d0, d2=d2, d3=d3, one=one), ok


def s8(v):
    m = v & 127
    return -m if (v & 128) else m


def enc8(x):
    assert -127 <= x <= 127
    return (128 | (-x)) if x < 0 else x


def corn_pqr(F, nb, nd):
    one = F['one']
    P = K.t3_mul(F['d2'], K.comb2_3(F['rd'], nd, one, True))
    Q = K.t3_mul(F['d3'], K.comb2_3(one, False, F['rb'], not nb))
    R = K.t3_mul(F['d0'], K.comb2_3(F['rd'], nd, F['rb'], not nb))
    return P, Q, R


def lin(ta, tb, T):
    """(l(c0) * 2^32 as a signed int, radius (|ta| + |tb|)(al + aq + e))."""
    c0r, c0i = T.coef(0)
    return ta * c0r + tb * c0i, (abs(ta) + abs(tb)) * (T.al + T.aq + T.e)


def corn_pat(P, Q, R, ta, tb, tlo, x2hi):
    if not (P.ok and Q.ok and R.ok):
        return False
    lP, rP = lin(ta, tb, P); lQ, rQ = lin(ta, tb, Q); lR, rR = lin(ta, tb, R)
    if lP - rP < 0 or lQ - rQ < 0:
        return False
    return 2 * x2hi * (lR + rR) < tlo * (lQ - rQ)


THETAS = []
for k in range(256):
    ph = 2 * math.pi * k / 256
    th = (int(round(127 * math.cos(ph))), int(round(127 * math.sin(ph))))
    if th not in THETAS:
        THETAS.append(th)


def corn_find(box, tc):
    """payload (64-bit) or None; also per-pattern status."""
    x2hi, x3hi, tlo, thi, bok = L6.box_q(box, tc)
    if not bok:
        return None, 'box'
    F, ok = corn_setup(box, tc)
    if not ok:
        return None, 'setup'
    pay = 0
    for k in range(4):
        nb = bool(k & 1); nd = bool(k & 2)
        P, Q, R = corn_pqr(F, nb, nd)
        if not (P.ok and Q.ok and R.ok):
            return None, 'pqr%d' % k
        # best theta by float margin, then exact check in that order
        c = []
        for (ta, tb) in THETAS:
            lP, rP = lin(ta, tb, P); lQ, rQ = lin(ta, tb, Q); lR, rR = lin(ta, tb, R)
            m = min(lP - rP, lQ - rQ, tlo * (lQ - rQ) - 2 * x2hi * (lR + rR))
            c.append((m, ta, tb))
        c.sort(reverse=True)
        found = None
        for (m, ta, tb) in c[:8]:
            if corn_pat(P, Q, R, ta, tb, tlo, x2hi):
                found = (ta, tb); break
        if found is None:
            return None, 'pat%d' % k
        pay |= (enc8(found[0]) | (enc8(found[1]) << 8)) << (16 * k)
    return pay, 'ok'


def corn_s(box, tc, s):
    """the Lean cornS decision: (ok, rest)."""
    x2hi, x3hi, tlo, thi, bok = L6.box_q(box, tc)
    F, ok = corn_setup(box, tc)
    res = bok and ok
    if res:
        for k in range(4):
            v = s >> (16 * k)
            ta = s8(v & 255); tb = s8((v >> 8) & 255)
            P, Q, R = corn_pqr(F, bool(k & 1), bool(k & 2))
            if not corn_pat(P, Q, R, ta, tb, tlo, x2hi):
                res = False; break
    return res, s >> 64


if __name__ == '__main__':
    import random, time
    random.seed(5)
    def e4low(x2, x3):
        t = x3 - x2
        if not (27/512 < x2 <= 15 and 49/4096 < t and 10 < x3 < 5 * x2): return False
        if 10 <= x2 and t <= x2 / 36: return False
        if 9 <= x2 and t <= x2 / 40: return False
        return True
    for (hw, hxr) in [(0.01, 0.005), (0.02, 0.01), (0.04, 0.02), (0.08, 0.04)]:
        n = npass = 0; fails = {}
        t0 = time.time()
        while n < 60:
            x2 = random.uniform(2, 15); x3 = random.uniform(10, 75)
            if not e4low(x2, x3): continue
            rho = 0.25
            p = rho * math.sqrt(random.random()) * cmath.exp(2j * math.pi * random.random())
            q = rho * math.sqrt(random.random()) * cmath.exp(2j * math.pi * random.random())
            n += 1
            box = L6.box_of(x2, x3, hxr * x2, hxr * x3, 1j + p, hw, 1j + q, hw, False)
            pay, st = corn_find(box, False)
            if pay is not None:
                okL, rest = corn_s(box, False, pay)
                assert okL, 'mirror decision mismatch'
                npass += 1
            else:
                fails[st] = fails.get(st, 0) + 1
        print('hw %.3f hx/x %.3f pass %d/%d fails %s (%.1fs)' % (hw, hxr, npass, n, fails, time.time() - t0))
        sys.stdout.flush()
