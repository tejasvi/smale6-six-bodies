"""Exact twin of the Lean arithmetic HE4B.TK2 (second-order Taylor models in four variables with integer coefficients, scale 2^32)."""
import math

S = 32
ONE = 1 << S
G = 160
X = 1 << G
O = 1 << 77
MON = [(0, 0, 0, 0)]
for i in range(4):
    _e = [0, 0, 0, 0]; _e[i] = 1; MON.append(tuple(_e))
for i in range(4):
    for j in range(i, 4):
        _e = [0, 0, 0, 0]; _e[i] += 1; _e[j] += 1; MON.append(tuple(_e))
POS = [sum(a * b for a, b in zip(m, (1, 5, 25, 125))) for m in MON]
OFF = [G * p for p in POS]
LIN = [1, 2, 3, 4]
QUAD = list(range(5, 15))
ONES = sum(1 << o for o in OFF)
OP = O * ONES
PPOS = sorted(set(a + b for a in POS for b in POS))
BIGP = 1 << 158
BIG = sum(BIGP << (G * p) for p in PPOS)
MASK2 = sum((X - 1) << o for o in OFF)
LOWS = sum((ONE - 1) << o for o in OFF)
CSH = (BIGP >> S) - O
CPACK = sum(CSH << o for o in OFF)
O2ONES2 = O * O * ONES * ONES
BIG1 = sum(BIGP << o for o in OFF)          # positivity offset for scalar products (kept positions only)
MAXMAJ = 1 << 76                             # validity: sum |coef| (scaled) below 2^76
MAXPROD = 1 << 108                           # product guard: maj_a * maj_b below 2^108 (scale 2^64)


def isqrt_floor(n):
    return math.isqrt(n) if n > 0 else 0


def isqrt_ceil(n):
    r = math.isqrt(n) if n > 0 else 0
    return r if r * r >= n else r + 1


def dg(n, off):
    return (n >> off) & (X - 1)


def k2abs(n, off):
    d = dg(n, off)
    return max(d - O, 0) + max(O - d, 0)


class TK2:
    __slots__ = ('re', 'im', 'a0', 'al', 'aq', 'e', 'ok')

    def __init__(s, re, im, a0, al, aq, e, ok):
        s.re = re; s.im = im; s.a0 = a0; s.al = al; s.aq = aq; s.e = e; s.ok = ok

    def maj(s):
        return s.a0 + s.al + s.aq

    def coef(s, k):
        """signed scaled (re, im) of coefficient k."""
        return dg(s.re, OFF[k]) - O, dg(s.im, OFF[k]) - O


OCT = 1779033704   # ceil((sqrt 2 - 1) * 2^32): |z| <= max(|re|,|im|) + (sqrt2 - 1) min(|re|,|im|)


def cabs_oct(x, y):
    """octagon upper bound of |x + i y| for x, y >= 0 (scaled), <= 1.0824 |z|."""
    mx = x if x >= y else y; mn = y if x >= y else x
    return mx + ((mn * OCT) >> S) + 1


def groups(re, im):
    a0 = cabs_oct(k2abs(re, 0), k2abs(im, 0))
    al = sum(cabs_oct(k2abs(re, OFF[k]), k2abs(im, OFF[k])) for k in LIN)
    aq = sum(cabs_oct(k2abs(re, OFF[k]), k2abs(im, OFF[k])) for k in QUAD)
    return a0, al, aq


def mk(re, im, e, ok):
    a0, al, aq = groups(re, im)
    return TK2(re, im, a0, al, aq, e, ok and (a0 + al + aq < MAXMAJ))


def tk2_fromcoefs(cre, cim, e=0):
    """pack signed scaled coefficient lists (length 15)."""
    re = sum((c + O) << o for c, o in zip(cre, OFF)); im = sum((c + O) << o for c, o in zip(cim, OFF))
    return mk(re, im, e, True)


def tk2_const(zr, zi):
    return tk2_addc(TK2(OP, OP, 0, 0, 0, 0, True), zr, zi)


def tk2_var(cr, ci, h, j):
    """centre (cr, ci) + h * u_j (h real scaled, j = 1..4)."""
    return tk2_addc(TK2(OP + (h << OFF[j]), OP, 0, 0, 0, 0, True), cr, ci)


def k2fin(raw):
    t = raw & MASK2
    return max(((t - (t & LOWS)) >> S) - CPACK, 0)


def k2finok(raw):
    t = raw & MASK2
    return CPACK <= ((t - (t & LOWS)) >> S)


def tk2_mul(a, b):
    rr = a.re * b.re; ii = a.im * b.im; ri = a.re * b.im; ir = a.im * b.re
    ro = a.re * ONES; io = a.im * ONES; orr = ONES * b.re; oi = ONES * b.im
    reRaw = (rr + BIG + O * (io + oi)) - (ii + O * (ro + orr))
    imRaw = (ri + ir + BIG + 2 * O2ONES2) - O * (ro + oi + io + orr)
    ma = a.maj(); mb = b.maj()
    ok = a.ok and b.ok and (ma * mb < MAXPROD) and reRaw >= 0 and imRaw >= 0
    reRaw = max(reRaw, 0); imRaw = max(imRaw, 0)
    ok = ok and k2finok(reRaw) and k2finok(imRaw)
    re = k2fin(reRaw); im = k2fin(imRaw)
    over = ((a.al * b.aq) >> S) + ((a.aq * b.al) >> S) + ((a.aq * b.aq) >> S) + 3
    prop = ((a.e * (mb + b.e)) >> S) + ((ma * b.e) >> S) + 2
    return mk(re, im, over + prop + 30, ok)


def nsub(x, y):
    return max(x - y, 0)


def tk2_add(a, b):
    return mk(nsub(a.re + b.re, OP), nsub(a.im + b.im, OP), a.e + b.e,
              a.ok and b.ok and OP <= a.re + b.re and OP <= a.im + b.im)


def tk2_sub(a, b):
    return mk(nsub(a.re + OP, b.re), nsub(a.im + OP, b.im), a.e + b.e,
              a.ok and b.ok and b.re <= a.re + OP and b.im <= a.im + OP)


def tk2_neg(a):
    return mk(nsub(2 * OP, a.re), nsub(2 * OP, a.im), a.e, a.ok and a.re <= 2 * OP and a.im <= 2 * OP)


def tk2_mulI(a):
    return mk(nsub(2 * OP, a.im), a.re, a.e, a.ok and a.im <= 2 * OP)


def tk2_addc(a, zr, zi):
    """signed constant (zr, zi): Lean twin uses diff-rep parts (max(z,0), max(-z,0))."""
    zrp, zrq = max(zr, 0), max(-zr, 0); zip_, ziq = max(zi, 0), max(-zi, 0)
    return mk(nsub(a.re + zrp, zrq), nsub(a.im + zip_, ziq), a.e,
              a.ok and zrq <= a.re + zrp and ziq <= a.im + zip_)


def scal(n, k):
    """packed n (offset digits at the 15 positions) times |k| / 2^32 -> offset digits floor(c |k| / 2^32) + O."""
    raw = nsub(n * k + BIG1, k * OP)
    t = raw & MASK2
    return nsub((t - (t & LOWS)) >> S, CPACK)


def scalok(n, k):
    raw = nsub(n * k + BIG1, k * OP)
    t = raw & MASK2
    return k * OP <= n * k + BIG1 and CPACK <= ((t - (t & LOWS)) >> S)


def tk2_mulr(a, k):
    """times a real scaled scalar k (signed)."""
    ak = abs(k)
    re = sscal(a.re, k); im = sscal(a.im, k)
    ok = a.ok and sscalok(a.re, k) and sscalok(a.im, k) and (a.maj() * ak < MAXPROD)
    return mk(re, im, ((a.e * ak) >> S) + 1 + 15, ok)


def sscal(n, k):
    """signed scalar product of a packed offset number: floor(c |k| / 2^32) + O per digit, negated if k < 0."""
    r = scal(n, abs(k))
    return nsub(2 * OP, r) if k < 0 else r


def sscalok(n, k):
    if k >= 0:
        return scalok(n, k)
    return scalok(n, -k) and scal(n, -k) <= 2 * OP


def tk2_mulc(a, zr, zi):
    """times a complex scaled constant z = (zr, zi): re' = re zr - im zi, im' = re zi + im zr (4 scalar products);
    remainder e |z| with the octagon bound of |z| (not |zr| + |zi|), plus rounding (2 units per part per coefficient)."""
    r1 = sscal(a.re, zr); r2 = sscal(a.im, zi); i1 = sscal(a.re, zi); i2 = sscal(a.im, zr)
    re = nsub(r1 + OP, r2)
    im = nsub(i1 + i2, OP)
    az = cabs_oct(abs(zr), abs(zi))
    ok = (a.ok and sscalok(a.re, zr) and sscalok(a.im, zi) and sscalok(a.re, zi) and sscalok(a.im, zr)
          and r2 <= r1 + OP and OP <= i1 + i2 and (a.maj() * az < MAXPROD))
    return mk(re, im, ((a.e * az) >> S) + 1 + 60, ok)


def c_recip(xr, xi):
    """fixed-point complex reciprocal conj(z) / |z|^2 (floor per part, sign-symmetric)."""
    n = xr * xr + xi * xi
    def fd(v):
        return (v << (2 * S)) // n if v >= 0 else -(((-v) << (2 * S)) // n)
    return fd(xr), fd(-xi)


def c_mul(ar, ai, br, bi):
    def sh(v):
        return v >> S if v >= 0 else -((-v) >> S)
    return sh(ar * br - ai * bi), sh(ar * bi + ai * br)


def c_absfloor(zr, zi):
    return isqrt_floor(zr * zr + zi * zi)


def c_absceil(zr, zi):
    return isqrt_ceil(zr * zr + zi * zi)


def c_sqrt(zr, zi):
    """principal complex square root (scaled), deterministic integer rule (no accuracy claim needed)."""
    r = c_absfloor(zr, zi)
    p = isqrt_floor(max(r + zr, 0) << (S - 1))
    q = isqrt_floor(max(r - zr, 0) << (S - 1))
    return (p, q) if zi >= 0 else (p, -q)


def tk2_recip(u):
    """1/u = inv0 / (1 + d) with d = u inv0 - 1 (exact semantics of the computed TM), series 1 - d + d^2, remainder
    |inv0| dm^3 / (1 - dm), dm = maj(d) + e(d) < 1."""
    c0r, c0i = u.coef(0)
    if c0r == 0 and c0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False)
    i0r, i0i = c_recip(c0r, c0i)
    d = tk2_addc(tk2_mulc(u, i0r, i0i), -ONE, 0)
    dm = d.maj() + d.e
    d2 = tk2_mul(d, d)
    P = tk2_mulc(tk2_add(tk2_sub(tk2_const(ONE, 0), d), d2), i0r, i0i)
    ok = P.ok and d.ok and dm < ONE
    ai = c_absceil(i0r, i0i)
    rem = ((ai * ((dm * dm * dm) >> (2 * S))) // max(ONE - dm, 1)) + 2 if ok else 0
    return TK2(P.re, P.im, P.a0, P.al, P.aq, P.e + rem, ok)


def tk2_sqrt(u):
    """sqrt(u) = +- s0 sqrt(1 + d), d = u / s0^2 - 1.  The TM of d is u * iv - 1 (iv = rounded 1/s0^2) widened by
    maj(u) |1/s0^2 - iv|; series 1 + d/2 - d^2/8, remainder 0.111 |d|^3 (|d| <= 1/2), times |s0|."""
    c0r, c0i = u.coef(0)
    s0r, s0i = c_sqrt(c0r, c0i)
    if s0r == 0 and s0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False), (0, 0)
    # exact s0^2 at scale 2^64 and the rounded reciprocal iv of s0^2 / 2^32
    qr2 = s0r * s0r - s0i * s0i; qi2 = 2 * s0r * s0i            # s0^2 * 2^64
    q2n = qr2 * qr2 + qi2 * qi2                                   # |s0^2|^2 * 2^128
    ivr = (qr2 << (3 * S)) // q2n if qr2 >= 0 else -(((-qr2) << (3 * S)) // q2n)
    ivi = (-qi2 << (3 * S)) // q2n if -qi2 >= 0 else -(((qi2) << (3 * S)) // q2n)
    # delta = |1 - s0^2 iv| (exact rational, numerator at scale 2^96)
    pr = qr2 * ivr - qi2 * ivi; pi = qr2 * ivi + qi2 * ivr        # s0^2 * iv * 2^96
    dl = c_absceil((1 << (3 * S)) - pr, -pi)                      # delta * 2^96 (rounded up)
    d = tk2_addc(tk2_mulc(u, ivr, ivi), -ONE, 0)
    # widen: |d_true - d_comp| = |u| |1/s0^2 - iv| <= maj(u) * delta / |s0^2|; |s0^2| >= |q|_lo
    qlo = isqrt_floor(q2n)                                        # |s0^2| * 2^64 (floor)
    wid = ((u.maj() + u.e) * dl) // max(qlo, 1) // (1 << S) + 1   # scale 2^32
    d = TK2(d.re, d.im, d.a0, d.al, d.aq, d.e + wid, d.ok)
    dm = d.maj() + d.e
    d2 = tk2_mul(d, d)
    inner = tk2_add(tk2_addc(tk2_mulr(d, ONE >> 1), ONE, 0), tk2_mulr(d2, -(ONE >> 3)))
    V = tk2_mulc(inner, s0r, s0i)
    ok = V.ok and d.ok and 2 * dm <= ONE
    a0 = c_absceil(s0r, s0i)
    rem = ((a0 * ((111 * ((dm * dm * dm) >> (2 * S))) // 1000)) >> S) + 2 if ok else 0
    return TK2(V.re, V.im, V.a0, V.al, V.aq, V.e + rem, ok), (s0r, s0i)


def tk2_cube(v):
    return tk2_mul(tk2_mul(v, v), v)


# ---------------- tests ----------------

def test_identity(F):
    """0 not in F: |c0| > al + aq + e (|c0| rounded down)."""
    c0r, c0i = F.coef(0)
    return F.ok and c_absfloor(c0r, c0i) > F.al + F.aq + F.e


def test_phase(N, D):
    """P = N conj(D) not in [0, inf).  Linear part exact (u1, u2 complex disc: Re range |a + conj b|, Im range |a - conj b|;
    u3, u4 real: Re |Re(a + b)|, Im |Im(a + b)|), the rest by majorants.  All in scale 2^32."""
    if not (N.ok and D.ok):
        return False
    n0 = N.coef(0); d0 = D.coef(0)
    P0r, P0i = c_mul(n0[0], n0[1], d0[0], -d0[1])
    reR = 0; imR = 0
    for j in range(4):
        nr, ni = N.coef(1 + j); dr, di = D.coef(1 + j)
        ar, ai = c_mul(nr, ni, d0[0], -d0[1])          # a = N_j conj(d0)
        br, bi = c_mul(n0[0], n0[1], dr, -di)          # b = n0 conj(D_j)
        if j < 2:
            reR += c_absceil(ar + br, ai - bi) + 1     # |a + conj b|
            imR += c_absceil(ar - br, ai + bi) + 1     # |a - conj b|
        else:
            reR += abs(ar + br) + 1
            imR += abs(ai + bi) + 1
    nq = N.aq; dq = D.aq; nl = N.al; dl = D.al
    an0 = c_absceil(n0[0], n0[1]); ad0 = c_absceil(d0[0], d0[1])
    R = ((an0 * (dq + D.e)) >> S) + (((nq + N.e) * ad0) >> S) + (((nl + nq + N.e) * (dl + dq + D.e)) >> S) + 4
    return (P0r + reR + R < 0) or (P0i - imR - R > 0) or (P0i + imR + R < 0)


def test_scope(N, D, tlo, x2hi):
    """|N| t >= 2 x2 |D| on the box (scaled): N_lo * tlo >= 2 * x2hi * D_hi, N_lo > 0."""
    if not (N.ok and D.ok):
        return False
    n0 = N.coef(0); d0 = D.coef(0)
    nlo = c_absfloor(*n0) - N.al - N.aq - N.e
    dhi = c_absceil(*d0) + D.al + D.aq + D.e
    return nlo > 0 and nlo * tlo >= 2 * x2hi * dhi


# ---------------- E4-low YF leaf ----------------

def leaf_setup(box):
    """box: list of 6 (C, H) integer pairs (scale 2^32).  Returns dict of TK2 quantities, ok flag, s0 references."""
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    rho2 = isqrt_ceil(H2 * H2 + H3 * H3); rho3 = isqrt_ceil(H4 * H4 + H5 * H5)
    x2 = tk2_var(C0, 0, H0, 3); x3 = tk2_var(C1, 0, H1, 4)
    W2 = tk2_var(C2, C3, rho2, 1); W3 = tk2_var(C4, C5, rho3, 2)
    t = tk2_sub(x3, x2)
    mx2 = tk2_neg(x2); mx3 = tk2_neg(x3); mW2 = tk2_neg(W2); mW3 = tk2_neg(W3)
    L = [tk2_mul(tk2_addc(mx2, 0, ONE), tk2_addc(mW2, 0, ONE)),
         tk2_mul(tk2_addc(mx2, 0, -ONE), tk2_addc(mW2, 0, -ONE)),
         tk2_mul(tk2_addc(mx3, 0, ONE), tk2_addc(mW3, 0, ONE)),
         tk2_mul(tk2_addc(mx3, 0, -ONE), tk2_addc(mW3, 0, -ONE)),
         tk2_mul(tk2_sub(x2, x3), tk2_sub(W2, W3))]
    ok = True; roots = []; refs = []
    for Lk in L:
        iL = tk2_recip(Lk)
        z = tk2_mulr(iL, -4 * ONE)
        v, s0 = tk2_sqrt(z)
        ok = ok and iL.ok and z.ok and v.ok
        roots.append(tk2_cube(v)); refs.append(s0)
    one = tk2_const(ONE, 0)
    ix3 = tk2_mulI(x3); ix2 = tk2_mulI(x2)
    p3 = tk2_add(one, ix3); p2 = tk2_add(one, ix2); m3 = tk2_sub(one, ix3); m2 = tk2_sub(one, ix2)
    half = ONE >> 1
    d1 = tk2_mulr(tk2_add(tk2_sub(tk2_mul(p3, W2), tk2_mul(p2, W3)), t), half)
    d0 = tk2_mulr(tk2_add(tk2_sub(tk2_mul(m3, W2), tk2_mul(m2, W3)), t), half)
    d2 = tk2_sub(W3, x3); d3 = tk2_sub(x2, W2)
    ok = ok and all(q.ok for q in roots) and d0.ok and d1.ok
    return dict(roots=roots, d0=d0, d1=d1, d2=d2, d3=d3, one=one), ok, refs


def leaf_forms(F, mask, code):
    """the Taylor models a test needs for one mask and one code."""
    sa, sb, sc, sd, se = [(mask >> i) & 1 for i in range(5)]
    A0, B0, C0_, D0_, E0 = F['roots']
    a = tk2_neg(A0) if sa else A0; b = tk2_neg(B0) if sb else B0; c = tk2_neg(C0_) if sc else C0_
    d = tk2_neg(D0_) if sd else D0_; e = tk2_neg(E0) if se else E0
    one = F['one']; d0 = F['d0']; d1 = F['d1']; d2 = F['d2']; d3 = F['d3']
    if code in (0, 1, 2, 3, 4, 5):
        if code == 0:
            return tk2_neg(tk2_mul(tk2_sub(one, c), d2)), tk2_mul(tk2_sub(e, b), d0)
        if code == 1:
            return tk2_neg(tk2_mul(tk2_sub(one, d), d2)), tk2_mul(tk2_sub(e, a), d1)
        if code in (2, 4):
            return tk2_neg(tk2_mul(tk2_sub(one, b), d3)), tk2_mul(tk2_sub(e, c), d1)
        return tk2_neg(tk2_mul(tk2_sub(one, a), d3)), tk2_mul(tk2_sub(e, d), d0)
    if code == 6:
        return tk2_sub(tk2_mul(tk2_mul(tk2_sub(one, a), tk2_sub(e, c)), d1), tk2_mul(tk2_mul(tk2_sub(one, b), tk2_sub(e, d)), d0)), None
    return tk2_sub(tk2_mul(tk2_mul(tk2_sub(one, c), tk2_sub(e, a)), d1), tk2_mul(tk2_mul(tk2_sub(one, d), tk2_sub(e, b)), d0)), None


def leaf_test(F, box, mask, code):
    (C0, H0), (C1, H1) = box[0], box[1]
    tlo = (C1 - H1) - (C0 + H0); x2hi = C0 + H0
    N, D = leaf_forms(F, mask, code)
    if code <= 3:
        return test_phase(N, D)
    if code <= 5:
        return test_scope(N, D, tlo, x2hi)
    return test_identity(N)


def leaf_yf(box, codes=range(8)):
    """per mask, the list of passing codes (exact).  Lean twin leafYF also requires tlo >= 0 and x2hi >= 0."""
    (C0, H0), (C1, H1) = box[0], box[1]
    if (C1 - H1) - (C0 + H0) < 0 or C0 + H0 < 0:
        return None
    F, ok, refs = leaf_setup(box)
    if not ok:
        return None
    out = []
    for mask in range(32):
        out.append([c for c in codes if leaf_test(F, box, mask, c)])
    return out


def to_box(x2, x3, x2w, x3w, W2c, W2h, W3c, W3h):
    """float box -> integer (C, H) pairs."""
    f = lambda v: int(round(v * ONE))
    return [(f(x2), f(x2w / 2)), (f(x3), f(x3w / 2)), (f(W2c.real), f(W2h)), (f(W2c.imag), f(W2h)),
            (f(W3c.real), f(W3h)), (f(W3c.imag), f(W3h))]


if __name__ == '__main__':
    import sys
    # test box of the enclosure study
    box = to_box(8.0, 12.0, 0.5, 0.5, 0.625 + 0.625j, 0.125, 2.125 - 0.875j, 0.125)
    r = leaf_yf(box)
    if r is None:
        print('setup not ok')
    else:
        print('masks killed:', sum(1 for x in r if x), 'of 32; codes per mask:', r)


# ---------------- leaf v2: shared sign-free products (Lean twin HE4B.E4LeafV2) ----------------

def sgn_t(t, neg):
    return tk2_neg(t) if neg else t


def comb2(P, nP, Q, nQ):
    """(+-P) + (+-Q): first term negated iff nP, second subtracted iff nQ."""
    a = sgn_t(P, nP)
    return tk2_sub(a, Q) if nQ else tk2_add(a, Q)


def combn(terms):
    """terms: list of (TK2, negate?) -> sum; first term negated iff its flag, later ones subtracted iff flagged."""
    acc = sgn_t(terms[0][0], terms[0][1])
    for P, n in terms[1:]:
        acc = tk2_sub(acc, P) if n else tk2_add(acc, P)
    return acc


def leaf_shared(F):
    A0, B0, C0, D0, E0 = F['roots']; d0 = F['d0']; d1 = F['d1']; d2 = F['d2']; d3 = F['d3']
    P = {}
    P['C0d2'] = tk2_mul(C0, d2); P['E0d0'] = tk2_mul(E0, d0); P['B0d0'] = tk2_mul(B0, d0); P['D0d2'] = tk2_mul(D0, d2)
    P['E0d1'] = tk2_mul(E0, d1); P['A0d1'] = tk2_mul(A0, d1); P['B0d3'] = tk2_mul(B0, d3); P['C0d1'] = tk2_mul(C0, d1)
    P['A0d3'] = tk2_mul(A0, d3); P['D0d0'] = tk2_mul(D0, d0)
    P['AE'] = tk2_mul(A0, E0); P['AC'] = tk2_mul(A0, C0); P['BE'] = tk2_mul(B0, E0); P['BD'] = tk2_mul(B0, D0)
    P['CE'] = tk2_mul(C0, E0); P['DE'] = tk2_mul(D0, E0)
    P['AEd1'] = tk2_mul(P['AE'], d1); P['ACd1'] = tk2_mul(P['AC'], d1); P['BEd0'] = tk2_mul(P['BE'], d0)
    P['BDd0'] = tk2_mul(P['BD'], d0); P['CEd1'] = tk2_mul(P['CE'], d1); P['DEd0'] = tk2_mul(P['DE'], d0)
    P['d2'] = d2; P['d3'] = d3
    return P


def leaf_forms2(P, mask, code):
    """(N, D) or (F, None) from the shared products; mask bit = 1 means the root is negated."""
    na, nb, nc, nd, ne = [(mask >> i) & 1 == 1 for i in range(5)]
    if code in (0,):
        return comb2(P['C0d2'], nc, P['d2'], True), comb2(P['E0d0'], ne, P['B0d0'], not nb)
    if code == 1:
        return comb2(P['D0d2'], nd, P['d2'], True), comb2(P['E0d1'], ne, P['A0d1'], not na)
    if code in (2, 4):
        return comb2(P['B0d3'], nb, P['d3'], True), comb2(P['E0d1'], ne, P['C0d1'], not nc)
    if code in (3, 5):
        return comb2(P['A0d3'], na, P['d3'], True), comb2(P['E0d0'], ne, P['D0d0'], not nd)
    if code == 6:
        # I1 = se E0d1 - sc C0d1 - sa se AEd1 + sa sc ACd1 - se E0d0 + sd D0d0 + sb se BEd0 - sb sd BDd0
        return combn([(P['E0d1'], ne), (P['C0d1'], not nc), (P['AEd1'], not (na ^ ne)), (P['ACd1'], na ^ nc),
                      (P['E0d0'], not ne), (P['D0d0'], nd), (P['BEd0'], nb ^ ne), (P['BDd0'], not (nb ^ nd))]), None
    # I2 = se E0d1 - sa A0d1 - sc se CEd1 + sc sa ACd1 - se E0d0 + sb B0d0 + sd se DEd0 - sd sb BDd0
    return combn([(P['E0d1'], ne), (P['A0d1'], not na), (P['CEd1'], not (nc ^ ne)), (P['ACd1'], nc ^ na),
                  (P['E0d0'], not ne), (P['B0d0'], nb), (P['DEd0'], nd ^ ne), (P['BDd0'], not (nd ^ nb))]), None


def leaf_test2(P, box, mask, code):
    (C0, H0), (C1, H1) = box[0], box[1]
    tlo = (C1 - H1) - (C0 + H0); x2hi = C0 + H0
    N, D = leaf_forms2(P, mask, code)
    if code <= 3:
        return test_phase(N, D)
    if code <= 5:
        return test_scope(N, D, tlo, x2hi)
    return test_identity(N)


def leaf_status(box, codes=range(8)):
    """(setup_ok, per-mask passing codes) with the v2 (shared-product) forms; setup_ok False -> split."""
    (C0, H0), (C1, H1) = box[0], box[1]
    if (C1 - H1) - (C0 + H0) < 0 or C0 + H0 < 0:
        return False, None
    F, ok, refs = leaf_setup(box)
    if not ok:
        return False, None
    P = leaf_shared(F)
    return True, [[c for c in codes if leaf_test2(P, box, m, c)] for m in range(32)]


def leaf_yf2(box, codes=range(8)):
    ok, r = leaf_status(box, codes)
    return r if ok else None


# ---------------- v3 arithmetic: propagated group bounds for linear ops; direct z^(3/2) (Lean twin HE4B.TK2V3 / E4LeafV4) ----

def g0_exact(re, im):
    return cabs_oct(k2abs(re, 0), k2abs(im, 0))


def mk3(re, im, al, aq, e, ok):
    """a0 exact by extraction; al / aq given bounds (sums of |coef| upper bounds); validity maj < 2^76."""
    a0 = g0_exact(re, im)
    return TK2(re, im, a0, al, aq, e, ok and (a0 + al + aq < MAXMAJ))


def t3_add(a, b):
    return mk3(nsub(a.re + b.re, OP), nsub(a.im + b.im, OP), a.al + b.al, a.aq + b.aq, a.e + b.e,
               a.ok and b.ok and OP <= a.re + b.re and OP <= a.im + b.im)


def t3_sub(a, b):
    return mk3(nsub(a.re + OP, b.re), nsub(a.im + OP, b.im), a.al + b.al, a.aq + b.aq, a.e + b.e,
               a.ok and b.ok and b.re <= a.re + OP and b.im <= a.im + OP)


def t3_neg(a):
    return TK2(nsub(2 * OP, a.re), nsub(2 * OP, a.im), a.a0, a.al, a.aq, a.e, a.ok and a.re <= 2 * OP and a.im <= 2 * OP)


def t3_mulI(a):
    return TK2(nsub(2 * OP, a.im), a.re, a.a0, a.al, a.aq, a.e, a.ok and a.im <= 2 * OP)


def t3_addc(a, zr, zi):
    zrp, zrq = max(zr, 0), max(-zr, 0); zip_, ziq = max(zi, 0), max(-zi, 0)
    return mk3(nsub(a.re + zrp, zrq), nsub(a.im + zip_, ziq), a.al, a.aq, a.e,
               a.ok and zrq <= a.re + zrp and ziq <= a.im + zip_)


def t3_const(zr, zi):
    return t3_addc(TK2(OP, OP, 0, 0, 0, 0, True), zr, zi)


def t3_var(cr, ci, h, j):
    return t3_addc(TK2(OP + (h << OFF[j]), OP, 0, h + 1, 0, 0, True), cr, ci)


def t3_mulr(a, k):
    ak = abs(k)
    re = sscal(a.re, k); im = sscal(a.im, k)
    ok = a.ok and sscalok(a.re, k) and sscalok(a.im, k) and (a.maj() * ak < MAXPROD)
    return mk3(re, im, ((a.al * ak) >> S) + 8, ((a.aq * ak) >> S) + 20, ((a.e * ak) >> S) + 1 + 15, ok)


def t3_mulc(a, zr, zi):
    r1 = sscal(a.re, zr); r2 = sscal(a.im, zi); i1 = sscal(a.re, zi); i2 = sscal(a.im, zr)
    az = cabs_oct(abs(zr), abs(zi))
    ok = (a.ok and sscalok(a.re, zr) and sscalok(a.im, zi) and sscalok(a.re, zi) and sscalok(a.im, zr)
          and r2 <= r1 + OP and OP <= i1 + i2 and (a.maj() * az < MAXPROD))
    return mk3(nsub(r1 + OP, r2), nsub(i1 + i2, OP), ((a.al * az) >> S) + 12, ((a.aq * az) >> S) + 30,
               ((a.e * az) >> S) + 1 + 60, ok)


def t3_mul(a, b):
    """product: identical packed arithmetic to tk2_mul; groups by full extraction (tk2Mk)."""
    return tk2_mul(a, b)


def t3_recip(u):
    c0r, c0i = u.coef(0)
    if c0r == 0 and c0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False)
    i0r, i0i = c_recip(c0r, c0i)
    d = t3_addc(t3_mulc(u, i0r, i0i), -ONE, 0)
    dm = d.maj() + d.e
    d2 = t3_mul(d, d)
    P = t3_mulc(t3_add(t3_sub(t3_const(ONE, 0), d), d2), i0r, i0i)
    ok = P.ok and d.ok and dm < ONE
    ai = c_absceil(i0r, i0i)
    rem = ((ai * ((dm * dm * dm) >> (2 * S))) // max(ONE - dm, 1)) + 2 if ok else 0
    return TK2(P.re, P.im, P.a0, P.al, P.aq, P.e + rem, ok)


def t3_pow32(u):
    """u^(3/2) = +- s0^3 (1 + d)^(3/2), d = u / s0^2 - 1 (TM of d = u iv - 1 widened by maj(u) |1/s0^2 - iv|);
    series 1 + 3d/2 + 3d^2/8, remainder 0.29 |d|^3 |s0|^3 (|d| <= 1/2).  Returns (TM, s0)."""
    c0r, c0i = u.coef(0)
    s0r, s0i = c_sqrt(c0r, c0i)
    if s0r == 0 and s0i == 0:
        return TK2(OP, OP, 0, 0, 0, 0, False), (0, 0)
    qr2 = s0r * s0r - s0i * s0i; qi2 = 2 * s0r * s0i
    q2n = qr2 * qr2 + qi2 * qi2
    ivr = (qr2 << (3 * S)) // q2n if qr2 >= 0 else -(((-qr2) << (3 * S)) // q2n)
    ivi = (-qi2 << (3 * S)) // q2n if -qi2 >= 0 else -(((qi2) << (3 * S)) // q2n)
    pr = qr2 * ivr - qi2 * ivi; pi = qr2 * ivi + qi2 * ivr
    dl = c_absceil((1 << (3 * S)) - pr, -pi)
    d = t3_addc(t3_mulc(u, ivr, ivi), -ONE, 0)
    qlo = isqrt_floor(q2n)
    wid = ((u.maj() + u.e) * dl) // max(qlo, 1) // (1 << S) + 1
    d = TK2(d.re, d.im, d.a0, d.al, d.aq, d.e + wid, d.ok)
    dm = d.maj() + d.e
    d2 = t3_mul(d, d)
    inner = t3_add(t3_addc(t3_mulr(d, 3 * (ONE >> 1)), ONE, 0), t3_mulr(d2, 3 * (ONE >> 3)))
    # s0^3 as a scaled complex (two rounded products)
    s2r, s2i = c_mul(s0r, s0i, s0r, s0i)
    s3r, s3i = c_mul(s2r, s2i, s0r, s0i)
    V = t3_mulc(inner, s3r, s3i)
    ok = V.ok and d.ok and 2 * dm <= ONE
    a3 = c_absceil(s3r, s3i) + 4
    rem = ((a3 * ((29 * ((dm * dm * dm) >> (2 * S))) // 100)) >> S) + 2 if ok else 0
    return TK2(V.re, V.im, V.a0, V.al, V.aq, V.e + rem, ok), (s0r, s0i)


def leaf_setup3(box):
    (C0, H0), (C1, H1), (C2, H2), (C3, H3), (C4, H4), (C5, H5) = box
    rho2 = isqrt_ceil(H2 * H2 + H3 * H3); rho3 = isqrt_ceil(H4 * H4 + H5 * H5)
    x2 = t3_var(C0, 0, H0, 3); x3 = t3_var(C1, 0, H1, 4)
    W2 = t3_var(C2, C3, rho2, 1); W3 = t3_var(C4, C5, rho3, 2)
    t = t3_sub(x3, x2)
    mx2 = t3_neg(x2); mx3 = t3_neg(x3); mW2 = t3_neg(W2); mW3 = t3_neg(W3)
    L = [t3_mul(t3_addc(mx2, 0, ONE), t3_addc(mW2, 0, ONE)),
         t3_mul(t3_addc(mx2, 0, -ONE), t3_addc(mW2, 0, -ONE)),
         t3_mul(t3_addc(mx3, 0, ONE), t3_addc(mW3, 0, ONE)),
         t3_mul(t3_addc(mx3, 0, -ONE), t3_addc(mW3, 0, -ONE)),
         t3_mul(t3_sub(x2, x3), t3_sub(W2, W3))]
    ok = True; roots = []; refs = []
    for Lk in L:
        iL = t3_recip(Lk)
        z = t3_mulr(iL, -4 * ONE)
        a, s0 = t3_pow32(z)
        ok = ok and iL.ok and z.ok and a.ok
        roots.append(a); refs.append(s0)
    one = t3_const(ONE, 0)
    ix3 = t3_mulI(x3); ix2 = t3_mulI(x2)
    p3 = t3_add(one, ix3); p2 = t3_add(one, ix2); m3 = t3_sub(one, ix3); m2 = t3_sub(one, ix2)
    half = ONE >> 1
    d1 = t3_mulr(t3_add(t3_sub(t3_mul(p3, W2), t3_mul(p2, W3)), t), half)
    d0 = t3_mulr(t3_add(t3_sub(t3_mul(m3, W2), t3_mul(m2, W3)), t), half)
    d2 = t3_sub(W3, x3); d3 = t3_sub(x2, W2)
    ok = ok and all(q.ok for q in roots) and d0.ok and d1.ok
    return dict(roots=roots, d0=d0, d1=d1, d2=d2, d3=d3, one=one), ok, refs


def comb2_3(P, nP, Q, nQ):
    a = t3_neg(P) if nP else P
    return t3_sub(a, Q) if nQ else t3_add(a, Q)


def combn_3(terms):
    acc = t3_neg(terms[0][0]) if terms[0][1] else terms[0][0]
    for P, n in terms[1:]:
        acc = t3_sub(acc, P) if n else t3_add(acc, P)
    return acc


def leaf_forms4(P, mask, code):
    na, nb, nc, nd, ne = [(mask >> i) & 1 == 1 for i in range(5)]
    if code == 0:
        return comb2_3(P['C0d2'], nc, P['d2'], True), comb2_3(P['E0d0'], ne, P['B0d0'], not nb)
    if code == 1:
        return comb2_3(P['D0d2'], nd, P['d2'], True), comb2_3(P['E0d1'], ne, P['A0d1'], not na)
    if code in (2, 4):
        return comb2_3(P['B0d3'], nb, P['d3'], True), comb2_3(P['E0d1'], ne, P['C0d1'], not nc)
    if code in (3, 5):
        return comb2_3(P['A0d3'], na, P['d3'], True), comb2_3(P['E0d0'], ne, P['D0d0'], not nd)
    if code == 6:
        return combn_3([(P['E0d1'], ne), (P['C0d1'], not nc), (P['AEd1'], not (na ^ ne)), (P['ACd1'], na ^ nc),
                        (P['E0d0'], not ne), (P['D0d0'], nd), (P['BEd0'], nb ^ ne), (P['BDd0'], not (nb ^ nd))]), None
    return combn_3([(P['E0d1'], ne), (P['A0d1'], not na), (P['CEd1'], not (nc ^ ne)), (P['ACd1'], nc ^ na),
                    (P['E0d0'], not ne), (P['B0d0'], nb), (P['DEd0'], nd ^ ne), (P['BDd0'], not (nd ^ nb))]), None


def leaf_test4(P, box, mask, code):
    (C0, H0), (C1, H1) = box[0], box[1]
    tlo = (C1 - H1) - (C0 + H0); x2hi = C0 + H0
    N, D = leaf_forms4(P, mask, code)
    if code <= 3:
        return test_phase(N, D)
    if code <= 5:
        return test_scope(N, D, tlo, x2hi)
    return test_identity(N)


def leaf_status4(box, codes=range(8)):
    """v4 leaf (Lean twin HE4B.E4LeafV4): (setup_ok, per-mask passing codes)."""
    (C0, H0), (C1, H1) = box[0], box[1]
    if (C1 - H1) - (C0 + H0) < 0 or C0 + H0 < 0:
        return False, None
    F, ok, refs = leaf_setup3(box)
    if not ok:
        return False, None
    P = leaf_shared(F)
    return True, [[c for c in codes if leaf_test4(P, box, m, c)] for m in range(32)]
