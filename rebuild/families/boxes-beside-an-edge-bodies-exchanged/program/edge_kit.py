"""edge_kit.py: Case 1 near the edge y = 0 of the chart (x, y), after an exchange of the bodies 2 and 3; parameters tau < 0 and t < 0 with y = -tau^3, x = 1/t.  The 120 solutions form four families:
N: s = tau^3 z;  F: s = z / tau^3;  Up, Um: v = +-i/t + tau^4 z, u13 = U13 / tau^2.
Values are tau^e |t|^f times a Taylor model; for odd e the sign of tau^e counts in the tests.  Where no sign or argument excludes a solution, it is a real one, or a certified inverse of a scaled 5 x 5 matrix shows that the linear system has only the zero solution (j5_one, j5_two)."""
import itertools
import end_kit as EK
mp = EK.mp; TK = EK.TK; V = EK.V; _e = EK._e
P, K, Kd, ONE = EK.P, EK.K, EK.Kd, EK.ONE
add, sub, neg, cst, fx = EK.add, EK.sub, EK.neg, EK.cst, EK.fx
W3 = EK.W3

# ---------------- base: env0 = [tau, t, i, om, om2]; steps: it = 1/t, iden = 1/(1 + tau^9 t^3), i1t3 = 1/(1 + t^3), iS = 1/S ----
btau, bt, bii, bom, bom2 = V(0), V(1), V(2), V(3), V(4)
bit, biden, bi1t3, biS = V(5), V(6), V(7), V(8)
btau3 = btau * btau * btau; btau6 = btau3 * btau3; btau9 = btau6 * btau3; bt3 = bt * bt * bt
bm2h = (1 + bt3) * biden                     # mu2 = tau^3 m2h
bmu2 = btau3 * bm2h
bmu3 = bt * bt * (1 - btau9) * biden
BASE_STEPS = [('inv', bt), ('inv', 1 + btau9 * bt3), ('inv', 1 + bt3), ('inv', 1 + bmu2 + bmu3)]
NAMES = ['tau', 'tau2', 'tau3', 'tau4', 'tau6', 'tau9', 't', 'it', 'a2', 'a3', 'A2', 'A3', 'mu2', 'm2h', 'im2h', 'mu3',
         'w1', 'w2', 'w3', 'w2h', 'omA2', 'omA3', 'vUp', 'vUm', 'om', 'om2']
BASE_EX = [btau, btau * btau, btau3, btau3 * btau, btau6, btau9, bt, bit, -btau3, bit, -btau6, -(bit * bit), bmu2, bm2h,
           (1 + btau9 * bt3) * bi1t3, bmu3, biS, bmu2 * biS, bmu3 * biS, bm2h * biS, 1 + btau6, 1 + bit * bit,
           bii * bit, -(bii * bit), bom, bom2]

def base_pt(tau, t):
    """exact (mp) base values at a point and the base step values."""
    tau = mp.mpf(tau); t = mp.mpf(t)
    env0 = [tau, t, mp.mpc(0, 1), W3, W3 * W3]
    xs = []
    env = list(env0)
    for kind, R in BASE_STEPS:
        Rv = EK.ev_c(R.t, env); x = 1 / Rv; xs.append(x); env.append(x)
    b = {n: EK.ev_c(e.t, env) for n, e in zip(NAMES, BASE_EX)}
    b['xs'] = xs; b['x'] = -tau ** 3; b['y'] = 1 / t
    return b

def base_tk(tauc, h, tc, ht):
    """TK base env on |X| <= h, |Y| <= h with tau = tauc + X, t = tc + (ht/h) Y (all base steps are inverses)."""
    D = (fx(h), fx(h), []); C = EK.Ctx(D, K)
    tauT = add(cst(tauc), ([[(0, 0, 0, 0)], [(ONE, 0, 0, 0), (0, 0, 0, 0)]], [], 0))
    tT = add(cst(tc), ([[(0, 0, 0, 0)], [(0, 0, 0, 0), EK.ptr(mp.mpf(ht) / h)]], [], 0))
    env = [tauT, tT, EK.TKI, EK.OMG, EK.OMG2]
    cands = []
    for k, (kind, R) in enumerate(BASE_STEPS):
        Rv = EK.ev_tk(R.t, env, C)
        cand = EK.inv_cand(C, Rv)
        x = EK.cert_step(C, kind, Rv, cand)
        if x is None: return None, "base_step_%d" % k
        cands.append(cand); env.append(x)
    benv = [EK.ev_tk(e.t, env, C) for e in BASE_EX]
    return dict(D=D, C=C, env=benv, cands=cands, b0=base_pt(tauc, tc)), "ok"

# ---------------- programs (env: 0 = z, 1..26 = base, then steps) ----------------
IX = {n: i + 1 for i, n in enumerate(NAMES)}
B = {n: V(i) for n, i in IX.items()}
z = V(0)
NB = len(NAMES) + 1
(tau, tau2, tau3, tau4, tau6, tau9, t, it, a2, a3, A2, A3, mu2, m2h, im2h, mu3, w1, w2, w3, w2h, omA2, omA3, vUp, vUm,
 om, om2) = (B[n] for n in NAMES)
OMS = {1: om, 2: om2}

def prog(kind):
    """dict: steps, F (residual), rot (extra steps for k = 1, 2), sv (SV entries by k), sexp (an Ex for s or its scaled value
    with exponent), comps (separation components)."""
    if kind == 'N':
        s = tau3 * z
        steps = [('cbrt', -(mu2 * A2 * s ** 3 + mu3 * A3))]
        v = V(NB)
        steps += [('rsqrt', omA2 * (v ** 2 - A2 * s ** 2)), ('rsqrt', omA3 * (v ** 2 - A3)), ('rsqrt', (A2 - A3) * (A3 - A2 * s ** 2))]
        u12, u13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * z * v ** 3 * (A2 * A2 * s ** 2 - v ** 2) * u12 ** 3 + v ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 \
            + z * v ** 2 * (A3 * A3 - A2 * A2 * s ** 2) * u23 ** 3
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', omA2 * (vk ** 2 - A2 * s ** 2)), ('rsqrt', omA3 * (vk ** 2 - A3))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, U, u = (v, u12, u13) if k == 0 else rv[k]
            return dict(s=(z, 3), v=(vk, 0), u12=(U, 0), u13=(u, 0), u23=(u23, 0), D12=(A2 * A2 * s ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - A2 * A2 * s ** 2, 0), N3h=(v ** 3 - s ** 3, 6))
        comps = dict(v=v, u12=u12, u13=u13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=(z, 3), comps=comps, refs=['v', 'u12', 'u13', 'u23'])
    if kind == 'F':
        steps = [('cbrt', m2h * z ** 3 - mu3 * A3)]
        v = V(NB)
        steps += [('rsqrt', omA2 * (v ** 2 + z ** 2)), ('rsqrt', omA3 * (v ** 2 - A3)), ('rsqrt', (A2 - A3) * (A3 + z ** 2)),
                  ('inv', v)]
        u12, u13, u23, iv = V(NB + 1), V(NB + 2), V(NB + 3), V(NB + 4)
        F = a3 * z * v ** 3 * (tau6 * z ** 2 - v ** 2) * u12 ** 3 + tau6 * v ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 \
            + z * v ** 2 * (A3 * A3 - tau6 * z ** 2) * u23 ** 3
        # hidden cancellation: at an F root N5 = tau^6 N5h (from F = 0: v^3 u12^3 - a3^3 u23^3 = tau^6 G / (a3 z v^2), 1/a3 = t)
        G = a3 * z ** 3 * v ** 3 * u12 ** 3 + v ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 - z ** 3 * v ** 2 * u23 ** 3
        N5h = A3 * z ** 2 * G * t * iv ** 2 + A3 * z ** 3 * v ** 3 * u12 ** 3 - omA3 * a3 ** 3 * v ** 3 * u13 ** 3 \
            - a3 ** 3 * z ** 3 * u23 ** 3
        nx = NB + 5; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', omA2 * (vk ** 2 + z ** 2)), ('rsqrt', omA3 * (vk ** 2 - A3))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, U, u = (v, u12, u13) if k == 0 else rv[k]
            d = dict(s=(z, -3), v=(vk, 0), u12=(U, 0), u13=(u, 0), u23=(u23, 0), D12=(tau6 * z ** 2 - vk ** 2, 0),
                     D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - tau6 * z ** 2, 0), N3h=(tau9 * v ** 3 - z ** 3, -3))
            if k == 0: d['N5h'] = (N5h, 6)
            return d
        comps = dict(zeta=z, u12=u12, u13=u13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=(z, -3), comps=comps, refs=['v', 'u12', 'u13', 'u23', 'iv'])
    if kind in ('Up', 'Um'):
        vU = vUp if kind == 'Up' else vUm
        v = vU + tau4 * z
        steps = [('cbrt', (v ** 3 + mu3 * A3) * im2h)]
        zt = V(NB)
        steps += [('rsqrt', omA2 * (v ** 2 + zt ** 2)), ('rsqrt', omA3 * z * (2 * vU + tau4 * z)), ('rsqrt', (A2 - A3) * (A3 + zt ** 2))]
        u12, U13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * zt * v ** 3 * (tau6 * zt ** 2 - v ** 2) * u12 ** 3 + v ** 3 * (A3 * A3 - v ** 2) * U13 ** 3 \
            + zt * v ** 2 * (A3 * A3 - tau6 * zt ** 2) * u23 ** 3
        nx = NB + 4; rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', omA2 * (vk ** 2 + zt ** 2)), ('rsqrt', omA3 * (vk ** 2 - A3))]      # rotated u13 unscaled
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        # hidden cancellation: at U roots 1 + mu3 v^2 = tau^4 (tau^5 m2h + mu3 z (2 vU + tau^4 z)) (vU^2 = -1/t^2,
        # 1 - mu3/t^2 = tau^9 m2h), so C1 = w1 s^2 + w2 v^2 + w3 s^2 v^2 = tau^-2 C1h (s = zt / tau^3, w2 = tau^3 w2h)
        C1h = w1 * zt ** 2 * (tau * tau4 * m2h + mu3 * z * (2 * vU + tau4 * z)) + tau * tau4 * w2h * v ** 2
        def sv(k):
            if k == 0:
                return dict(s=(zt, -3), v=(v, 0), u12=(u12, 0), u13=(U13, -2), u23=(u23, 0), D12=(tau6 * zt ** 2 - v ** 2, 0),
                            D13=(A3 * A3 - v ** 2, 0), D23=(A3 * A3 - tau6 * zt ** 2, 0), N3h=(tau9 * v ** 3 - zt ** 3, -3),
                            C1h=(C1h, -2))
            vk, U, u = rv[k]
            return dict(s=(zt, -3), v=(vk, 0), u12=(U, 0), u13=(u, 0), u23=(u23, 0), D12=(tau6 * zt ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - tau6 * zt ** 2, 0), N3h=(tau9 * v ** 3 - zt ** 3, -3))
        comps = dict(zeta=zt, u12=u12, U13=U13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=(zt, -3), comps=comps, refs=['zeta', 'u12', 'U13', 'u23'])
    raise ValueError(kind)

KINDS = ('N', 'F', 'Up', 'Um')
PROGS = {k: prog(k) for k in KINDS}

# ---------------- point evaluation, Newton, tracking ----------------
def base_env_pt(b): return [b[n] for n in NAMES]

def resid_pt(pr, b, zval, refs):
    env = [zval] + base_env_pt(b)
    xs = EK.run_steps_pt(pr['steps'], env, refs)
    return EK.ev_c(pr['F'].t, env), xs, env

def newton(pr, b, zval, refs, it=80):
    for _ in range(it):
        Fv, xs, _ = resid_pt(pr, b, zval, refs)
        hh = mp.mpf(10) ** -25 * max(1, abs(zval))
        F1, _, _ = resid_pt(pr, b, zval + hh, xs); F0, _, _ = resid_pt(pr, b, zval - hh, xs)
        dz = Fv / ((F1 - F0) / (2 * hh)); zval -= dz; refs = xs
        if abs(dz) < mp.mpf(10) ** -45 * max(1, abs(zval)): break
    return zval, refs


# ---------------- the 5 x 5 matrix of the linear system ----------------
def sv_inv(S, a):
    c = EK.inv_cand(S.C, a[0]); x = EK.cert_inv(S.C, a[0], c)
    if x is None: return None
    return (x, -a[1]) if len(a) == 2 else (x, -a[1], -a[2])


def svk(num, den=1):
    """exact dyadic constant num / den (den a power of two) as an SV with exponent 0"""
    return (TK.tk_ofPt(((num << P) // den, 0, 0, 0)), 0)


def j5_matrix_sv(S, q, eps):
    M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; Ng = S.neg
    u12, u13, u23 = q['u12'], q['u13'], q['u23']
    if eps < 0: u12, u13, u23 = Ng(u12), Ng(u13), Ng(u23)
    s, v, a2, a3, A2, A3, w1, w2, w3 = q['s'], q['v'], q['a2'], q['a3'], q['A2'], q['A3'], q['w1'], q['w2'], q['w3']
    v3 = Pw(v, 3)
    W12 = M(M(Pw(a2, 3), Pw(s, 3)), Pw(u12, 3)); W13 = M(Pw(a3, 3), Pw(u13, 3))
    W23 = M(M(M(Pw(a2, 3), Pw(a3, 3)), Pw(s, 3)), Pw(u23, 3))
    if 'N5h' in q: N5 = q['N5h'] if eps > 0 else Ng(q['N5h'])
    else: N5 = Ad(Ad(Ng(M(M(M(A3, q['omA2']), v3), W12)), M(M(M(A2, q['omA3']), v3), W13)), M(Sb(A3, A2), W23))
    N3 = q['N3h']
    iN3 = sv_inv(S, N3); iV = sv_inv(S, v); iA2s2 = sv_inv(S, M(A2, Pw(s, 2))); iA3 = sv_inv(S, A3)
    if None in (iN3, iV, iA2s2, iA3): return None
    one = svk(1); half = svk(1, 2); h3 = svk(3, 2)
    d = M(M(w3, N5), iN3); v2 = Pw(v, 2); b2 = M(v2, iA2s2); b3 = M(v2, iA3)
    p12 = M(M(a2, s), u12); p13 = M(a3, u13); p23 = M(M(M(M(a2, a3), s), u23), iV); p25 = M(s, iV); p35 = iV
    q12, q13, q23, q25, q35 = (Pw(x, 3) for x in (p12, p13, p23, p25, p35))
    omA2 = Sb(one, A2); omA3 = Sb(one, A3)
    Z1 = Ad(Ad(M(M(w2, omA2), q12), M(M(w3, omA3), q13)), d)
    c12 = M(h3, M(Pw(p12, 5), Pw(omA2, 2))); c13 = M(h3, M(Pw(p13, 5), Pw(omA3, 2))); c15 = h3
    c23 = M(h3, M(Pw(p23, 5), Pw(Sb(A2, A3), 2))); c25 = M(h3, M(Pw(p25, 5), Pw(A2, 2))); c35 = M(h3, M(Pw(p35, 5), Pw(A3, 2)))
    d12 = M(h3, M(Pw(p12, 5), Pw(Sb(b2, one), 2))); d13 = M(h3, M(Pw(p13, 5), Pw(Sb(b3, one), 2)))
    d23 = M(h3, M(Pw(p23, 5), Pw(Sb(b3, b2), 2))); d25 = M(h3, M(Pw(p25, 5), Pw(b2, 2))); d35 = M(h3, M(Pw(p35, 5), Pw(b3, 2)))
    w23 = Ad(w2, w3)
    r0 = [Ng(M(half, M(w2, q12))), Ng(M(half, M(w3, q13))), Ad(Ad(M(w2, c12), M(w3, c13)), M(d, c15)), Ng(M(w2, c12)), Ng(M(d, c15))]
    r1 = [Ad(Z1, M(half, Ad(Ad(M(w1, q12), M(w3, q23)), M(d, q25)))), Ng(M(half, M(w3, q23))), Ng(M(w1, c12)),
          Ad(Ad(M(w1, c12), M(w3, c23)), M(d, c25)), Ng(M(d, c25))]
    r2 = [Ng(M(half, M(w2, q23))), Ad(Z1, M(half, Ad(Ad(M(w1, q13), M(w2, q23)), M(d, q35)))), Ng(M(w1, c13)), Ng(M(w2, c23)),
          Ng(M(d, c35))]
    r3 = [Ng(M(half, M(w2, q25))), Ng(M(half, M(w3, q35))), Ng(M(w1, c15)), Ng(M(w2, c25)), Ad(Ad(M(w1, c15), M(w2, c25)), M(w3, c35))]
    r4 = [Ng(Ad(Ad(M(w1, d12), M(w23, d23)), M(d, d25))), Ad(Ad(M(w1, d13), M(w23, d23)), M(d, d35)), M(half, M(w1, Sb(q12, q13))),
          Ng(Ad(Z1, M(half, Ad(Ad(M(w1, q12), M(w23, q23)), M(d, q25))))), M(half, M(d, Sb(q25, q35)))]
    return [r0, r1, r2, r3, r4]


def tk_c0(f):
    """value of a TK at the box centre (constant coefficient) as a complex number"""
    if not f[0]: return mp.mpc(0)
    a = f[0][0][0]; return mp.mpc(mp.mpf(a[0] - a[1]) / EK.TWO_P, mp.mpf(a[2] - a[3]) / EK.TWO_P)


def tk_cY(f):
    """linear Y coefficient of a TK as a complex number (Y = the t deviation)"""
    if len(f[0]) < 2: return mp.mpc(0)
    a = f[0][1][1]; return mp.mpc(mp.mpf(a[0] - a[1]) / EK.TWO_P, mp.mpf(a[2] - a[3]) / EK.TWO_P)


def base_sv(BT):
    e = BT['env']; ix = lambda n: e[IX[n] - 1]
    m1 = TK.tk_cst(P, True, 1)
    return dict(a2=(m1, 3), a3=(ix('a3'), 0), A2=(m1, 6), A3=(ix('A3'), 0), w1=(ix('w1'), 0), w2=(ix('w2h'), 3),
                w3=(ix('w3'), 0), omA2=(ix('omA2'), 0), omA3=(ix('omA3'), 0))


# ---------------- values with two scales: tau^e t^f mantissa; f = the degree of the mantissa in t at the centre of the box ----------------
class SVC2:
    def __init__(s, C, tT, uT, uiT, uneg):
        s.C = C; s.tT = tT; one = TK.tk_cst(P, False, 1); s.one = one
        s.pw = {0: one, 1: tT}; s.upw = {0: one, 1: uT, -1: uiT}; s.uneg = uneg
        s.tneg = mp.re(tk_c0(tT)) < 0      # tau < 0: tau^e with odd e turns the sign
        s.dlog = mp.re(tk_c0(uT) / tk_cY(uT))   # t0 / tY: d log m / d log t = Re(mY / m0) t0 / tY
    def tpow(s, n):
        if n not in s.pw: s.pw[n] = s.C.mul(s.tT, s.tpow(n - 1))
        return s.pw[n]
    def upow(s, n):
        if n not in s.upw: s.upw[n] = s.C.mul(s.upw[1 if n > 0 else -1], s.upow(n - 1 if n > 0 else n + 1))
        return s.upw[n]
    # pairs (m, e) are taken as triples with f = 0
    def align(s, a, e, f):
        m = a[0]
        if a[1] > e: m = s.C.mul(s.tpow(a[1] - e), m)
        if _f(a) > f: m = s.C.mul(s.upow(_f(a) - f), m)
        return m
    def add(s, a, b):
        e = min(a[1], b[1]); f = min(_f(a), _f(b)); return (add(s.align(a, e, f), s.align(b, e, f)), e, f)
    def neg(s, a): return (neg(a[0]), a[1], _f(a))
    def sub(s, a, b): return s.add(a, s.neg(b))
    def mul(s, a, b): return (s.C.mul(a[0], b[0]), a[1] + b[1], _f(a) + _f(b))
    def pow(s, a, n):
        if n == 0: return (s.one, 0, 0)
        if n == 1: return a
        return s.mul(a, s.pow(a, n - 1))
    def cst(s, n): return (TK.tk_cst(P, n < 0, abs(n)), 0, 0)
    def conj(s, a): return (EK.tk_conj(a[0]), a[1], _f(a))
    def re(s, a): return (EK.tk_re(a[0]), a[1], _f(a))
    def tdeg(s, m):
        m0 = tk_c0(m)
        if abs(m0) == 0: return 0
        return int(mp.nint(mp.re(tk_cY(m) / m0) * s.dlog))
    def lift(s, a):
        """pair (m, e) -> triple (m t^-f, e, f) with f = the t-degree of m at the box centre"""
        f = s.tdeg(a[0])
        return (s.C.mul(s.upow(-f), a[0]) if f else a[0], a[1], f)
    def to_pair(s, a): return (s.C.mul(s.upow(_f(a)), a[0]) if _f(a) else a[0], a[1])
    def sgm(s, a):
        """mantissa with the sign of tau^e t^f"""
        return neg(a[0]) if bool(s.uneg and _f(a) % 2) != bool(s.tneg and a[1] % 2) else a[0]


def _f(a): return a[2] if len(a) > 2 else 0


def make_S(BT):
    """second scale |t| > 0"""
    e = BT['env']; ix = lambda n: e[IX[n] - 1]; C = BT['C']
    if tk_c0(ix('t')).real < 0: return SVC2(C, BT['env'][0], neg(ix('t')), neg(ix('it')), False)
    return SVC2(C, BT['env'][0], ix('t'), ix('it'), False)


def dual_scaling(e):
    """integer row / column exponents (ra, cb) with e_ij + ra_i + cb_j >= 0 everywhere and = 0 on a minimum-sum assignment
    (dual of the assignment problem on the tau exponents): no 1/tau needed, and the scaled matrix at tau = 0 keeps the leading
    terms of that assignment (nonsingular when the leading part of det does not cancel)"""
    best = None
    for perm in itertools.permutations(range(5)):
        s = sum(e[i][perm[i]] for i in range(5))
        if best is None or s < best[0]: best = (s, perm)
    sig = best[1]
    v = [0] * 5
    for _ in range(12):
        ch = False
        for i in range(5):
            for j in range(5):
                w = e[i][j] - e[i][sig[i]]
                if v[sig[i]] + w < v[j]: v[j] = v[sig[i]] + w; ch = True
        if not ch: break
    u = [e[i][sig[i]] - v[sig[i]] for i in range(5)]
    ra = [-x for x in u]; cb = [-x for x in v]
    assert all(e[i][j] + ra[i] + cb[j] >= 0 for i in range(5) for j in range(5))
    return ra, cb


def neumann_rowmax(S, Q, Mt):
    """max_i sum_j cb_up(cb(delta_ij - sum_k Q_ik Mt_kj)) in units 2^-P (Lean neumannRowSum5)"""
    one = TK.tk_cst(P, False, 1); worst = 0
    for i in range(5):
        tot = 0
        for j in range(5):
            qm = EK.add(EK.add(EK.add(EK.add(S.C.mul(Q[i][0], Mt[0][j]), S.C.mul(Q[i][1], Mt[1][j])), S.C.mul(Q[i][2], Mt[2][j])),
                               S.C.mul(Q[i][3], Mt[3][j])), S.C.mul(Q[i][4], Mt[4][j]))
            diff = EK.sub(one, qm) if i == j else EK.neg(qm)
            tot += EK.cb_up(S.C.cb(diff))
        worst = max(worst, tot)
    return worst


def tk_eval(f, X, Y):
    """polynomial part of a TK at the deviation (X, Y) (row d, entry j = coefficient of X^(d-j) Y^j)"""
    v = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row):
            v += mp.mpc(mp.mpf(a[0] - a[1]), mp.mpf(a[2] - a[3])) / EK.TWO_P * X ** (d - j) * Y ** j
    return v


def fit_inverse(S, Mt):
    """Q(X, Y) = degree-K grid fit of the inverse of the polynomial part of Mt (a candidate only: any Q is sound in Lean,
    which evaluates I - Q M with TK arithmetic); None if the matrix is singular at a grid point"""
    h = mp.mpf(S.C.D[0]) / EK.TWO_P
    vals = [[[] for _ in range(5)] for _ in range(5)]
    for a, b in EK.GRID:
        Mg = mp.matrix([[tk_eval(Mt[i][j], a * h, b * h) for j in range(5)] for i in range(5)])
        try: Qg = Mg ** -1
        except ZeroDivisionError: return None
        for i in range(5):
            for j in range(5): vals[i][j].append(Qg[i, j])
    return [[EK.fit(vals[i][j], h) for j in range(5)] for i in range(5)]


def j5_one(S, q, eps):
    """(ok, info); info = dict(rowmax, ra, cb, Q, cand, cTau) or a failure string"""
    Msv = j5_matrix_sv(S, q, eps)
    if Msv is None: return False, 'inv'
    cand = [EK.inv_cand(S.C, a[0]) for a in (q['N3h'], q['v'], S.mul(q['A2'], S.pow(q['s'], 2)), q['A3'])]
    Msv = [[S.to_pair(x) for x in row] for row in Msv]
    e = [[Msv[i][j][1] for j in range(5)] for i in range(5)]
    tc0 = tk_c0(S.tT); ltc = mp.log(abs(tc0)) if abs(tc0) > 0 else None
    big = mp.mpf(10) ** 9
    def order(i, j):
        m = abs(tk_c0(Msv[i][j][0]))
        if m == 0 or ltc is None: return big
        return e[i][j] + mp.log(m) / ltc
    o = [[order(i, j) for j in range(5)] for i in range(5)]
    ra = [0] * 5; cb = [0] * 5
    for _ in range(4):
        ra = [-int(mp.nint(min(o[i][j] + cb[j] for j in range(5)))) for i in range(5)]
        cb = [-int(mp.nint(min(o[i][j] + ra[i] for i in range(5)))) for j in range(5)]
    cTau = EK.inv_cand(S.C, S.tT)
    itau = EK.cert_inv(S.C, S.tT, cTau)
    itp = {1: itau}
    def itpow(n):
        if n not in itp: itp[n] = S.C.mul(itau, itpow(n - 1))
        return itp[n]
    def scaled(ra, cb, i, j):
        k = e[i][j] + ra[i] + cb[j]; x = Msv[i][j][0]
        if k == 0: return x
        if k > 0: return S.C.mul(S.tpow(k), x)
        if itau is None: raise ZeroDivisionError("1/tau")
        return S.C.mul(itpow(-k), x)
    tries = []; why = 'itau'
    for ra_, cb_, tag in ((ra, cb, 'heur'), dual_scaling(e) + ('dual',)):
        try: Mt = [[scaled(ra_, cb_, i, j) for j in range(5)] for i in range(5)]
        except ZeroDivisionError: continue
        Mc = mp.matrix([[tk_c0(Mt[i][j]) for j in range(5)] for i in range(5)])
        try: Qc = Mc ** -1
        except ZeroDivisionError: why = 'singular'; continue
        Q0 = [[TK.tk_ofPt(EK.ptc(Qc[i, j])) for j in range(5)] for i in range(5)]
        w0 = neumann_rowmax(S, Q0, Mt)
        best = (w0, Q0, 'const')
        if w0 >= ONE:
            Qf = fit_inverse(S, Mt)
            if Qf is not None:
                wf = neumann_rowmax(S, Qf, Mt)
                if wf < w0: best = (wf, Qf, 'fit')
        tries.append((best[0], best[1], ra_, cb_, tag, best[2], w0))
        if best[0] < ONE: break
    if not tries: return False, why
    worst, Q, ra_, cb_, tag, qk, w0 = min(tries, key=lambda x: x[0])
    return worst < ONE, dict(rowmax=float(worst) / float(ONE), ra=ra_, cb=cb_, Q=Q, cand=cand, cTau=cTau, qkind=qk,
                             scal=tag, rowmax0=float(w0) / float(ONE))


def j5_two(S, q, eps):
    """two-scale J5 certificate: dict(rowmax, ra (10), cb (10), Q, cand, cTau, qkind, scal='two', rowmax0) or None"""
    Msv = j5_matrix_sv(S, q, eps)
    if Msv is None: return None
    cand = [EK.inv_cand(S.C, a[0]) for a in (q['N3h'], q['v'], S.mul(q['A2'], S.pow(q['s'], 2)), q['A3'])]
    e = [[Msv[i][j][1] for j in range(5)] for i in range(5)]
    f = [[_f(Msv[i][j]) for j in range(5)] for i in range(5)]
    ra, cb = dual_scaling(e); ga0, gb0 = dual_scaling(f)
    cTau = EK.inv_cand(S.C, S.tT); itau = EK.cert_inv(S.C, S.tT, cTau)
    itp = {1: itau}
    def itpow(n):
        if n not in itp: itp[n] = S.C.mul(itau, itpow(n - 1))
        return itp[n]
    def ent(ga, gb, i, j):
        x = Msv[i][j][0]
        g = f[i][j] + ga[i] + gb[j]
        if g: x = S.C.mul(S.upow(g), x)
        k = e[i][j] + ra[i] + cb[j]
        if k > 0: x = S.C.mul(S.tpow(k), x)
        elif k < 0:
            if itau is None: raise ZeroDivisionError("1/tau")
            x = S.C.mul(itpow(-k), x)
        return x
    def centre(ga, gb):
        try: Mt = [[ent(ga, gb, i, j) for j in range(5)] for i in range(5)]
        except ZeroDivisionError: return None
        Mc = mp.matrix([[tk_c0(Mt[i][j]) for j in range(5)] for i in range(5)])
        try: Qc = Mc ** -1
        except ZeroDivisionError: return None
        Q0 = [[TK.tk_ofPt(EK.ptc(Qc[i, j])) for j in range(5)] for i in range(5)]
        return neumann_rowmax(S, Q0, Mt), Q0, Mt
    cands = [(ga0, gb0)]
    for i in range(5):
        for dlt in (-2, -1, 1, 2):
            ga = list(ga0); ga[i] += dlt; cands.append((ga, gb0))
            gb = list(gb0); gb[i] += dlt; cands.append((ga0, gb))
    res = []
    for ga, gb in cands:
        r = centre(ga, gb)
        if r is not None: res.append((r[0], ga, gb, r[1], r[2]))
    if not res: return None
    res.sort(key=lambda x: x[0])
    best = None
    for w0, ga, gb, Q0, Mt in res[:3]:
        cur = (w0, Q0, 'const')
        if w0 >= ONE:
            Qf = fit_inverse(S, Mt)
            if Qf is not None:
                wf = neumann_rowmax(S, Qf, Mt)
                if wf < w0: cur = (wf, Qf, 'fit')
        if best is None or cur[0] < best[0][0]: best = (cur, ga, gb, w0)
        if best[0][0] < ONE: break
    (w, Q, qk), ga, gb, w0 = best
    return dict(rowmax=float(w) / float(ONE), ra=list(ra) + list(ga), cb=list(cb) + list(gb), Q=Q, cand=cand, cTau=cTau, qkind=qk,
                scal='two', rowmax0=float(w0) / float(ONE))


def j5(S, q, eps):
    ok, info = j5_one(S, q, eps)
    if ok: return info
    info = j5_two(S, q, eps); assert info is not None and info['rowmax'] < 1, 'no certificate for the matrix'; return info


ORDER20 = ['a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3', 'omA2', 'omA3', 's', 'v', 'u12', 'u13', 'u23', 'D12', 'D13', 'D23', 'N3h',
           'C1h', 'N5h']


def flat(S, x):
    """real polynomial R that makes the larger part of R x nearly constant; (Im (R x) is not 0, R, margin)"""
    h = mp.mpf(S.C.D[0]) / EK.TWO_P; vals = [tk_eval(x, a * h, b * h) for a, b in EK.GRID]; best = None
    for part in (mp.re, mp.im):
        w = [part(z) for z in vals]
        if any(a == 0 for a in w) or not (all(a > 0 for a in w) or all(a < 0 for a in w)): continue
        R = EK.fit([1 / a for a in w], h, real=True); cb = S.C.cb(S.C.mul(R, x)); im = abs(cb[2] - cb[3])
        m = mp.mpf(im) / max(1, cb[4])
        if best is None or m > best[2]: best = (EK.cb_imNz(cb), R, m)
    return best

def flat_neg(S, x):
    """real polynomial R with R R x near -1 for a real x < 0; (R R x < 0, R, margin)"""
    h = mp.mpf(S.C.D[0]) / EK.TWO_P; w = [mp.re(tk_eval(x, a * h, b * h)) for a, b in EK.GRID]
    if not all(a < 0 for a in w): return None
    R = EK.fit([1 / mp.sqrt(-a) for a in w], h, real=True); cb = S.C.cb(S.C.mul(R, S.C.mul(R, x)))
    return EK.cb_reNeg(cb), R, mp.mpf(cb[1] - cb[0]) / max(1, cb[4])

def flip_frame(BT, S, q):
    """the same values in the scale |tau| = -tau: for the certificate of the matrix"""
    if not S.tneg: return S, q
    S2 = make_S(BT); S2.tT = EK.neg(S2.tT); S2.pw = {0: S2.one, 1: S2.tT}; S2.tneg = False
    return S2, {n: ((EK.neg(a[0]),) + tuple(a[1:]) if a[1] % 2 else a) for n, a in q.items()}

def class_data(pr, BT, envD, real, zero):
    """exponents of |t| (all 0 where zero), and for both signs of the u's the test that excludes the solution: by sign or argument, a real solution, by sign or argument after a multiplication by a real polynomial R, or the certificate of the matrix"""
    C = BT['C']; S = make_S(BT); q = dict(base_sv(BT)); fs = []; q0 = {}
    for n, (ex, e) in pr['sv'](0).items(): q[n] = (EK.ev_tk(ex.t, envD, C), e)
    for n in ORDER20:
        f = S.tdeg(q[n][0]) if n in q and not zero else 0; fs.append(f)
        if n in q: a = q[n]; q0[n] = (S.C.mul(S.upow(-f), a[0]) if f else a[0], a[1], f)
    T = EK.Kills(S, q0); out = []
    for sg in (1, -1):
        k = next((n for n in ('e3d', 'holder', 'imNz', 'reNeg') if T.test(n, sg)), 'real' if real else None); x = None
        if k is None:
            n = T.n5n3c(); n = n if sg > 0 else S.neg(n)
            for name, f, v in (('imR', flat, n[0]), ('e3R', flat, T.e3()[0]), ('holR', flat_neg, S.sgm(T.hol(sg)))):
                b = f(S, v)
                if b is not None and b[0]: k = name; x = b[1]; break
        if k is None: x = j5(*flip_frame(BT, S, q0), sg); k = 'j5'
        out.append((k, x))
    return fs, out


ZS = {'N': tau6 * z, 'F': z, 'Up': V(NB), 'Um': V(NB)}
