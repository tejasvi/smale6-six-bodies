import kit as EK
mp = EK.mp; TK = EK.TK; V = EK.V; _e = EK._e
P, K, Kd, ONE = EK.P, EK.K, EK.Kd, EK.ONE
add, sub, neg, cst, fx = EK.add, EK.sub, EK.neg, EK.cst, EK.fx
W3 = EK.W3

btau, bt, bii, bom, bom2 = V(0), V(1), V(2), V(3), V(4)
bit, biden, bi1t3, biS = V(5), V(6), V(7), V(8)
btau3 = btau * btau * btau; btau6 = btau3 * btau3; btau9 = btau6 * btau3; bt3 = bt * bt * bt
bm2h = (1 + bt3) * biden
bmu2 = btau3 * bm2h
bmu3 = bt * bt * (1 - btau9) * biden
BASE_STEPS = [('inv', bt), ('inv', 1 + btau9 * bt3), ('inv', 1 + bt3), ('inv', 1 + bmu2 + bmu3)]
NAMES = ['tau', 'tau2', 'tau3', 'tau4', 'tau6', 'tau9', 't', 'it', 'a2', 'a3', 'A2', 'A3', 'mu2', 'm2h', 'im2h', 'mu3',
         'w1', 'w2', 'w3', 'w2h', 'omA2', 'omA3', 'vUp', 'vUm', 'om', 'om2']
BASE_EX = [btau, btau * btau, btau3, btau3 * btau, btau6, btau9, bt, bit, -btau3, bit, -btau6, -(bit * bit), bmu2, bm2h,
           (1 + btau9 * bt3) * bi1t3, bmu3, biS, bmu2 * biS, bmu3 * biS, bm2h * biS, 1 + btau6, 1 + bit * bit,
           bii * bit, -(bii * bit), bom, bom2]

def base_pt(tau, t):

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

IX = {n: i + 1 for i, n in enumerate(NAMES)}
B = {n: V(i) for n, i in IX.items()}
z = V(0)
NB = len(NAMES) + 1
(tau, tau2, tau3, tau4, tau6, tau9, t, it, a2, a3, A2, A3, mu2, m2h, im2h, mu3, w1, w2, w3, w2h, omA2, omA3, vUp, vUm,
 om, om2) = (B[n] for n in NAMES)
OMS = {1: om, 2: om2}

def prog(kind):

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
            rot += [('rsqrt', omA2 * (vk ** 2 + zt ** 2)), ('rsqrt', omA3 * (vk ** 2 - A3))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2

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

def full_pt(pr, b, zval, refs, rrefs):
    env = [zval] + base_env_pt(b)
    xs = EK.run_steps_pt(pr['steps'], env, refs)
    rx = EK.run_steps_pt(pr['rot'], env, rrefs)
    return xs, rx

def rot_refs(pr, b, zval, xs):
    env = [zval] + base_env_pt(b) + list(xs); out = []
    for kind, R in pr['rot']:
        Rv = EK.ev_c(R.t, env); x = 1 / mp.sqrt(Rv); env.append(x); out.append(x)
    return out

def track(pr, tauc, h, tc, ht, z0, refs0, rrefs0):
    G = EK.GRID
    pts = sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2)
    sol = {}
    for i in pts:
        a, c = G[i]; b = base_pt(tauc + h * a, tc + ht * c)
        if sol:
            j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - c) ** 2); zs, rs, rr = sol[j]
        else:
            zs, rs, rr = z0, refs0, rrefs0
        zn, xs = newton(pr, b, zs, rs)
        xs2, rx = full_pt(pr, b, zn, xs, rr)
        sol[i] = (zn, xs2, rx)
    zf = EK.fit([sol[i][0] for i in range(len(G))], h)
    xf = [EK.fit([sol[i][1][j] for i in range(len(G))], h) for j in range(len(pr['steps']))]
    rf = [EK.fit([sol[i][2][j] for i in range(len(G))], h) for j in range(len(pr['rot']))]
    return zf, xf, rf

def sv_formulas_c1(S, q, eps=1):

    M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow
    u12, u13, u23 = q['u12'], q['u13'], q['u23']
    if eps < 0: u12, u13, u23 = S.neg(u12), S.neg(u13), S.neg(u23)
    s, v = q['s'], q['v']
    Pt_ = M(M(M(M(q['a3'], s), Pw(v, 3)), q['D12']), Pw(u12, 3))
    Qt_ = S.neg(M(M(M(q['a2'], Pw(v, 3)), q['D13']), Pw(u13, 3)))
    Rt_ = M(M(M(s, Pw(v, 2)), q['D23']), Pw(u23, 3))
    W12 = M(M(Pw(q['a2'], 3), Pw(s, 3)), Pw(u12, 3))
    W13 = M(Pw(q['a3'], 3), Pw(u13, 3))
    W23 = M(M(M(Pw(q['a2'], 3), Pw(q['a3'], 3)), Pw(s, 3)), Pw(u23, 3))
    v3 = Pw(v, 3)
    if 'N5h' in q:
        N5 = q['N5h'] if eps > 0 else S.neg(q['N5h'])
    else:
        N5 = Ad(Ad(S.neg(M(M(M(q['A3'], q['omA2']), v3), W12)), M(M(M(q['A2'], q['omA3']), v3), W13)), M(Sb(q['A3'], q['A2']), W23))
    N3 = q['N3h']
    Z1 = Ad(Ad(M(M(q['omA2'], W12), Sb(M(q['w2'], N3), M(M(q['w3'], q['A3']), v3))),
               M(M(M(M(q['w3'], q['A2']), q['omA3']), Pw(s, 3)), W13)), M(M(q['w3'], Sb(q['A3'], q['A2'])), W23))
    C1 = q['C1h'] if 'C1h' in q else Ad(Ad(M(q['w1'], Pw(s, 2)), M(q['w2'], Pw(v, 2))), M(q['w3'], M(Pw(s, 2), Pw(v, 2))))
    E3 = M(M(Pw(C1, 3), Pw(S.conj(s), 6)), M(Pw(Z1, 2), Pw(S.conj(N3), 2)))
    N5N3c = M(N5, S.conj(N3))
    Rh = M(N3, S.conj(N3))
    Qh = S.re(N5N3c)
    e3re = S.re(E3)
    s12 = Pw(M(s, S.conj(s)), 6)
    uM = Ad(Ad(M(q['w1'], q['w2']), M(q['w1'], q['w3'])), M(q['w2'], q['w3']))
    c9 = S.cst(9); c24 = S.cst(24)
    w3Q = M(q['w3'], Qh)
    lhs = M(M(e3re, Pw(Rh, 3)), Ad(Rh, M(c9, w3Q)))
    rb = Ad(Ad(M(uM, Pw(Rh, 2)), M(c9, M(Rh, w3Q))), M(c24, Pw(w3Q, 2)))
    Hol = Sb(lhs, M(s12, Pw(rb, 3)))
    return dict(P=Pt_, Q=Qt_, R=Rt_, N5N3c=N5N3c, E3=E3, Hol=Hol)

def sv_inv(S, a):
    c = EK.inv_cand(S.C, a[0]); x = EK.cert_inv(S.C, a[0], c)
    if x is None: return None
    return (x, -a[1]) if len(a) == 2 else (x, -a[1], -a[2])

def svk(num, den=1):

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

    if not f[0]: return mp.mpc(0)
    a = f[0][0][0]; return mp.mpc(mp.mpf(a[0] - a[1]) / EK.TWO_P, mp.mpf(a[2] - a[3]) / EK.TWO_P)


def base_sv(BT):
    e = BT['env']; ix = lambda n: e[IX[n] - 1]
    m1 = TK.tk_cst(P, True, 1)
    return dict(a2=(m1, 3), a3=(ix('a3'), 0), A2=(m1, 6), A3=(ix('A3'), 0), w1=(ix('w1'), 0), w2=(ix('w2h'), 3),
                w3=(ix('w3'), 0), omA2=(ix('omA2'), 0), omA3=(ix('omA3'), 0))

TRES = True

def tk_cY(f):

    if len(f[0]) < 2: return mp.mpc(0)
    a = f[0][1][1]; return mp.mpc(mp.mpf(a[0] - a[1]) / EK.TWO_P, mp.mpf(a[2] - a[3]) / EK.TWO_P)

class SVC2:
    def __init__(s, C, tT, uT, uiT, uneg):
        s.C = C; s.tT = tT; one = TK.tk_cst(P, False, 1); s.one = one
        s.pw = {0: one, 1: tT}; s.upw = {0: one, 1: uT, -1: uiT}; s.uneg = uneg
        s.dlog = mp.re(tk_c0(uT) / tk_cY(uT))
    def tpow(s, n):
        if n not in s.pw: s.pw[n] = s.C.mul(s.tT, s.tpow(n - 1))
        return s.pw[n]
    def upow(s, n):
        if n not in s.upw: s.upw[n] = s.C.mul(s.upw[1 if n > 0 else -1], s.upow(n - 1 if n > 0 else n + 1))
        return s.upw[n]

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

        f = s.tdeg(a[0])
        return (s.C.mul(s.upow(-f), a[0]) if f else a[0], a[1], f)
    def to_pair(s, a): return (s.C.mul(s.upow(_f(a)), a[0]) if _f(a) else a[0], a[1])
    def sgm(s, a):

        return neg(a[0]) if (s.uneg and _f(a) % 2) else a[0]

def _f(a): return a[2] if len(a) > 2 else 0

def make_S(BT):
    C = BT['C']
    if not TRES: return EK.SVC(C, BT['env'][0])
    e = BT['env']; ix = lambda n: e[IX[n] - 1]

    if tk_c0(ix('t')).real < 0: return SVC2(C, BT['env'][0], neg(ix('t')), neg(ix('it')), False)
    return SVC2(C, BT['env'][0], ix('t'), ix('it'), False)


def sgm(S, a): return S.sgm(a) if isinstance(S, SVC2) else a[0]


ZS = {'N': tau6 * z, 'F': z, 'Up': V(NB), 'Um': V(NB)}

