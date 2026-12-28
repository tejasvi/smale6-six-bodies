import treep_v1 as TP

conj_ = lambda M: (M[0], -M[1], M[2], M[3])

def sub_c(ly, M, P):
    r, i = TP.subst(ly, (M[0], 0, M[2], 0), P), TP.subst(ly, (M[1], 0, M[2], 0), P)
    return r[0], i[0], r[2] + i[2], M[3] + r[3] + i[3]

def killf(X, ly, ch, f, pins, kl, kh, kd):
    R, KL = X.R, X.KL

    def pos(M):
        c0 = KL.dig0(ly, M[0])
        D = R.cm_sub((c0, 0, abs(c0), 0), (M[0], 0, M[2], M[3]))
        return D[2] < ly.HALF and KL.hiv(ly, D) < max(c0, 0)
    if kd in (1, 2, 3, 4):
        prog, KO = next(v for k_, v in X.PDA.kp.items() if k_[0] == ch)
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return False
        N, L = R.node_at(res, KO[0]), R.node_at(res, KO[1])
    if kd in (2, 3):
        (a_, oa), (b_, ob) = R.cm_mul(ly, N, conj_(N)), R.cm_mul(ly, L, conj_(L))
        if not (oa and ob):
            return False
        if kd == 2:
            return pos(R.cm_sub(R.cm_smul(kl * kl, b_), R.cm_smul(1 << 20, a_)))
        return kh > 0 and pos(R.cm_sub(R.cm_smul(1 << 20, a_), R.cm_smul(kh * kh, b_)))
    if kd == 1:
        M, ok = R.cm_mul(ly, N, conj_(L))
        return bool(ok and KL.lo_ok(ly, (M[1], 0, M[2], M[3]), 1))
    hp, ho = X.KH.program(ch)
    res, ok = R.eval_prog(ly, hp, f, pins, [])
    if not ok:
        return False
    p5, ok = R.cm_mul(ly, R.node_at(res, ho[1]), conj_(R.node_at(res, ho[0])))
    if not ok:
        return False
    if kd == 0:
        return bool(KL.lo_ok(ly, (p5[1], 0, p5[2], p5[3]), 1))
    p4, ok = R.cm_mul(ly, N, conj_(L))
    if not ok:
        return False
    w, ok = R.cm_mul(ly, p5, p4)
    return bool(ok and pos(R.cm_neg(w)))

def tree8(X, c, ch, cen, rad, t):
    ly, R = c['ly'], X.R
    fs = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
    if not any(k_[0] == ch for k_ in X.PDA.kp):
        X.PDA.qkill(ch, cen, rad, c['PINS'], c['kl'], c['kh'])

    def rec(t, P):
        if t[0] == 'leaf':
            d = t[1]
            return killf(X, ly, ch, [sub_c(ly, M, P) for M in fs], [sub_c(ly, M, P) for M in c['PINS']], d[3], d[6], d[0])
        return rec(t[1], TP.half(P, t[0], -1)) and rec(t[2], TP.half(P, t[0], 1))
    return rec(t, TP.TOP)
