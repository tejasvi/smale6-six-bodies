"""Certificates in the chart (q, w, p): six families of roots, the family boxes and the eleven scale checks as in the lemma that uses them."""
import sys
import json
from fractions import Fraction as Fr
import mpmath as mp
import chart_s as g1
cm = g1.cm
gk = cm.gk
SC, S3C, S3H = cm.SC, cm.S3C, cm.S3H
cst, var, add, sub, mul, conj = cm.cst, cm.var, cm.add, cm.sub, cm.mul, cm.conj
yv, pv, cube = cm.yv, cm.pv, cm.cube
ONE = cst(SC, 0)
TWO = cst(2 * SC, 0)
THREE = cst(3 * SC, 0)
mp.mp.dps = 60


def neg(e):
    return sub(cst(0, 0), e)


def nsqe(e):
    return mul(e, conj(e))


def ceval(e, env):
    t = e[0]
    if t == 'cst':
        return mp.mpc(e[1], e[2]) / SC
    if t == 'var':
        return env[e[1]]
    if t == 'add':
        return ceval(e[1], env) + ceval(e[2], env)
    if t == 'sub':
        return ceval(e[1], env) - ceval(e[2], env)
    if t == 'mul':
        return ceval(e[1], env) * ceval(e[2], env)
    if t == 'conj':
        return mp.conj(ceval(e[1], env))
    raise ValueError(t)


# ---------- R'(sig): params 0 = q', 1 = w, 2 = alpha; unknowns Y0, Y1, E2, E3
def rp_parts(sig):
    qp, w, al = pv(0), pv(1), pv(2)
    W = mul(w, mul(w, w))
    ep = sub(sub(ONE, al), W) if sig < 0 else add(sub(W, ONE), al)
    q2 = mul(qp, qp)
    k = mul(q2, W)
    Y0, Y1, E2, E3 = yv(0), yv(1), yv(2), yv(3)
    Y2 = sub(mul(k, E2), Y1)
    Y3 = sub(mul(k, E3), Y1) if sig < 0 else add(Y1, mul(k, E3))
    return qp, w, al, W, ep, q2, k, Y0, Y1, E2, E3, Y2, Y3


def FRs(sig, A, B):
    qp, w, al, W, ep, q2, k, Y0, Y1, E2, E3, Y2, Y3 = rp_parts(sig)
    s1 = ONE if sig > 0 else neg(ONE)
    return [sub(sub(mul(Y0, Y0), Y1), mul(q2, add(mul(al, E2), mul(ep, E3)))),
            sub(sub(mul(Y1, Y1), Y0), mul(k, add(mul(al, Y2), mul(mul(A, ep), Y3)))),
            sub(mul(E2, add(mul(neg(TWO), Y1), mul(k, E2))), sub(add(Y1, mul(mul(B, ep), Y3)), add(mul(al, Y2), mul(mul(A, ep), Y3)))),
            sub(mul(E3, add(mul(mul(TWO, s1), Y1), mul(k, E3))), sub(add(mul(A, Y1), mul(mul(B, al), Y2)), add(mul(al, Y2), mul(mul(A, ep), Y3))))]


def gRs(sig):
    qp, w, al, W, ep, q2, k, Y0, Y1, E2, E3, Y2, Y3 = rp_parts(sig)
    s1 = ONE if sig > 0 else neg(ONE)
    q4 = mul(q2, q2)
    q6 = mul(q4, q2)
    t1 = add(cube(Y0), cube(Y1))
    t2 = mul(mul(THREE, q2), mul(mul(Y1, Y1), add(mul(al, E2), mul(ep, E3))))
    t3 = mul(mul(mul(THREE, q4), mul(W, Y1)), add(mul(neg(al), mul(E2, E2)), mul(mul(s1, ep), mul(E3, E3))))
    t4 = mul(mul(q6, mul(W, W)), add(mul(al, cube(E2)), mul(ep, cube(E3))))
    return add(add(add(t1, t2), t3), t4)


# ---------- H''(sig): params 0 = q', 1 = W, 2 = alpha; unknowns T, G0, G1, G2
def hp_parts(sig):
    qp, W, al = pv(0), pv(1), pv(2)
    ep = sub(sub(ONE, al), W) if sig < 0 else add(sub(W, ONE), al)
    s1 = ONE if sig > 0 else neg(ONE)
    T, G0, G1, G2 = yv(0), yv(1), yv(2), yv(3)
    Z3 = mul(al, T)
    Z1 = add(mul(mul(s1, sub(ONE, W)), T), mul(W, G1))
    Z2 = add(mul(mul(neg(s1), al), T), mul(W, G2))
    Z0 = add(mul(mul(al, al), mul(T, T)), mul(W, G0))
    q2 = mul(qp, qp)
    q6 = mul(mul(q2, q2), q2)
    return qp, W, al, ep, s1, T, G0, G1, G2, Z0, Z1, Z2, Z3, q6


def FHs(sig, A, B):
    qp, W, al, ep, s1, T, G0, G1, G2, Z0, Z1, Z2, Z3, q6 = hp_parts(sig)
    a2 = mul(al, al)
    return [sub(mul(mul(q6, a2), mul(Z0, Z0)), add(G1, G2)),
            sub(sub(add(add(mul(mul(sub(W, TWO), a2), mul(T, T)), mul(mul(mul(mul(TWO, s1), a2), sub(ONE, W)), mul(T, G1))),
                        mul(mul(a2, W), mul(G1, G1))), G0), add(Z2, mul(mul(A, ep), T))),
            sub(sub(add(mul(mul(mul(neg(TWO), s1), al), mul(T, G2)), mul(W, mul(G2, G2))), G0), add(Z1, mul(mul(B, ep), T))),
            sub(neg(G0), add(mul(A, Z1), mul(B, Z2)))]


def gHs(sig):
    qp, W, al, ep, s1, T, G0, G1, G2, Z0, Z1, Z2, Z3, q6 = hp_parts(sig)
    a2 = mul(al, al)
    omW = sub(ONE, W)
    terms = [mul(mul(q6, a2), cube(Z0)),
             mul(mul(mul(s1, a2), cube(T)), mul(omW, sub(W, TWO))),
             mul(mul(mul(THREE, a2), mul(omW, omW)), mul(mul(T, T), G1)),
             mul(mul(mul(mul(THREE, s1), a2), mul(omW, W)), mul(T, mul(G1, G1))),
             mul(mul(a2, mul(W, W)), cube(G1)),
             mul(mul(THREE, a2), mul(mul(T, T), G2)),
             mul(mul(mul(mul(neg(THREE), s1), al), W), mul(T, mul(G2, G2))),
             mul(mul(W, W), cube(G2))]
    out = terms[0]
    for t_ in terms[1:]:
        out = add(out, t_)
    return out


def jac(F, env, idx, h=mp.mpf(10) ** -30):
    """numeric derivative matrix d F_i / d env[t] for t in idx"""
    M = mp.matrix(len(F), len(idx))
    f0 = [ceval(Fi, env) for Fi in F]
    for c_, t in enumerate(idx):
        e2 = dict(env)
        e2[t] = env[t] + h
        for i, Fi in enumerate(F):
            M[i, c_] = (ceval(Fi, e2) - f0[i]) / h
    return M


def newtonCE(F, envp, u, it=100):
    u = [mp.mpc(x) for x in u]
    for _ in range(it):
        env = dict(envp)
        for j in range(4):
            env[4 + j] = u[j]
        f = mp.matrix([ceval(Fi, env) for Fi in F])
        J = jac(F, env, [4, 5, 6, 7])
        st = mp.lu_solve(J, -f)
        u = [u[j] + st[j] for j in range(4)]
        if mp.norm(st) < mp.mpf(10) ** -50 * (1 + max(abs(x) for x in u)):
            break
    return u


def box_ints(lo, hi):
    """outer box: centre floor, half-width ceil + 1 (scale SC)"""
    m = (lo + hi) / 2 * SC
    c = m.numerator // m.denominator
    hw = (hi - lo) / 2 * SC
    h = -((-hw.numerator) // hw.denominator) + 2
    return c, h


def fam_box(rngs):
    pc, h = [], []
    for lo, hi in rngs:
        c, hh = box_ints(Fr(lo), Fr(hi))
        pc.append(c)
        h.append(hh)
    return pc + [S3C], h + [S3H]


def envp_of(pc):
    e = {t: mp.mpf(pc[t]) / SC for t in range(3)}
    e[3] = mp.mpf(S3C) / SC
    return e


def family_records(name, F, gce, pc, h, sols, extras, info):
    """kit records for the given numeric solutions; extras: list of CE (posG checks)"""
    sl = [[gk.slope3(F[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    envp = envp_of(pc)
    out = []
    for u in sols:
        env = dict(envp)
        for j in range(4):
            env[4 + j] = u[j]
        Jc = jac(F, env, [4, 5, 6, 7])
        Fp = jac(F, env, [0, 1, 2, 3])
        D = {'k': 4, 'n': 4, 'F': F, 'pc': list(pc), 'h': list(h)}
        def kf(y, gce=gce, envp=envp):
            e2 = dict(envp)
            for j in range(4):
                e2[4 + j] = y[j]
            g = ceval(gce, e2)
            cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), gce), ('g', cr, ci)
        try:
            rec = cm.record(D, mp.matrix(u), Jc, Fp, sl, kf, extras)
        except Exception as ex:
            info['ok'] = False
            info['msg'].append('%s record exception %s' % (name, str(ex)[:100]))
            return out
        if not (rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill'] and all(rec['extra'])):
            info['ok'] = False
            info['msg'].append('%s fails %s' % (name, json.dumps({k_: rec[k_] for k_ in ('tune', 'kcheckA', 'zinvOK', 'nzA', 'kill', 'extra', 'rmax')})))
        out.append((D, rec, u))
    for i1 in range(len(out)):
        for i2 in range(i1 + 1, len(out)):
            if not cm.disjA(out[i1][0], out[i2][0]):
                info['ok'] = False
                info['msg'].append('%s disjA %d %d' % (name, i1, i2))
    return out


def build_w(cname, Q0, Q1, W0, W1, P0, P1):
    """master box q' in [Q0, Q1], w in [W0, W1], wp in [P0, P1] (rationals); returns info"""
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cname]
    s3 = mp.mpf(S3C) / SC
    A, B, dA, dB = cm.coef(cname, s3)
    info = {'class': cname, 'ok': True, 'msg': []}
    wa = max(abs(W0), abs(W1))
    al_lo, al_hi = 1 - (W1 ** 3 + P1 ** 3) / 2, 1 - (W0 ** 3 + P0 ** 3) / 2
    ep_hi = (P1 ** 3 - W0 ** 3) / 2
    epl = max(Fr(0), (P0 ** 3 - W1 ** 3) / 2)
    assert al_lo > 0, 'al_lo <= 0'
    s_hi = Q1 * wa ** 2
    BX = {'Rm': [(Q0, Q1), (W0, W1), (al_lo, al_hi)], 'Rp': [(Fr(0), Q1), (P0, P1), (al_lo, al_hi)],
         'Hm': [(Q0, Q1), (W0 ** 3, W1 ** 3), (al_lo, al_hi)], 'Hp': [(Fr(0), Q1), (P0 ** 3, P1 ** 3), (al_lo, al_hi)],
         'R+': [(Fr(0), s_hi), (al_lo, al_hi), (epl, ep_hi)], 'E': [(Fr(0), s_hi ** 3), (al_lo, al_hi), (epl / al_hi, ep_hi / al_lo)]}
    boxes = {k_: fam_box(v_) for k_, v_ in BX.items()}
    info['B'] = BX
    info['master'] = {'q0': Q0, 'q1': Q1, 'w0': W0, 'w1': W1, 'p0': P0, 'p1': P1, 'wa': wa, 'alo': al_lo, 'ahi': al_hi, 'ehi': ep_hi, 'epl': epl}
    info['boxes'] = {k_: [float(Fr(v_, SC)) for v_ in b[0][:3]] for k_, b in boxes.items()}
    res = {}
    # R'(sig)
    for sig, nm in ((-1, 'Rm'), (1, 'Rp')):
        pc, h = boxes[nm]
        envp = envp_of(pc)
        qc, wc, ac = envp[0], envp[1], envp[2]
        epc = sig * (wc ** 3 - 1 + ac)
        sols = []
        for j in range(3):
            Y1 = mp.expjpi(mp.mpf(2) * j / 3)
            u = [Y1 ** 2, Y1, -(1 + ac + sig * (B - A) * epc) / 2, sig * (A + ac * (1 - B) - sig * A * epc) / 2]
            F = FRs(sig, A_ce, B_ce)
            N = 16
            for t_ in range(1, N + 1):
                e2 = dict(envp)
                e2[0] = qc * t_ / N
                u = newtonCE(F, e2, u)
            sols.append(u)
        F = FRs(sig, A_ce, B_ce)
        qp, w, al, W, ep, q2, k, Y0, Y1c, E2, E3, Y2, Y3 = rp_parts(sig)
        bR = int(mp.nint(SC * min(abs(u[0]) for u in sols) ** 2 / 4))
        sgn12 = sub(nsqe(sub(mul(TWO, Y1c), mul(k, E2))), nsqe(mul(k, E2)))      # |x1 - x2| > |x1 + x2|
        if sig < 0:
            sgn13 = sub(nsqe(sub(mul(TWO, Y1c), mul(k, E3))), nsqe(mul(k, E3)))  # |x1 - x3| > |x1 + x3|
        else:
            sgn13 = sub(nsqe(add(mul(TWO, Y1c), mul(k, E3))), nsqe(mul(k, E3)))  # |x1 + x3| > |x1 - x3|
        extras = [cm.lbCE(bR), sgn12, sgn13]
        res[nm] = (family_records(nm, F, gRs(sig), pc, h, sols, extras, info), {'b': bR})
    # H''(sig)
    for sig, nm in ((-1, 'Hm'), (1, 'Hp')):
        pc, h = boxes[nm]
        envp = envp_of(pc)
        qc, Wc, ac = envp[0], envp[1], envp[2]
        e00 = sig * (ac - 1)
        G2 = (A - B * ac - 1 - sig * B * e00) / (2 * ac)
        G1 = -G2
        T = (2 * sig * ac * ac * G1 + sig * (A - B * ac + ac) - A * e00) / (2 * ac * ac)
        G0 = -sig * T * (A - B * ac)
        u = [T, G0, G1, G2]
        F = FHs(sig, A_ce, B_ce)
        N = 30
        for t_ in range(1, N + 1):
            e2 = dict(envp)
            e2[0] = qc * t_ / N
            e2[1] = Wc * t_ / N
            u = newtonCE(F, e2, u)
        sols = [u]
        qp, W, al, ep, s1, Tc, G0c, G1c, G2c, Z0, Z1, Z2, Z3, q6 = hp_parts(sig)
        env = dict(envp)
        for j in range(4):
            env[4 + j] = u[j]
        z0 = abs(ceval(Z0, env))
        KH = int(mp.nint(SC * 4 * (z0 ** 2 + 1)))
        bH = int(mp.nint(SC * z0 ** 2 / 4))
        ubH = sub(cst(KH, 0), nsqe(Z0))
        lbH = sub(nsqe(Z0), cst(bH, 0))
        if sig < 0:
            sgn23 = sub(nsqe(add(Z2, Z3)), nsqe(sub(Z2, Z3)))   # x2 ~ x3
        else:
            sgn23 = sub(nsqe(sub(Z2, Z3)), nsqe(add(Z2, Z3)))   # x2 ~ -x3
        res[nm] = (family_records(nm, F, gHs(sig), pc, h, sols, [ubH, lbH, sgn23], info), {'K': KH, 'b': bH})
    # R+ (old FR, sig2 = +1 starts) at its box centre
    pc, h = boxes['R+']
    envp = envp_of(pc)
    sc_, alc, epc = envp[0], envp[1], envp[2]
    F = g1.FR(A_ce, B_ce)
    sols = []
    for s3_ in (1, -1):
        Wp = 1 + alc + s3_ * epc
        for j in range(3):
            uu = g1.cbrt_c(Wp, j)
            X = [uu * uu, uu, uu, s3_ * uu]
            X = newtonCE(F, envp, X)
            sols.append(X)
    bRR = int(mp.nint(SC * min(abs(X[0]) for X in sols) ** 2 / 4))
    sgnR = sub(nsqe(add(yv(1), yv(2))), nsqe(sub(yv(1), yv(2))))   # x2 ~ x1
    res['R+'] = (family_records('R+', F, g1.gRCE, pc, h, sols, [cm.lbCE(bRR), sgnR], info), {'b': bRR})
    # E (old FE)
    pc, h = boxes['E']
    envp = envp_of(pc)
    c3, al3, et3 = envp[0], envp[1], envp[2]
    kap = (A + B - 1) ** 2 - 4 * A * B
    solsE = []
    if abs(kap) > mp.mpf(10) ** (-20):
        Y3 = kap / 2
        Yt = [(1 - A - B) * Y3 / 2, (A - B - 1) * Y3 / 2, -(A - B + 1) * Y3 / 2, Y3]
        F = g1.FE(A_ce, B_ce)
        N = 24
        for t_ in range(1, N + 1):
            e2 = dict(envp)
            e2[1] = al3 * t_ / N
            e2[2] = et3 * t_ / N
            Yt = newtonCE(F, e2, Yt)
        solsE = [Yt]
    F = g1.FE(A_ce, B_ce)
    KE = int(mp.nint(SC * 4 * ((max(abs(Y[0]) for Y in solsE) if solsE else 1) ** 2 + 1)))
    res['E'] = (family_records('E', F, g1.gECE, pc, h, solsE, [cm.ubCE(KE)], info), {'K': KE})
    want = 14 if singular else 15
    n = sum(len(v[0]) for v in res.values())
    if n != want:
        info['ok'] = False
        info['msg'].append('count %d != %d' % (n, want))
    # the eleven Lean scale checks (EP1G1.WChart.classCensusAll_wbox c1 .. c11): K N^4 <= D^4 b with X = N / D exact
    KHm, KHp = res['Hm'][1]['K'], res['Hp'][1]['K']
    bHm, bHp = res['Hm'][1]['b'], res['Hp'][1]['b']
    bRm, bRp, bP = res['Rm'][1]['b'], res['Rp'][1]['b'], res['R+'][1]['b']
    KE = res['E'][1]['K']
    X = {'X1': Q1 ** 2 * wa * al_hi, 'X3': ep_hi * (Q1 * wa ** 2) ** 2, 'X4': Q1 ** 2 * al_hi, 'X8': ep_hi * Q1 ** 2 * wa ** 3,
         'X10': ep_hi * wa ** 3 / al_lo, 'X11': ep_hi * P1 ** 3 / al_lo}
    def ck(K, x, b):
        return K * x.numerator ** 4 <= x.denominator ** 4 * b
    seps = {'c1': ck(KHm, X['X1'], bP), 'c2': ck(KHp, X['X1'], bP), 'c3': ck(KE, X['X3'], bP), 'c4': ck(KHm, X['X4'], bRm),
            'c5': ck(KHp, X['X4'], bRm), 'c6': ck(KHm, X['X4'], bRp), 'c7': ck(KHp, X['X4'], bRp), 'c8': ck(KE, X['X8'], bRm),
            'c9': ck(KE, X['X8'], bRp), 'c10': ck(KE, X['X10'], bHm), 'c11': ck(KE, X['X11'], bHp)}
    for k_, v_ in seps.items():
        if not v_:
            info['ok'] = False
            info['msg'].append('scale %s fails' % k_)
    if min(bP, bRm, bRp, bHm, bHp) < 0:
        info['ok'] = False
        info['msg'].append('negative lower bound')
    info['lean'] = {'X': X, 'bounds': {'bP': bP, 'bRm': bRm, 'bRp': bRp, 'KHm': KHm, 'bHm': bHm, 'KHp': KHp, 'bHp': bHp, 'KE': KE},
                    'boxes': boxes}
    info['n'] = n
    return info, res
