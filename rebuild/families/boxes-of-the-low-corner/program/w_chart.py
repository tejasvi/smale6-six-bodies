"""Part 2, the equations in the chart (q, w, p): the families FRs and FHs with their two signs, Newton's method for expressions, and family_records:
the records of all zeros of a family with their tests."""
from fractions import Fraction as Fr
import mpmath as mp
import json
import old_chart as g1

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
