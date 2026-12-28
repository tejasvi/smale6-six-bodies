"""One leaf: the centre by Newton steps, the quadratic prediction, the inverse matrix, the radii, and the test of the box."""
import linear
import numpy as np
import phase as CK2
import values as E
import models as G
import newton as P
import quadratic as Q4
SC = G.SC
CH, DR, DC = ('Cmm', 6, 6)
KILL_PRIMARY = {1: 0, -1: 5}
SEAM_R2 = 3.0


def check_box(B):
    if B.killKind != 5:
        return G.check_fold_box_exact(B)
    B.killKind = 99
    try:
        ok, rsn, info = G.check_fold_box_exact(B)
    finally:
        B.killKind = 5
    if rsn != 'kk_bad':
        return (False, rsn, info)
    x2q = G.IQuad4.varU(B.xMid, B.xHw)
    sq = G.IQuad4.varV(B.sMid, B.sHw)
    zc = G.insertAt7(B.dc, G.IQuad4.cvarAB(B.qReMid, B.qReHw, B.qImMid, B.qImHw), [B.zPred[i].withErr(B.zPred[i].e + G.ce(B.rc * B.sc[i], SC)) for i in range(6)])
    return (True, 'ok', info) if CK2.cap2_kill_Q4(zc, x2q, sq) else (False, 'capKill', info)


def build(dr, dc, z_seed, xLo, xHi, sLo, sHi, qReLo, qReHi, qImLo, qImHi, kill_kind, need_nz, weights, rt_mult=40.0, rt_floor=1e-06):
    to_sc_round = G.to_sc_round
    IQuad4 = G.IQuad4
    xMid, xHw = ((xLo + xHi) // 2, (xHi - xLo) // 2)
    sMid, sHw = ((sLo + sHi) // 2, (sHi - sLo) // 2)
    qReMid, qReHw = ((qReLo + qReHi) // 2, (qReHi - qReLo) // 2)
    qImMid, qImHw = ((qImLo + qImHi) // 2, (qImHi - qImLo) // 2)
    xc, hx = (xMid / SC, xHw / SC)
    sc_p, hs = (sMid / SC, sHw / SC)
    rc_re, hr = (qReMid / SC, qReHw / SC)
    rc_im, hi = (qImMid / SC, qImHw / SC)
    zc_dc = complex(rc_re, rc_im)
    keep_r = [r for r in range(7) if r != dr]
    keep_c = [c for c in range(7) if c != dc]
    zm, ok = P.newton6(CH, z_seed, xc, sc_p, dr, dc, zc_dc)
    if not ok:
        return (None, 'newton6', {}, z_seed)
    _, J0, _ = E.fj_float(CH, zm, (xc, sc_p))
    try:
        Y6_f = np.array(linear.inverse(J0[np.ix_(keep_r, keep_c)].tolist(), linear.FORM))
    except ZeroDivisionError:
        return (None, 'singJ6', {}, zm)
    x2_q = Q4.Quad4.var(1, xc, hx)
    s_q = Q4.Quad4.var(2, sc_p, hs)
    z_q = [Q4.Quad4.const(zm[k]) for k in range(7)]
    z_q[dc] = Q4.Quad4.cvar(zc_dc, hr, hi)
    for _ in range(2):
        Fq, _, _ = E.FJ[CH](z_q, (x2_q, s_q), 1j, lambda p, q: p / q)
        for i in range(6):
            corr = np.zeros(15, dtype=np.complex128)
            for m in range(6):
                corr += Y6_f[i, m] * Fq[keep_r[m]].c
            z_q[keep_c[i]] = Q4.Quad4(z_q[keep_c[i]].c - corr, 0.0)
    zPred_i = [IQuad4(tuple(((to_sc_round(z_q[c].c[m].real), to_sc_round(z_q[c].c[m].imag)) for m in range(15))), 0) for c in keep_c]
    Y6_i = [[(to_sc_round(Y6_f[i, j].real), to_sc_round(Y6_f[i, j].imag)) for j in range(6)] for i in range(6)]
    sc_i = [max(to_sc_round(v), 1) for v in weights]
    x2q_i = IQuad4.varU(xMid, xHw)
    sq_i = IQuad4.varV(sMid, sHw)
    zPred7_i = G.insertAt7(dc, IQuad4.cvarAB(qReMid, qReHw, qImMid, qImHw), zPred_i)
    Fq_i = G.evalDiagF_Q4(CH, zPred7_i, x2q_i, sq_i)
    F6_i = G.dropAt7(dr, Fq_i)
    alpha_i = 0
    for i in range(6):
        rowY = Y6_i[i]
        t = [G.q4_scaleC80(rowY[m], F6_i[m]) for m in range(6)]
        acc = G.q4_add(G.q4_add(G.q4_add(t[0], t[1]), G.q4_add(t[2], t[3])), G.q4_add(t[4], t[5]))
        alpha_i = max(alpha_i, G.ce(acc.absUb() * SC, sc_i[i]))
    alpha_f = alpha_i / SC
    rc_f = max(3.5 * alpha_f + 1e-11, 1e-10)
    r2w = max((zPred_i[i].rad2() / sc_i[i] for i in range(6)))
    best_fail = ('init', {})
    for rt_cand in [max(rt_mult * alpha_f + rt_floor, 3.0 * rc_f, SEAM_R2 * r2w)]:
        B = G.FoldBox(CH, dr, dc, xMid, xHw, sMid, sHw, qReMid, qReHw, qImMid, qImHw, zPred_i, Y6_i, to_sc_round(rc_f), to_sc_round(rt_cand), sc_i, kill_kind, need_nz)
        ok_b, rsn, info = check_box(B)
        if ok_b:
            return (B, 'ok', info, zm)
        best_fail = (rsn, info)
    return (None, best_fail[0], best_fail[1], zm)


def make(sign, seed, box, weights):
    """the leaf over the box; the first test for the sign of the masses, then the second, then the dropped equation is not zero"""
    xLo, xHi, sLo, sHi, rl, rh, il, ih = box
    kind = KILL_PRIMARY[sign]
    B, rsn, info, zm = build(DR, DC, seed, xLo, xHi, sLo, sHi, rl, rh, il, ih, kind, False, weights)
    if B is None and rsn == 'capKill':
        B, rsn1, info, z1 = build(DR, DC, seed, xLo, xHi, sLo, sHi, rl, rh, il, ih, 0, False, weights)
    if B is None and rsn in ('obsKill', 'capKill'):
        B, rsn2, info, z2 = build(DR, DC, seed, xLo, xHi, sLo, sHi, rl, rh, il, ih, 2, True, weights)
    return B


def centre(seed, box):
    """the point over the middle of the box: start for the two halves"""
    xLo, xHi, sLo, sHi, rl, rh, il, ih = box
    z, ok = P.newton6(CH, seed, (xLo + xHi) // 2 / SC, (sLo + sHi) // 2 / SC, DR, DC, complex((rl + rh) // 2 / SC, (il + ih) // 2 / SC))
    return z if ok else seed
