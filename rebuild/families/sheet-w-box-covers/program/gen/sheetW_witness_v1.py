import math
import os
import sys
import numpy as np
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import run_sheetW_bf2_complete_v3 as v3
from sheetW_btree_core_v1 import S64, B, ZERO_PACK, pack_s, pack_poly, box_geom_exact

def _tm_eval_at_zero(tm):
    return tm.c[0]

def _newton_poly_tm2(coeffs_tm, z0, n_iter=3):
    N = len(z0)
    d0 = np.zeros(N, dtype=np.complex128)
    for k in range(1, len(coeffs_tm)):
        d0 = d0 + k * coeffs_tm[k].c[0] * z0 ** (k - 1)
    zc = z0.copy()
    for _ in range(4):
        fv = np.zeros(N, dtype=np.complex128)
        dv = np.zeros(N, dtype=np.complex128)
        for k in range(len(coeffs_tm)):
            fv = fv + coeffs_tm[k].c[0] * zc ** k
            if k >= 1:
                dv = dv + k * coeffs_tm[k].c[0] * zc ** (k - 1)
        ok_d = np.abs(dv) > 1e-12
        zc = np.where(ok_d, zc - fv / np.where(ok_d, dv, 1.0), zc)
    dv = np.zeros(N, dtype=np.complex128)
    for k in range(1, len(coeffs_tm)):
        dv = dv + k * coeffs_tm[k].c[0] * zc ** (k - 1)
    ok_d = np.abs(dv) > 1e-12
    Y = np.where(ok_d, 1.0 / np.where(ok_d, dv, 1.0), 0.0)
    tm_z, ok = v3.tm_root_quad(coeffs_tm, zc, Y)
    return (tm_z, zc, Y, ok & ok_d)

def _tm_inv_wit(A):
    invA, ok = v3.tm_inv_quad(A)
    ac0 = A.c[0]
    ok2 = ok & (np.abs(ac0) > 1e-12)
    Y = np.where(ok2, 1.0 / np.where(ok2, ac0, 1.0), 0.0)
    return (invA, Y, ok2)

def _tm_sqrt_wit(A):
    ac0 = A.c[0]
    z0 = np.sqrt(ac0)
    ok0 = np.abs(z0) > 1e-12
    Y = np.where(ok0, 1.0 / np.where(ok0, 2.0 * z0, 1.0), 0.0)
    zero = v3.tm_const(0.0, len(ac0))
    one = v3.tm_const(1.0, len(ac0))
    z_tm, ok = v3.tm_root_quad([v3.tm_neg(A), zero, one], z0, Y)
    return (z_tm, Y, ok & ok0)

def _solve_W_wit(x2, s3, x2c, s3c):
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = v3.solve_W_tm2(x2, s3, x2c, s3c)
    c4_0 = x2c ** 3 * s3c ** 12
    c3_0 = 2.0 * x2c ** 3 * s3c ** 9
    c2_0 = x2c ** 3 * s3c ** 6 + s3c ** 6 + 1.0
    c1_0 = 2.0 * s3c ** 3
    dW = 4.0 * c4_0 * W0 ** 3 + 3.0 * c3_0 * W0 ** 2 + 2.0 * c2_0 * W0 + c1_0
    ok_d = okW & (np.abs(dW) > 1e-12)
    yw0 = np.where(ok_d, 1.0 / np.where(ok_d, dW, 1.0), 0.0)
    return (W, yw0, ok_d, (x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23))

def _solve_dQ_wit(M, W_fac, P3m1, a_tm, a2_tm):
    N = len(M.c[0])
    c0 = v3.tm_neg(v3.tm_mul(W_fac, P3m1))
    c1 = v3.tm_sc(M, 3.0)
    ma = v3.tm_mul(M, a_tm)
    c2 = v3.tm_sc(ma, 3.0)
    c3 = v3.tm_mul(M, a2_tm)
    Mc = M.c[0]
    wc = W_fac.c[0]
    pc = P3m1.c[0]
    ac = a_tm.c[0]
    okM = np.abs(Mc) > 1e-12
    rhs = np.where(okM, wc * pc / np.where(okM, Mc, 1.0), 0.0)
    q1 = (1.0 + ac * rhs) ** (1.0 / 3.0)
    z0 = np.where(np.abs(ac) > 1e-05, (q1 - 1.0) / np.where(np.abs(ac) > 1e-05, ac, 1.0), rhs / 3.0)
    dQ, zc, Y, ok = _newton_poly_tm2([c0, c1, c2, c3], z0)
    return (dQ, Y, ok & okM)

def _solve_Q0_wit(M, rq):
    N = len(M.c[0])
    zero = v3.tm_const(0.0, N)
    Mc = M.c[0]
    rqc = rq.c[0]
    okM = np.abs(Mc) > 1e-12
    q0 = np.where(okM, (rqc / np.where(okM, Mc, 1.0)) ** (1.0 / 3.0), 0.0)
    okq = okM & (np.abs(q0) > 1e-06)
    Q0, zc, Y, ok = _newton_poly_tm2([v3.tm_neg(rq), zero, zero, M], q0)
    return (Q0, Y, ok & okq)

def _build_ucorner_base_wits(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    urc = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    urr = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    uic = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    uir = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    ur = v3.tm_var(1, urc.astype(complex), urr.astype(complex))
    ui = v3.tm_var(2, uic.astype(complex), uir.astype(complex))
    one = v3.tm_const(1.0, N)
    R = v3.tm_add(v3.tm_mul(ur, ur), v3.tm_mul(ui, ui))
    R2 = v3.tm_mul(R, R)
    num_x2 = v3.tm_mul(R, v3.tm_sub(one, v3.tm_mul(R, ur)))
    den_x2 = v3.tm_sub(R2, ur)
    inv_den, y_d1, ok1 = _tm_inv_wit(den_x2)
    x2 = v3.tm_mul(num_x2, inv_den)
    u = v3.tm_add(ur, v3.tm_mul(v3.tm_const(1j, N), ui))
    u2 = v3.tm_mul(u, u)
    inv_num, y_d2, ok2 = _tm_inv_wit(num_x2)
    inv_u2, y_u2, ok3 = _tm_inv_wit(u2)
    mu2 = v3.tm_mul(den_x2, inv_num)
    one_p = v3.tm_add(one, v3.tm_mul(mu2, u))
    mu3_3 = v3.tm_neg(v3.tm_mul(v3.tm_mul(v3.tm_add(u2, mu2), v3.tm_mul(one_p, one_p)), inv_u2))
    mu3_3_r = v3.TM2(mu3_3.c.real.astype(complex), mu3_3.rem.copy())
    m3c0 = np.maximum(mu3_3_r.c[0].real, 1e-12) ** (1.0 / 3.0)
    y_m3 = 1.0 / (3.0 * m3c0 * m3c0)
    zero = v3.tm_const(0.0, N)
    mu3, ok4 = v3.tm_root_quad([v3.tm_neg(mu3_3_r), zero, zero, one], m3c0.astype(complex), y_m3.astype(complex))
    inv_mu3, y_im3, ok5 = _tm_inv_wit(mu3)
    ok_all = ok1 & ok2 & ok3 & ok4 & ok5
    x3 = v3.tm_mul(mu2, inv_mu3)
    mu3_2 = v3.tm_mul(mu3, mu3)
    s33W = v3.tm_mul(u, mu3)
    M = v3.tm_add(one, s33W)
    W = v3.tm_mul(v3.tm_mul(u, x2), v3.tm_mul(mu3, mu3))
    base_certs = []
    for i in range(N):
        g = geoms[i]
        d1r, d1i = pack_poly(inv_den.c[:, i]) if ok1[i] else (ZERO_PACK, ZERO_PACK)
        d2r, d2i = pack_poly(inv_num.c[:, i]) if ok2[i] else (ZERO_PACK, ZERO_PACK)
        u2r, u2i = pack_poly(inv_u2.c[:, i]) if ok3[i] else (ZERO_PACK, ZERO_PACK)
        m3r, m3i = pack_poly(mu3.c[:, i]) if ok4[i] else (ZERO_PACK, ZERO_PACK)
        im3r, im3i = pack_poly(inv_mu3.c[:, i]) if ok5[i] else (ZERO_PACK, ZERO_PACK)
        base_certs.append(dict(urm=g[0], urr=g[1], uim=g[2], uir=g[3], emode=0, id1re=d1r, id1im=d1i, id1yr=pack_s(y_d1[i].real) if ok1[i] else B, id1yi=pack_s(y_d1[i].imag) if ok1[i] else B, id2re=d2r, id2im=d2i, id2yr=pack_s(y_d2[i].real) if ok2[i] else B, id2yi=pack_s(y_d2[i].imag) if ok2[i] else B, iu2re=u2r, iu2im=u2i, iu2yr=pack_s(y_u2[i].real) if ok3[i] else B, iu2yi=pack_s(y_u2[i].imag) if ok3[i] else B, m3re=m3r, m3im=m3i, m3yr=pack_s(y_m3[i]) if ok4[i] else B, m3yi=B, im3re=im3r, im3im=im3i, im3yr=pack_s(y_im3[i].real) if ok5[i] else B, im3yi=pack_s(y_im3[i].imag) if ok5[i] else B))
    s33W_exact = v3.tm_mul(u, mu2)
    M_exact = v3.tm_add(one, s33W_exact)
    return (geoms, base_certs, dict(u=u, u2=u2, x2=x2, x3=x3, mu2=mu2, mu3=mu3, inv_mu3=inv_mu3, s33W=s33W_exact, M=M_exact, ok1=ok1, ok_all=ok_all))

def _ubase_fields(ub):
    return [ub['urm'], ub['urr'], ub['uim'], ub['uir'], ub['emode'], ub['id1re'], ub['id1im'], ub['id1yr'], ub['id1yi'], ub['id2re'], ub['id2im'], ub['id2yr'], ub['id2yi'], ub['iu2re'], ub['iu2im'], ub['iu2yr'], ub['iu2yi'], ub['m3re'], ub['m3im'], ub['m3yr'], ub['m3yi'], ub['im3re'], ub['im3im'], ub['im3yr'], ub['im3yi']]

def fast_eval_B8(lo, hi):
    return v3.eval_B8_WINF_ANN(lo[:, :2], hi[:, :2])

def build_wit_B8(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    W, yw, okW, (_, _, _, s3_3, _, _, _) = _solve_W_wit(x2, s3, x2c, s3c)
    one = v3.tm_const(1.0, N)
    Xi = v3.TM2(np.zeros((10, N), dtype=np.complex128), np.full(N, 1.0 / 16.0))
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    rqs = v3.tm_add(v3.tm_pow(Xi, 3), W)
    Qs0, yq, okQ = _solve_Q0_wit(M, rqs)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okQ[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        qre, qim = pack_poly(Qs0.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirad=S64 // 16, trad=S64 // 8, wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qre=qre, qim=qim, yqr=pack_s(yq[i].real), yqi=pack_s(yq[i].imag))
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'xirad', 'trad', 'wre', 'wim', 'ywr', 'ywi', 'qre', 'qim', 'yqr', 'yqi']]
        qlines.append('B8 ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B6SM(lo, hi):
    lo3 = np.column_stack([lo[:, 0], lo[:, 2], lo[:, 3]])
    hi3 = np.column_stack([hi[:, 0], hi[:, 2], hi[:, 3]])
    return v3.eval_B6_WMID_smallPi(lo3, hi3)

def build_wit_B6SM(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    zrc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    zic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    zrad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    Z = v3.tm_var(3, zrc + 1j * zic, zrad_f.astype(complex))
    Pi = v3.TM2(np.zeros((10, N), dtype=np.complex128), np.full(N, 1.0 / 8.0))
    s3 = v3.tm_mul(Z, Pi)
    s3c = np.zeros(N, dtype=np.float64)
    W, yw, okW, _ = _solve_W_wit(x2, s3, x2c, s3c)
    one = v3.tm_const(1.0, N)
    s3_3 = v3.tm_pow(s3, 3)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    Pi3 = v3.tm_pow(Pi, 3)
    Z3 = v3.tm_pow(Z, 3)
    Z6 = v3.tm_mul(Z3, Z3)
    dQm, yd, okD = _solve_dQ_wit(M, W, v3.tm_sub(one, Pi3), Z3, Z6)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okD[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        dre, dim = pack_poly(dQm.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], zrm=g[4], zim=g[5], zrad=g[6], pirad=S64 // 8, wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), dre=dre, dim=dim, ydr=pack_s(yd[i].real), ydi=pack_s(yd[i].imag))
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 'zrm', 'zim', 'zrad', 'pirad', 'wre', 'wim', 'ywr', 'ywi', 'dre', 'dim', 'ydr', 'ydi']]
        qlines.append('B6SM ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B3P1(lo, hi):
    return v3.eval_B3_P1(lo, hi)

def build_wit_B3P1(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    eprc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    epic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    eprad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    ep = v3.tm_var(3, eprc + 1j * epic, eprad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    three = v3.tm_const(3.0, N)
    W, yw, okW, (_, _, _, s3_3, _, _, _) = _solve_W_wit(x2, s3, x2c, s3c)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    P3m1_e = v3.tm_add(three, v3.tm_mul(ep, v3.tm_add(three, ep)))
    eps3 = v3.tm_mul(ep, s3_3)
    eps3_2 = v3.tm_mul(eps3, eps3)
    dq_e, yd, okD = _solve_dQ_wit(M, W, P3m1_e, eps3, eps3_2)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okD[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        dre, dim = pack_poly(dq_e.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], eprm=g[4], epim=g[5], eprad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), dre=dre, dim=dim, ydr=pack_s(yd[i].real), ydi=pack_s(yd[i].imag), b0mode=0, m1=0, m2=0, trad=0)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'eprm', 'epim', 'eprad', 'wre', 'wim', 'ywr', 'ywi', 'dre', 'dim', 'ydr', 'ydi', 'b0mode', 'm1', 'm2', 'trad']]
        qlines.append('B3P1_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B4P1_B12(lo, hi):
    N = lo.shape[0]
    d = v3.build_u_corner_v3(lo, hi)
    if d['early_out'].all():
        return d['early_out']
    epc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rep = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + v3.R_MUL) + v3.R_TINY
    ep = v3.tm_var(3, epc, rep.astype(complex))
    one = d['one']
    three = v3.tm_const(3.0, N)
    P = v3.tm_add(one, ep)
    P3m1_e = v3.tm_add(three, v3.tm_mul(ep, v3.tm_add(three, ep)))
    ep2 = v3.tm_mul(ep, ep)
    dQ, _, okD = _solve_dQ_wit(d['M'], d['s33W'], P3m1_e, ep, ep2)
    epdQ = v3.tm_mul(ep, dQ)
    ok_b0 = d['ok_base'] & okD & (v3.tm_hi(epdQ) <= 0.48)
    small_ok = ok_b0 & (hi[:, 0] - lo[:, 0] <= 0.01) & (hi[:, 2] - lo[:, 2] <= 0.01)
    return d['early_out'] | small_ok

def build_wit_B4P1_B12(boxes):
    N = len(boxes)
    geoms, base_certs, udata = _build_ucorner_base_wits(boxes)
    eprc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    epic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    eprad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    ep = v3.tm_var(3, eprc + 1j * epic, eprad_f.astype(complex))
    three = v3.tm_const(3.0, N)
    P3m1_e = v3.tm_add(three, v3.tm_mul(ep, v3.tm_add(three, ep)))
    ep2 = v3.tm_mul(ep, ep)
    dQ, yd, okD = _solve_dQ_wit(udata['M'], udata['s33W'], P3m1_e, ep, ep2)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not udata['ok1'][i]:
            certs.append(None)
            qlines.append(None)
            continue
        if udata['ok_all'][i] and okD[i]:
            dre, dim = pack_poly(dQ.c[:, i])
            ydr, ydi = (pack_s(yd[i].real), pack_s(yd[i].imag))
        else:
            dre, dim, ydr, ydi = (ZERO_PACK, ZERO_PACK, B, B)
        c = dict(base=ub, eprm=g[4], epim=g[5], eprad=g[6], dre=dre, dim=dim, ydr=ydr, ydi=ydi, m1=0, m2=0, trad=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['eprm'], c['epim'], c['eprad'], c['dre'], c['dim'], c['ydr'], c['ydi'], 0, 0, 0]
        qlines.append('B4P1_B12_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B2(lo, hi):
    return v3.eval_B2_MAIN(lo, hi)

def build_wit_B2(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    prc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    pic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    prad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    P = v3.tm_var(3, prc + 1j * pic, prad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (_, _, _, s3_3, _, _, _) = _solve_W_wit(x2, s3, x2c, s3c)
    s33W = v3.tm_mul(s3_3, W)
    M = v3.tm_add(one, s33W)
    rq = v3.tm_add(one, v3.tm_mul(s33W, v3.tm_pow(P, 3)))
    Q0, yq, okQ = _solve_Q0_wit(M, rq)
    rq_hi = v3.tm_hi(rq)
    M_lo = v3.tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rq_hi / np.maximum(M_lo, 1e-06), 0.0)) * 1.03, 1e+30)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not okW[i]:
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        if okQ[i]:
            qre, qim = pack_poly(Q0.c[:, i])
            c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], prm=g[4], pim=g[5], prad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=0, qre=qre, qim=qim, yqr=pack_s(yq[i].real), yqi=pack_s(yq[i].imag), qrad=0, m0=0, m1=0, m2=0)
        elif qsr[i] < 0.45:
            qrad_n = int(math.ceil(qsr[i] * S64)) + 4
            c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], prm=g[4], pim=g[5], prad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=1, qre=ZERO_PACK, qim=ZERO_PACK, yqr=B, yqi=B, qrad=qrad_n, m0=0, m1=0, m2=0)
        else:
            certs.append(None)
            qlines.append(None)
            continue
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'prm', 'pim', 'prad', 'wre', 'wim', 'ywr', 'ywi', 'qmode', 'qre', 'qim', 'yqr', 'yqi', 'qrad', 'm0', 'm1', 'm2']]
        qlines.append('B2_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B1(lo, hi):
    return v3.eval_B1_R1(lo, hi)

def build_wit_B1(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    prc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    pic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    prad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    P = v3.tm_var(3, prc + 1j * pic, prad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (_, _, _, s3_3, _, s3_6, _) = _solve_W_wit(x2, s3, x2c, s3c)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    P3m1 = v3.tm_sub(v3.tm_pow(P, 3), one)
    dQ, yd, okD = _solve_dQ_wit(M, W, P3m1, s3_3, s3_6)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okD[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        dre, dim = pack_poly(dQ.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], prm=g[4], pim=g[5], prad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), dre=dre, dim=dim, ydr=pack_s(yd[i].real), ydi=pack_s(yd[i].imag), m0=4, udiff=S64, m1=0, m2=0, trad=0)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'prm', 'pim', 'prad', 'wre', 'wim', 'ywr', 'ywi', 'dre', 'dim', 'ydr', 'ydi', 'm0', 'udiff', 'm1', 'm2', 'trad']]
        qlines.append('B1_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B6OUT(lo, hi):
    return v3.eval_B6_WMID_outer_v3(lo, hi)

def build_wit_B6OUT(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    pirc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    piic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    pirad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    Pi = v3.tm_var(3, pirc + 1j * piic, pirad_f.astype(complex))
    inv_Pi, yip, okI = _tm_inv_wit(Pi)
    W, yw, okW, (_, _, _, s3_3, _, _, _) = _solve_W_wit(x2, s3, x2c, s3c)
    one = v3.tm_const(1.0, N)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    Pi3 = v3.tm_pow(Pi, 3)
    Z = v3.tm_mul(s3, inv_Pi)
    Z3 = v3.tm_pow(Z, 3)
    Z6 = v3.tm_mul(Z3, Z3)
    dQm, yd, okD = _solve_dQ_wit(M, W, v3.tm_sub(one, Pi3), Z3, Z6)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okI[i] and okW[i] and okD[i]):
            certs.append(None)
            qlines.append(None)
            continue
        ipre, ipim = pack_poly(inv_Pi.c[:, i])
        wre, wim = pack_poly(W.c[:, i])
        dre, dim = pack_poly(dQm.c[:, i])
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], pirm=g[4], piim=g[5], pirad=g[6], ipre=ipre, ipim=ipim, yipr=pack_s(yip[i].real), yipi=pack_s(yip[i].imag), wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), dre=dre, dim=dim, ydr=pack_s(yd[i].real), ydi=pack_s(yd[i].imag), m0=5, udiff=S64, m1=3, m2=3)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'pirm', 'piim', 'pirad', 'ipre', 'ipim', 'yipr', 'yipi', 'wre', 'wim', 'ywr', 'ywi', 'dre', 'dim', 'ydr', 'ydi', 'm0', 'udiff', 'm1', 'm2']]
        qlines.append('B6OUT_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B9(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    zec = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rze = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + v3.R_MUL) + v3.R_TINY
    x2 = v3.tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), rs3.astype(complex))
    ze = v3.tm_var(3, zec, rze.astype(complex))
    one = v3.tm_const(1.0, N)
    zero = v3.tm_const(0.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = v3.solve_W_tm2(x2, s3, x2c, s3c)
    Xi = v3.tm_mul(a23, ze)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    rqs = v3.tm_add(v3.tm_pow(Xi, 3), W)
    Mc = M.c[0]
    rqsc = rqs.c[0]
    okM = np.abs(Mc) > 1e-06
    qsc = np.where(okM, (rqsc / np.where(okM, Mc, 1.0)) ** (1.0 / 3.0), 0.0)
    okq = okM & (np.abs(qsc) > 0.0001)
    return okW & okq & (hi[:, 0] - lo[:, 0] <= 0.25) & (hi[:, 1] - lo[:, 1] <= 0.25) & (hi[:, 2] - lo[:, 2] <= 4.0)

def build_wit_B9(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    zerc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    zeic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    zerad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    ze = v3.tm_var(3, zerc + 1j * zeic, zerad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23) = _solve_W_wit(x2, s3, x2c, s3c)
    Xi = v3.tm_mul(a23, ze)
    M = v3.tm_add(one, v3.tm_mul(s3_3, W))
    rqs = v3.tm_add(v3.tm_pow(Xi, 3), W)
    Qs0, yq, okQ = _solve_Q0_wit(M, rqs)
    Qs_list = [Qs0, v3.tm_mul_unit(v3.OM1, Qs0), v3.tm_mul_unit(v3.OM2, Qs0)]
    M2 = v3.tm_mul(M, M)
    W2 = v3.tm_mul(W, W)
    x22s34 = v3.tm_mul(x2_2, s3_4)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    M2hX13 = v3.tm_mul(M2, hX13)
    Xi2 = v3.tm_mul(Xi, Xi)
    Xi3 = v3.tm_mul(Xi2, Xi)
    Xi5 = v3.tm_mul(Xi3, Xi2)
    D12i = v3.tm_sub(one, v3.tm_mul(s3_2, Xi2))
    inv_r32_all = []
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = v3.tm_mul(Qs, Qs)
        c13_i = v3.tm_mul(v3.tm_sub(v3.tm_mul(rqs, Qs2), Xi5), M2hX13)
        D23i = v3.tm_sub(v3.tm_mul(s3_2, Qs2), one)
        r32_eff = v3.tm_add(v3.tm_mul(c13_i, D23i), v3.tm_mul(v3.tm_mul(M2, Xi3), v3.tm_mul(D12i, hX13)))
        ir, yir, okr = _tm_inv_wit(r32_eff)
        inv_r32_all.append((ir, yir, okr))
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not (okW[i] and okQ[i]):
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        qre, qim = pack_poly(Qs0.c[:, i])
        bwits = []
        for b in range(3):
            ir, yir, okr = inv_r32_all[b]
            if okr[i]:
                ire, iim = pack_poly(ir.c[:, i])
                bwits.append(dict(mode=3, ire=ire, iim=iim, yir=pack_s(yir[i].real), yii=pack_s(yir[i].imag), drad=S64 // 8))
            else:
                bwits.append(dict(mode=3, ire=ZERO_PACK, iim=ZERO_PACK, yir=B, yii=B, drad=0))
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], zerm=g[4], zeim=g[5], zerad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qre=qre, qim=qim, yqr=pack_s(yq[i].real), yqi=pack_s(yq[i].imag), b0=bwits[0], b1=bwits[1], b2=bwits[2])
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'zerm', 'zeim', 'zerad', 'wre', 'wim', 'ywr', 'ywi', 'qre', 'qim', 'yqr', 'yqi']]
        for bw in bwits:
            vals += [bw['mode'], bw['ire'], bw['iim'], bw['yir'], bw['yii'], bw['drad']]
        qlines.append('B9_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B4(lo, hi):
    return v3.eval_B4_X7S7(lo, hi, skip_omega_balls=None, invert_P=False)

def build_wit_B4(boxes):
    N = len(boxes)
    geoms, base_certs, udata = _build_ucorner_base_wits(boxes)
    prc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    pic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    prad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    P = v3.tm_var(3, prc + 1j * pic, prad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    rq = v3.tm_add(one, v3.tm_mul(udata['s33W'], v3.tm_pow(P, 3)))
    Q0, yq, okQ = _solve_Q0_wit(udata['M'], rq)
    rq_hi = v3.tm_hi(rq)
    M_lo = v3.tm_lo(udata['M'])
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rq_hi / np.maximum(M_lo, 1e-06), 0.0)) * 1.03, 1e+30)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not udata['ok1'][i]:
            certs.append(None)
            qlines.append(None)
            continue
        if udata['ok_all'][i] and okQ[i]:
            qre, qim = pack_poly(Q0.c[:, i])
            qmode, yqr, yqi, qrad = (0, pack_s(yq[i].real), pack_s(yq[i].imag), 0)
        elif udata['ok_all'][i] and qsr[i] < 0.45:
            qre, qim = (ZERO_PACK, ZERO_PACK)
            qmode, yqr, yqi, qrad = (1, B, B, int(math.ceil(qsr[i] * S64)) + 4)
        else:
            qre, qim, qmode, yqr, yqi, qrad = (ZERO_PACK, ZERO_PACK, 0, B, B, 0)
        c = dict(base=ub, prm=g[4], pim=g[5], prad=g[6], qmode=qmode, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['prm'], c['pim'], c['prad'], qmode, qre, qim, yqr, yqi, qrad, 0, 0, 0]
        qlines.append('B4_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B7C(lo, hi):
    return v3.eval_B7_X7S7_WINF_v3(lo, hi, skip_omega_balls=None)

def build_wit_B7C(boxes):
    N = len(boxes)
    geoms, base_certs, udata = _build_ucorner_base_wits(boxes)
    pirc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    piic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    pirad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    Pi = v3.tm_var(3, pirc + 1j * piic, pirad_f.astype(complex))
    rqs = v3.tm_add(v3.tm_pow(Pi, 3), udata['s33W'])
    Qs0, yq, okQ = _solve_Q0_wit(udata['M'], rqs)
    rqs_hi = v3.tm_hi(rqs)
    M_lo = v3.tm_lo(udata['M'])
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * 1.03, 1e+30)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not udata['ok1'][i]:
            certs.append(None)
            qlines.append(None)
            continue
        if udata['ok_all'][i] and okQ[i]:
            qre, qim = pack_poly(Qs0.c[:, i])
            qmode, yqr, yqi, qrad = (0, pack_s(yq[i].real), pack_s(yq[i].imag), 0)
        elif udata['ok_all'][i] and qsr[i] < 0.55:
            qre, qim = (ZERO_PACK, ZERO_PACK)
            qmode, yqr, yqi, qrad = (1, B, B, int(math.ceil(qsr[i] * S64)) + 4)
        else:
            qre, qim, qmode, yqr, yqi, qrad = (ZERO_PACK, ZERO_PACK, 0, B, B, 0)
        c = dict(base=ub, pirm=g[4], piim=g[5], pirad=g[6], qmode=qmode, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['pirm'], c['piim'], c['pirad'], qmode, qre, qim, yqr, yqi, qrad, 0, 0, 0]
        qlines.append('B7C_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B7BULK(lo, hi):
    return v3.eval_B7_WINF_BULK_v3(lo, hi)

def build_wit_B7BULK(boxes):
    N = len(boxes)
    geoms = [box_geom_exact(bx) for bx in boxes]
    x2c = np.array([(g[0] - B) / S64 for g in geoms], dtype=np.float64)
    x2r = np.array([(g[1] - B) / S64 for g in geoms], dtype=np.float64)
    s3c = np.array([(g[2] - B) / S64 for g in geoms], dtype=np.float64)
    s3r = np.array([(g[3] - B) / S64 for g in geoms], dtype=np.float64)
    xirc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    xiic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    xirad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    x2 = v3.tm_var(1, x2c.astype(complex), x2r.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), s3r.astype(complex))
    Xi = v3.tm_var(3, xirc + 1j * xiic, xirad_f.astype(complex))
    one = v3.tm_const(1.0, N)
    W, yw, okW, (_, _, _, s3_3, _, _, _) = _solve_W_wit(x2, s3, x2c, s3c)
    s33W = v3.tm_mul(s3_3, W)
    M = v3.tm_add(one, s33W)
    rqs = v3.tm_add(v3.tm_pow(Xi, 3), W)
    Qs0, yq, okQ = _solve_Q0_wit(M, rqs)
    rqs_hi = v3.tm_hi(rqs)
    M_lo = v3.tm_lo(M)
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rqs_hi / np.maximum(M_lo, 1e-06), 0.0)) * 1.03, 1e+30)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not okW[i]:
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        if okQ[i]:
            qre, qim = pack_poly(Qs0.c[:, i])
            c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirm=g[4], xiim=g[5], xirad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=0, qsrad=0, qre=qre, qim=qim, yqr=pack_s(yq[i].real), yqi=pack_s(yq[i].imag), m0=0, m1=0, m2=0, pre=ZERO_PACK, pim=ZERO_PACK, ypr=B, ypi=B, trad=0)
        elif qsr[i] < 0.55:
            c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirm=g[4], xiim=g[5], xirad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=1, qsrad=int(math.ceil(qsr[i] * S64)) + 4, qre=ZERO_PACK, qim=ZERO_PACK, yqr=B, yqi=B, m0=0, m1=0, m2=0, pre=ZERO_PACK, pim=ZERO_PACK, ypr=B, ypi=B, trad=0)
        else:
            certs.append(None)
            qlines.append(None)
            continue
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'xirm', 'xiim', 'xirad', 'wre', 'wim', 'ywr', 'ywi', 'qmode', 'qsrad', 'qre', 'qim', 'yqr', 'yqi', 'm0', 'm1', 'm2', 'pre', 'pim', 'ypr', 'ypi', 'trad']]
        qlines.append('B7BULK_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B4P1_OUT(lo, hi):
    return v3.eval_B4_P1_X7S7_v3(lo, hi, skip_u_rad=0.0)

def _zero_b4p1_b0():
    return dict(mode=0, r12re=ZERO_PACK, r12im=ZERO_PACK, r12yr=B, r12yi=B, r13re=ZERO_PACK, r13im=ZERO_PACK, r13yr=B, r13yi=B, r23re=ZERO_PACK, r23im=ZERO_PACK, r23yr=B, r23yi=B, s_pp=0, s_pm=0, s_mp=0, s_mm=0, rere=ZERO_PACK, reim=ZERO_PACK, reyr=B, reyi=B, invre=ZERO_PACK, invim=ZERO_PACK, invyr=B, invyi=B)

def _b4p1_b0_fields(b0):
    return [b0[k] for k in ['mode', 'r12re', 'r12im', 'r12yr', 'r12yi', 'r13re', 'r13im', 'r13yr', 'r13yi', 'r23re', 'r23im', 'r23yr', 'r23yi', 's_pp', 's_pm', 's_mp', 's_mm', 'rere', 'reim', 'reyr', 'reyi', 'invre', 'invim', 'invyr', 'invyi']]

def build_wit_B4P1_OUT(boxes):
    N = len(boxes)
    geoms, base_certs, udata = _build_ucorner_base_wits(boxes)
    eprc = np.array([(g[4] - B) / S64 for g in geoms], dtype=np.float64)
    epic = np.array([(g[5] - B) / S64 for g in geoms], dtype=np.float64)
    eprad_f = np.array([g[6] / S64 for g in geoms], dtype=np.float64)
    ep = v3.tm_var(3, eprc + 1j * epic, eprad_f.astype(complex))
    three = v3.tm_const(3.0, N)
    P3m1_e = v3.tm_add(three, v3.tm_mul(ep, v3.tm_add(three, ep)))
    ep2 = v3.tm_mul(ep, ep)
    dQ, yd, okD = _solve_dQ_wit(udata['M'], udata['s33W'], P3m1_e, ep, ep2)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not udata['ok1'][i]:
            certs.append(None)
            qlines.append(None)
            continue
        if udata['ok_all'][i] and okD[i]:
            dre, dim = pack_poly(dQ.c[:, i])
            ydr, ydi = (pack_s(yd[i].real), pack_s(yd[i].imag))
        else:
            dre, dim, ydr, ydi = (ZERO_PACK, ZERO_PACK, B, B)
        b0 = _zero_b4p1_b0()
        c = dict(base=ub, eprm=g[4], epim=g[5], eprad=g[6], dre=dre, dim=dim, ydr=ydr, ydi=ydi, b0=b0, m1=0, m2=0, trad=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['eprm'], c['epim'], c['eprad'], c['dre'], c['dim'], c['ydr'], c['ydi']] + _b4p1_b0_fields(b0) + [0, 0, 0]
        qlines.append('B4P1_OUT_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)
