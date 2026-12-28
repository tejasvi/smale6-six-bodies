import math
import os
import sys
import numpy as np
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import run_sheetW_bf2_complete_v3 as v3
from sheetW_btree_core_v1 import S64, B, ZERO_PACK, pack_s, pack_poly, box_geom_exact
from sheetW_witness_v1 import _newton_poly_tm2, _tm_inv_wit, _solve_W_wit, _solve_dQ_wit, _solve_Q0_wit, _build_ucorner_base_wits, _ubase_fields, fast_eval_B8, build_wit_B8, fast_eval_B6SM, build_wit_B6SM, fast_eval_B3P1, build_wit_B3P1, fast_eval_B4P1_B12, build_wit_B4P1_B12, fast_eval_B4P1_OUT, build_wit_B4P1_OUT, fast_eval_B1, build_wit_B1, fast_eval_B6OUT, build_wit_B6OUT, fast_eval_B2, fast_eval_B4, fast_eval_B7C

def build_wit_B2_v2(boxes):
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
        qrad_n = int(math.ceil(qsr[i] * S64)) + 4 if qsr[i] < 0.48 else 0
        if okQ[i]:
            qre, qim = pack_poly(Q0.c[:, i])
            yqr, yqi = (pack_s(yq[i].real), pack_s(yq[i].imag))
        elif qrad_n > 0:
            qre, qim, yqr, yqi = (ZERO_PACK, ZERO_PACK, B, B)
        else:
            certs.append(None)
            qlines.append(None)
            continue
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], prm=g[4], pim=g[5], prad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=0, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad_n, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'prm', 'pim', 'prad', 'wre', 'wim', 'ywr', 'ywi', 'qmode', 'qre', 'qim', 'yqr', 'yqi', 'qrad', 'm0', 'm1', 'm2']]
        qlines.append('B2_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def build_wit_B4_v2(boxes):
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
        qrad_n = int(math.ceil(qsr[i] * S64)) + 4 if udata['ok_all'][i] and qsr[i] < 0.48 else 0
        if udata['ok_all'][i] and okQ[i]:
            qre, qim = pack_poly(Q0.c[:, i])
            yqr, yqi = (pack_s(yq[i].real), pack_s(yq[i].imag))
        else:
            qre, qim, yqr, yqi = (ZERO_PACK, ZERO_PACK, B, B)
        c = dict(base=ub, prm=g[4], pim=g[5], prad=g[6], qmode=0, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad_n, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['prm'], c['pim'], c['prad'], 0, qre, qim, yqr, yqi, qrad_n, 0, 0, 0]
        qlines.append('B4_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def build_wit_B7C_v2(boxes):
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
        qrad_n = int(math.ceil(qsr[i] * S64)) + 4 if udata['ok_all'][i] and qsr[i] < 0.55 else 0
        if udata['ok_all'][i] and okQ[i]:
            qre, qim = pack_poly(Qs0.c[:, i])
            yqr, yqi = (pack_s(yq[i].real), pack_s(yq[i].imag))
        else:
            qre, qim, yqr, yqi = (ZERO_PACK, ZERO_PACK, B, B)
        c = dict(base=ub, pirm=g[4], piim=g[5], pirad=g[6], qmode=0, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad_n, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = _ubase_fields(ub) + [c['pirm'], c['piim'], c['pirad'], 0, qre, qim, yqr, yqi, qrad_n, 0, 0, 0]
        qlines.append('B7C_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B7BULK_v2(lo, hi):
    return v3.eval_B7_WINF_BULK_v3(lo, hi)

def build_wit_B7BULK_v2(boxes):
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
    s3Xi = v3.tm_mul(s3, Xi)
    P_fb, yp_fb, okP_fb = _tm_inv_wit(s3Xi)
    rq_fb = v3.tm_add(one, v3.tm_mul(s33W, v3.tm_pow(P_fb, 3)))
    Q0_fb, yq_fb, okQ_fb = _solve_Q0_wit(M, rq_fb)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        if not okW[i]:
            certs.append(None)
            qlines.append(None)
            continue
        wre, wim = pack_poly(W.c[:, i])
        qsrad_n = int(math.ceil(qsr[i] * S64)) + 4 if qsr[i] < 0.55 else 0
        if okQ[i]:
            qre, qim = pack_poly(Qs0.c[:, i])
            yqr, yqi = (pack_s(yq[i].real), pack_s(yq[i].imag))
            qmode, pre, pim, ypr, ypi = (0, ZERO_PACK, ZERO_PACK, B, B)
        elif qsrad_n > 0:
            qre, qim, yqr, yqi = (ZERO_PACK, ZERO_PACK, B, B)
            qmode, pre, pim, ypr, ypi = (1, ZERO_PACK, ZERO_PACK, B, B)
        elif okP_fb[i] and okQ_fb[i]:
            qre, qim = pack_poly(Q0_fb.c[:, i])
            yqr, yqi = (pack_s(yq_fb[i].real), pack_s(yq_fb[i].imag))
            pre, pim = pack_poly(P_fb.c[:, i])
            ypr, ypi = (pack_s(yp_fb[i].real), pack_s(yp_fb[i].imag))
            qmode = 2
        else:
            certs.append(None)
            qlines.append(None)
            continue
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], xirm=g[4], xiim=g[5], xirad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qmode=qmode, qsrad=qsrad_n, qre=qre, qim=qim, yqr=yqr, yqi=yqi, m0=0, m1=0, m2=0, pre=pre, pim=pim, ypr=ypr, ypi=ypi, trad=0)
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'xirm', 'xiim', 'xirad', 'wre', 'wim', 'ywr', 'ywi', 'qmode', 'qsrad', 'qre', 'qim', 'yqr', 'yqi', 'm0', 'm1', 'm2', 'pre', 'pim', 'ypr', 'ypi', 'trad']]
        qlines.append('B7BULK_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def fast_eval_B9_v2(lo, hi):
    N = lo.shape[0]
    x2c = (lo[:, 0] + hi[:, 0]) / 2
    rx2 = (hi[:, 0] - lo[:, 0]) / 2
    s3c = (lo[:, 1] + hi[:, 1]) / 2
    rs3 = (hi[:, 1] - lo[:, 1]) / 2
    zc = (lo[:, 2] + hi[:, 2]) / 2 + 1j * (lo[:, 3] + hi[:, 3]) / 2
    rz = 0.5 * np.hypot(hi[:, 2] - lo[:, 2], hi[:, 3] - lo[:, 3]) * (1.0 + v3.R_MUL) + v3.R_TINY
    x2 = v3.tm_var(1, x2c.astype(complex), rx2.astype(complex))
    s3 = v3.tm_var(2, s3c.astype(complex), rs3.astype(complex))
    ze = v3.tm_var(3, zc, rz.astype(complex))
    one = v3.tm_const(1.0, N)
    zero = v3.tm_const(0.0, N)
    W, okW, W0, x2_2, x2_3, s3_2, s3_3, s3_4, s3_6, a23 = v3.solve_W_tm2(x2, s3, x2c, s3c)
    Xi = v3.tm_mul(a23, ze)
    s33W = v3.tm_mul(s3_3, W)
    M = v3.tm_add(one, s33W)
    W2 = v3.tm_mul(W, W)
    M2 = v3.tm_mul(M, M)
    W3 = v3.tm_mul(W2, W)
    M3 = v3.tm_mul(M2, M)
    W4 = v3.tm_mul(W2, W2)
    M4 = v3.tm_mul(M2, M2)
    x2s32 = v3.tm_mul(x2, s3_2)
    x22s34 = v3.tm_mul(x2_2, s3_4)
    x22s36 = v3.tm_mul(x2_2, s3_6)
    hX12 = v3.tm_sub(v3.tm_mul(x22s36, W2), one)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    hX23 = v3.tm_sub(M2, v3.tm_mul(s3_2, W2))
    one_p_s32 = v3.tm_add(one, s3_2)
    msum = v3.tm_add(x2s32, one_p_s32)
    Xi2 = v3.tm_mul(Xi, Xi)
    Xi3 = v3.tm_mul(Xi2, Xi)
    Xi5 = v3.tm_mul(Xi3, Xi2)
    D12i = v3.tm_sub(one, v3.tm_mul(s3_2, Xi2))
    rqs = v3.tm_add(Xi3, W)
    nrqs = v3.tm_neg(rqs)
    Mc = M.c[0]
    rqsc = rqs.c[0]
    okM = np.abs(Mc) > 1e-06
    qsc = np.where(okM, (rqsc / np.where(okM, Mc, 1.0)) ** (1.0 / 3.0), 0.0)
    YQs = np.where(np.abs(qsc) > 0.0001, 1.0 / np.where(np.abs(qsc) > 0.0001, 3.0 * Mc * qsc * qsc, 1.0), 0.0)
    Qs0, okQ = v3.tm_root_quad([nrqs, zero, zero, M], qsc, YQs)
    Qs_list = [Qs0, v3.tm_mul_unit(v3.OM1, Qs0), v3.tm_mul_unit(v3.OM2, Qs0)]
    M2hX13 = v3.tm_mul(M2, hX13)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    msW2D12i = v3.tm_mul(v3.tm_mul(msum, W2), D12i)
    msM2 = v3.tm_mul(msum, M2)
    s32D12i = v3.tm_mul(s3_2, D12i)
    W2hX12rqs = v3.tm_mul(W2hX12, rqs)
    K12_13_fac = v3.tm_mul(v3.tm_mul(v3.tm_mul(rqs, rqs), v3.tm_pow(hX12, 3)), v3.tm_pow(D12i, 5))
    K13_13_fac = v3.tm_mul(v3.tm_mul(s3_6, W2), v3.tm_pow(hX13, 3))
    W4M4 = v3.tm_mul(W4, M4)
    ze2hX23 = v3.tm_mul(v3.tm_mul(ze, ze), hX23)
    x2s32_hi = hi[:, 0] * hi[:, 1] ** 2
    Xi_d = v3.tm_mul(x2s32, ze)
    a23_d = x2s32
    all_ok = okW & okQ & okM
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = v3.tm_mul(Qs, Qs)
        D13i = v3.tm_sub(Qs2, Xi2)
        D23i = v3.tm_sub(v3.tm_mul(s3_2, Qs2), one)
        r21_i = v3.tm_mul(msW2D12i, Qs2)
        r22p_i = v3.tm_mul(msM2, D13i)
        r23p_z = v3.tm_mul(Qs2, v3.tm_add(v3.tm_mul(one_p_s32, ze), v3.tm_sub(v3.tm_mul(M3, Qs), v3.tm_mul(s3_4, W3))))
        r2b_i = v3.tm_add(v3.tm_mul(s32D12i, Qs2), D13i)
        m13_z = v3.tm_sub(v3.tm_mul(hX12, r23p_z), v3.tm_mul(v3.tm_mul(x22s36, ze), r21_i))
        m23p_z = v3.tm_sub(v3.tm_mul(hX13, r23p_z), v3.tm_mul(v3.tm_mul(x22s34, ze), r22p_i))
        m1b_i = v3.tm_sub(v3.tm_mul(hX12, r2b_i), v3.tm_mul(x22s36, r21_i))
        m2b_i = v3.tm_sub(v3.tm_mul(hX13, r2b_i), v3.tm_mul(x22s34, r22p_i))
        m3b_z = v3.tm_sub(v3.tm_mul(ze, r2b_i), r23p_z)
        c13_i = v3.tm_mul(v3.tm_sub(v3.tm_mul(rqs, Qs2), Xi5), M2hX13)
        r32_i = v3.tm_mul(c13_i, D23i)
        t33_i = v3.tm_mul(M2, v3.tm_sub(v3.tm_mul(rqs, D23i), v3.tm_mul(a23, W3)))
        q33_i = v3.tm_mul(t33_i, D13i)
        r32_eff = v3.tm_add(r32_i, v3.tm_mul(v3.tm_mul(M2, Xi3), v3.tm_mul(D13i, hX13)))
        Q12_0z = v3.tm_add(v3.tm_add(v3.tm_mul(M2hX13, v3.tm_mul(v3.tm_add(v3.tm_mul(v3.tm_mul(W, v3.tm_mul(Xi, Xi_d)), D23i), v3.tm_mul(v3.tm_mul(W3, a23_d), D13i)), r2b_i)), v3.tm_mul(v3.tm_mul(M2, v3.tm_mul(Xi2, a23_d)), v3.tm_mul(D13i, v3.tm_mul(v3.tm_mul(x22s34, ze), r22p_i)))), v3.tm_mul(q33_i, r22p_i))
        Q12_z = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, ze), Q12_0z), v3.tm_mul(r32_eff, r23p_z))
        r31_i = v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12rqs, D23i)), v3.tm_mul(v3.tm_mul(x22s34, G1), v3.tm_mul(Xi3, D12i)))
        Q13_z = v3.tm_sub(v3.tm_add(v3.tm_mul(v3.tm_mul(ze, v3.tm_mul(t33_i, D12i)), m1b_i), v3.tm_mul(v3.tm_mul(M2, v3.tm_mul(Xi3, D12i)), m13_z)), v3.tm_mul(r31_i, m3b_z))
        m1b_1 = v3.tm_mul(s3_2, v3.tm_sub(v3.tm_mul(W2, r2b_i), r21_i))
        m2b_1 = v3.tm_sub(v3.tm_mul(M2, r2b_i), r22p_i)
        c13_1 = v3.tm_sub(v3.tm_mul(v3.tm_mul(rqs, Qs2), M4), v3.tm_mul(v3.tm_mul(Xi2, v3.tm_mul(Xi2, Xi_d)), M2hX13))
        d12_1 = v3.tm_neg(v3.tm_mul(s3_2, v3.tm_mul(Xi, Xi_d)))
        d13_1 = v3.tm_neg(v3.tm_mul(Xi, Xi_d))
        h12D13_1 = v3.tm_sub(v3.tm_mul(v3.tm_mul(s3_2, W2), D13i), d13_1)
        t1_red = v3.tm_mul(v3.tm_mul(W2, rqs), v3.tm_add(v3.tm_neg(v3.tm_mul(Qs2, m2b_1)), v3.tm_mul(h12D13_1, m2b_i)))
        rqsQ2M2 = v3.tm_mul(v3.tm_mul(rqs, Qs2), M2)
        c13D12_1 = v3.tm_sub(v3.tm_mul(c13_1, D12i), v3.tm_mul(rqsQ2M2, d12_1))
        t2_red = v3.tm_add(v3.tm_neg(v3.tm_mul(rqsQ2M2, m1b_1)), v3.tm_mul(c13D12_1, m1b_i))
        core_red = v3.tm_sub(v3.tm_add(t1_red, t2_red), v3.tm_mul(v3.tm_mul(rqsQ2M2, r2b_i), v3.tm_mul(a23_d, W2)))
        cTM_z = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, ze), v3.tm_mul(v3.tm_mul(M2, rqs), v3.tm_mul(v3.tm_mul(D12i, D13i), r22p_i))), v3.tm_mul(v3.tm_mul(c13_i, D12i), r23p_z))
        W2hX12rqsD13i = v3.tm_mul(W2hX12rqs, D13i)
        Xi_d2 = v3.tm_mul(Xi, Xi_d)
        pM1_red = v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12rqsD13i, v3.tm_mul(Xi_d2, m23p_z))), v3.tm_mul(v3.tm_mul(s3_2, v3.tm_mul(M2hX13, W)), v3.tm_mul(v3.tm_mul(D12i, v3.tm_mul(Xi2, v3.tm_mul(Xi2, ze))), r21_i)))
        pM2_red = v3.tm_add(v3.tm_mul(hX12, v3.tm_mul(Xi_d2, cTM_z)), v3.tm_mul(W3, core_red))
        pG_red = v3.tm_add(v3.tm_mul(v3.tm_mul(M2hX13, W), v3.tm_mul(v3.tm_mul(D12i, v3.tm_mul(Xi2, v3.tm_mul(Xi2, ze))), r2b_i)), v3.tm_mul(Xi2, cTM_z))
        P23_red = v3.tm_add(v3.tm_mul(M2, v3.tm_add(pM1_red, pM2_red)), v3.tm_mul(G1, pG_red))
        t33_1 = v3.tm_neg(v3.tm_mul(M2, v3.tm_mul(a23_d, W3)))
        M2rqsD23 = v3.tm_mul(M2, v3.tm_mul(rqs, D23i))
        t33D12_1 = v3.tm_add(v3.tm_mul(t33_1, D12i), v3.tm_mul(M2rqsD23, d12_1))
        r31_1 = v3.tm_add(v3.tm_neg(v3.tm_mul(s3_2, v3.tm_mul(W4, v3.tm_mul(rqs, D23i)))), v3.tm_mul(G1, v3.tm_mul(Xi3, D12i)))
        r31_eff = v3.tm_add(r31_i, v3.tm_mul(v3.tm_mul(M2, Xi3), v3.tm_mul(D12i, hX12)))
        Q13_0z = v3.tm_sub(v3.tm_add(v3.tm_sub(v3.tm_add(v3.tm_mul(M2rqsD23, m1b_1), v3.tm_mul(t33D12_1, m1b_i)), v3.tm_mul(r31_1, r2b_i)), v3.tm_mul(v3.tm_mul(rqs, v3.tm_mul(D23i, r2b_i)), v3.tm_mul(a23_d, v3.tm_mul(W2, M2)))), v3.tm_mul(v3.tm_mul(M2, v3.tm_mul(Xi2, a23_d)), v3.tm_mul(D12i, v3.tm_mul(v3.tm_mul(x22s36, ze), r21_i))))
        K12_13_z = v3.tm_mul(K12_13_fac, v3.tm_mul(Q12_z, Q12_z))
        K13_13_z = v3.tm_mul(K13_13_fac, v3.tm_mul(v3.tm_pow(D13i, 5), v3.tm_mul(Q13_z, Q13_z)))
        K12_23_z = v3.tm_mul(W4M4, K12_13_z)
        K13_23_z = v3.tm_mul(W4M4, K13_13_z)
        K23_23_z = v3.tm_mul(v3.tm_pow(x22s34, 3), v3.tm_mul(v3.tm_mul(ze2hX23, v3.tm_pow(D23i, 5)), v3.tm_mul(P23_red, P23_red)))
        nQ12_lo, nQ12_hi = (v3.tm_lo(Q12_z), v3.tm_hi(Q12_z))
        nQ13_lo, nQ13_hi = (v3.tm_lo(Q13_z), v3.tm_hi(Q13_z))
        nD13_lo, nD13_hi = (v3.tm_lo(D13i), v3.tm_hi(D13i))
        nP23_lo, nP23_hi = (v3.tm_lo(P23_red), v3.tm_hi(P23_red))
        nD23_lo, nD23_hi = (v3.tm_lo(D23i), v3.tm_hi(D23i))
        k12_23_lo = v3.tm_lo(W4M4) * v3.tm_lo(K12_13_fac) * nQ12_lo ** 2
        k12_23_hi = v3.tm_hi(W4M4) * v3.tm_hi(K12_13_fac) * nQ12_hi ** 2
        k23_23_lo = v3.tm_lo(x22s34) ** 3 * v3.tm_lo(ze) ** 2 * v3.tm_lo(hX23) * nD23_lo ** 5 * nP23_lo ** 2
        k23_23_hi = v3.tm_hi(x22s34) ** 3 * v3.tm_hi(ze) ** 2 * v3.tm_hi(hX23) * nD23_hi ** 5 * nP23_hi ** 2
        k1213_mod = (v3.tm_lo(K12_13_fac) * nQ12_lo ** 2 > v3.tm_hi(K13_13_fac) * nD13_hi ** 5 * nQ13_hi ** 2) | (v3.tm_lo(K13_13_fac) * nD13_lo ** 5 * nQ13_lo ** 2 > v3.tm_hi(K12_13_fac) * nQ12_hi ** 2) | (k12_23_lo > k23_23_hi) | (k23_23_lo > k12_23_hi)
        k_dir = v3.tm_nz(v3.tm_sub(K12_13_z, K13_13_z)) | v3.tm_nz(v3.tm_sub(K12_23_z, K23_23_z)) | v3.tm_nz(v3.tm_sub(K13_23_z, K23_23_z)) | k1213_mod
        lhs_fac_lo = v3.tm_lo(W4M4) * v3.tm_lo(K12_13_fac)
        rhs_fac_hi = v3.tm_hi(hX23) * v3.tm_hi(D23i) ** 5 * v3.tm_hi(P23_red) ** 2
        inv_r32, ok_r32 = v3.tm_inv_quad(r32_eff)
        valid_f = ok_r32 & (lhs_fac_lo > 1e-06)
        C_q = np.where(valid_f, np.sqrt(rhs_fac_hi / np.maximum(lhs_fac_lo, 1e-12)) * (1.0 + v3.R_MUL), 1e+30)
        delta_rad = np.where(valid_f, C_q * v3.tm_hi(inv_r32) * x2s32_hi * (1.0 + v3.R_MUL), 1e+30)
        R23ez = v3.tm_mul(Q12_0z, inv_r32)
        R23ez = v3.TM2(R23ez.c.copy(), R23ez.rem + np.where(valid_f & (delta_rad < 1000000.0), delta_rad, 0.0))
        Q13ez = v3.tm_add(Q13_0z, v3.tm_mul(r31_eff, R23ez))
        A13z = v3.tm_mul(v3.tm_mul(W4M4, v3.tm_mul(W2, v3.tm_pow(hX13, 3))), v3.tm_mul(v3.tm_pow(D13i, 5), v3.tm_mul(Q13ez, Q13ez)))
        A23z = v3.tm_mul(v3.tm_mul(hX23, v3.tm_pow(D23i, 5)), v3.tm_mul(P23_red, P23_red))
        prod = A13z.c[0] * np.conj(A23z.c[0])
        eA = np.sum(v3.lean_cAbsHi(A13z.c[1:]), axis=0) + A13z.rem
        eB = np.sum(v3.lean_cAbsHi(A23z.c[1:]), axis=0) + A23z.rem
        mrad = np.abs(A13z.c[0]) * eB + np.abs(A23z.c[0]) * eA + eA * eB
        k_opp = valid_f & (delta_rad < 1000000.0) & ((prod.real + mrad * 1.01 < 0.0) | (np.abs(prod.imag) > mrad * 1.01))
        F12 = K12_13_fac
        F13 = v3.tm_mul(K13_13_fac, v3.tm_pow(D13i, 5))
        Aq = v3.tm_sub(v3.tm_mul(F12, v3.tm_mul(r32_eff, r32_eff)), v3.tm_mul(F13, v3.tm_mul(r31_eff, r31_eff)))
        Bq = v3.tm_neg(v3.tm_sc(v3.tm_add(v3.tm_mul(F12, v3.tm_mul(Q12_0z, r32_eff)), v3.tm_mul(F13, v3.tm_mul(Q13_0z, r31_eff))), 2.0))
        Cq = v3.tm_sub(v3.tm_mul(F12, v3.tm_mul(Q12_0z, Q12_0z)), v3.tm_mul(F13, v3.tm_mul(Q13_0z, Q13_0z)))
        A2 = v3.tm_mul(W4M4, v3.tm_mul(F12, v3.tm_mul(r32_eff, r32_eff)))
        B2 = v3.tm_neg(v3.tm_sc(v3.tm_mul(W4M4, v3.tm_mul(F12, v3.tm_mul(Q12_0z, r32_eff))), 2.0))
        C2 = v3.tm_sub(v3.tm_mul(W4M4, v3.tm_mul(F12, v3.tm_mul(Q12_0z, Q12_0z))), v3.tm_mul(x22s34, A23z))
        ac = v3.tm_sub(v3.tm_mul(Aq, C2), v3.tm_mul(A2, Cq))
        ab = v3.tm_sub(v3.tm_mul(Aq, B2), v3.tm_mul(A2, Bq))
        bc = v3.tm_sub(v3.tm_mul(Bq, C2), v3.tm_mul(B2, Cq))
        k_resR = v3.tm_nz(v3.tm_sub(v3.tm_mul(ac, ac), v3.tm_mul(ab, bc)))
        m12_i = v3.tm_sub(v3.tm_mul(hX12, r22p_i), v3.tm_mul(v3.tm_mul(s3_2, hX13), r21_i))
        x22Xi3D12D13 = v3.tm_mul(v3.tm_mul(x22s34, Xi3), v3.tm_mul(D12i, D13i))
        T_num_i = v3.tm_sub(v3.tm_sub(v3.tm_mul(v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12rqs, v3.tm_mul(D13i, D23i))), v3.tm_mul(G1, x22Xi3D12D13)), m2b_i), v3.tm_mul(v3.tm_mul(c13_i, v3.tm_mul(D12i, D23i)), m1b_i)), v3.tm_mul(v3.tm_mul(M2, x22Xi3D12D13), m12_i))
        A_m1 = v3.tm_mul(v3.tm_mul(v3.tm_pow(hX12, 3), v3.tm_pow(D12i, 5)), v3.tm_mul(Q12_z, Q12_z))
        B_m1 = v3.tm_mul(v3.tm_mul(W2, v3.tm_mul(ze, ze)), v3.tm_mul(T_num_i, T_num_i))
        p6 = A_m1.c[0] * np.conj(B_m1.c[0])
        eA6 = np.sum(v3.lean_cAbsHi(A_m1.c[1:]), axis=0) + A_m1.rem
        eB6 = np.sum(v3.lean_cAbsHi(B_m1.c[1:]), axis=0) + B_m1.rem
        r6 = np.abs(A_m1.c[0]) * eB6 + np.abs(B_m1.c[0]) * eA6 + eA6 * eB6
        k_m1 = (p6.real + r6 * 1.01 < 0.0) | (np.abs(p6.imag) > r6 * 1.01)
        all_ok = all_ok & (k_dir | k_opp | k_resR | k_m1)
    return all_ok

def build_wit_B9_v2(boxes):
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
    M3 = v3.tm_mul(M2, M)
    W3 = v3.tm_mul(W2, W)
    W4M4 = v3.tm_mul(v3.tm_mul(W2, W2), v3.tm_mul(M2, M2))
    x2s32 = v3.tm_mul(x2, s3_2)
    x22s34 = v3.tm_mul(x2_2, s3_4)
    x22s36 = v3.tm_mul(x2_2, s3_6)
    hX12 = v3.tm_sub(v3.tm_mul(x22s36, W2), one)
    hX13 = v3.tm_sub(v3.tm_mul(x22s34, M2), one)
    hX23 = v3.tm_sub(M2, v3.tm_mul(s3_2, W2))
    one_p_s32 = v3.tm_add(one, s3_2)
    msum = v3.tm_add(x2s32, one_p_s32)
    M2hX13 = v3.tm_mul(M2, hX13)
    W2hX12 = v3.tm_mul(W2, hX12)
    G1 = v3.tm_mul(v3.tm_mul(x2s32, M2), W2hX12)
    Xi2 = v3.tm_mul(Xi, Xi)
    Xi3 = v3.tm_mul(Xi2, Xi)
    Xi5 = v3.tm_mul(Xi3, Xi2)
    D12i = v3.tm_sub(one, v3.tm_mul(s3_2, Xi2))
    msW2D12i = v3.tm_mul(v3.tm_mul(msum, W2), D12i)
    msM2 = v3.tm_mul(msum, M2)
    s32D12i = v3.tm_mul(s3_2, D12i)
    W2hX12rqs = v3.tm_mul(W2hX12, rqs)
    K12_13_fac = v3.tm_mul(v3.tm_mul(v3.tm_mul(rqs, rqs), v3.tm_pow(hX12, 3)), v3.tm_pow(D12i, 5))
    lhs_lo = v3.tm_lo(W4M4) * v3.tm_lo(K12_13_fac)
    x2s32_hi = v3.tm_hi(x2s32)
    Xi_d = v3.tm_mul(x2s32, ze)
    a23_d = x2s32
    Xi_d2 = v3.tm_mul(Xi, Xi_d)
    d12_1 = v3.tm_neg(v3.tm_mul(s3_2, v3.tm_mul(Xi, Xi_d)))
    d13_1 = v3.tm_neg(v3.tm_mul(Xi, Xi_d))
    inv_r32_all = []
    for b in range(3):
        Qs = Qs_list[b]
        Qs2 = v3.tm_mul(Qs, Qs)
        D13i = v3.tm_sub(Qs2, Xi2)
        D23i = v3.tm_sub(v3.tm_mul(s3_2, Qs2), one)
        r21_i = v3.tm_mul(msW2D12i, Qs2)
        r22p_i = v3.tm_mul(msM2, D13i)
        r23p_z = v3.tm_mul(Qs2, v3.tm_add(v3.tm_mul(one_p_s32, ze), v3.tm_sub(v3.tm_mul(M3, Qs), v3.tm_mul(s3_4, W3))))
        r2b_i = v3.tm_add(v3.tm_mul(s32D12i, Qs2), D13i)
        m23p_z = v3.tm_sub(v3.tm_mul(hX13, r23p_z), v3.tm_mul(v3.tm_mul(x22s34, ze), r22p_i))
        m1b_i = v3.tm_sub(v3.tm_mul(hX12, r2b_i), v3.tm_mul(x22s36, r21_i))
        m2b_i = v3.tm_sub(v3.tm_mul(hX13, r2b_i), v3.tm_mul(x22s34, r22p_i))
        c13_i = v3.tm_mul(v3.tm_sub(v3.tm_mul(rqs, Qs2), Xi5), M2hX13)
        r32_eff = v3.tm_add(v3.tm_mul(c13_i, D23i), v3.tm_mul(v3.tm_mul(M2, Xi3), v3.tm_mul(D13i, hX13)))
        m1b_1 = v3.tm_mul(s3_2, v3.tm_sub(v3.tm_mul(W2, r2b_i), r21_i))
        m2b_1 = v3.tm_sub(v3.tm_mul(M2, r2b_i), r22p_i)
        c13_1 = v3.tm_sub(v3.tm_mul(v3.tm_mul(rqs, Qs2), M2 * M2 if False else v3.tm_mul(M2, M2)), v3.tm_mul(v3.tm_mul(Xi2, v3.tm_mul(Xi2, Xi_d)), M2hX13))
        h12D13_1 = v3.tm_sub(v3.tm_mul(v3.tm_mul(s3_2, W2), D13i), d13_1)
        t1_red = v3.tm_mul(v3.tm_mul(W2, rqs), v3.tm_add(v3.tm_neg(v3.tm_mul(Qs2, m2b_1)), v3.tm_mul(h12D13_1, m2b_i)))
        rqsQ2M2 = v3.tm_mul(v3.tm_mul(rqs, Qs2), M2)
        c13D12_1 = v3.tm_sub(v3.tm_mul(c13_1, D12i), v3.tm_mul(rqsQ2M2, d12_1))
        t2_red = v3.tm_add(v3.tm_neg(v3.tm_mul(rqsQ2M2, m1b_1)), v3.tm_mul(c13D12_1, m1b_i))
        core_red = v3.tm_sub(v3.tm_add(t1_red, t2_red), v3.tm_mul(v3.tm_mul(rqsQ2M2, r2b_i), v3.tm_mul(a23_d, W2)))
        cTM_z = v3.tm_sub(v3.tm_mul(v3.tm_mul(x22s34, ze), v3.tm_mul(v3.tm_mul(M2, rqs), v3.tm_mul(v3.tm_mul(D12i, D13i), r22p_i))), v3.tm_mul(v3.tm_mul(c13_i, D12i), r23p_z))
        W2hX12rqsD13i = v3.tm_mul(W2hX12rqs, D13i)
        pM1_red = v3.tm_add(v3.tm_neg(v3.tm_mul(W2hX12rqsD13i, v3.tm_mul(Xi_d2, m23p_z))), v3.tm_mul(v3.tm_mul(s3_2, v3.tm_mul(M2hX13, W)), v3.tm_mul(v3.tm_mul(D12i, v3.tm_mul(Xi2, v3.tm_mul(Xi2, ze))), r21_i)))
        pM2_red = v3.tm_add(v3.tm_mul(hX12, v3.tm_mul(Xi_d2, cTM_z)), v3.tm_mul(W3, core_red))
        pG_red = v3.tm_add(v3.tm_mul(v3.tm_mul(M2hX13, W), v3.tm_mul(v3.tm_mul(D12i, v3.tm_mul(Xi2, v3.tm_mul(Xi2, ze))), r2b_i)), v3.tm_mul(Xi2, cTM_z))
        P23_red = v3.tm_add(v3.tm_mul(M2, v3.tm_add(pM1_red, pM2_red)), v3.tm_mul(G1, pG_red))
        rhs_hi = v3.tm_hi(hX23) * v3.tm_hi(D23i) ** 5 * v3.tm_hi(P23_red) ** 2
        ir, yir, okr = _tm_inv_wit(r32_eff)
        dr = np.where(okr & (lhs_lo > 1e-08), 1.12 * x2s32_hi * v3.tm_hi(ir) * np.sqrt(np.maximum(rhs_hi, 0.0) / np.maximum(lhs_lo, 1e-12)), 0.0)
        inv_r32_all.append((ir, yir, okr, dr))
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
            ir, yir, okr, dr = inv_r32_all[b]
            if okr[i] and 0.0 < dr[i] < 10000.0:
                ire, iim = pack_poly(ir.c[:, i])
                drad_n = max(1, int(math.ceil(dr[i] * S64)) + 4)
                bwits.append(dict(mode=3, ire=ire, iim=iim, yir=pack_s(yir[i].real), yii=pack_s(yir[i].imag), drad=drad_n))
            else:
                bwits.append(dict(mode=3, ire=ZERO_PACK, iim=ZERO_PACK, yir=B, yii=B, drad=0))
        c = dict(x2m=g[0], x2r=g[1], s3m=g[2], s3r=g[3], zerm=g[4], zeim=g[5], zerad=g[6], wre=wre, wim=wim, ywr=pack_s(yw[i].real), ywi=pack_s(yw[i].imag), qre=qre, qim=qim, yqr=pack_s(yq[i].real), yqi=pack_s(yq[i].imag), b0=bwits[0], b1=bwits[1], b2=bwits[2])
        certs.append(c)
        vals = [c[k] for k in ['x2m', 'x2r', 's3m', 's3r', 'zerm', 'zeim', 'zerad', 'wre', 'wim', 'ywr', 'ywi', 'qre', 'qim', 'yqr', 'yqi']]
        for bw in bwits:
            vals += [bw['mode'], bw['ire'], bw['iim'], bw['yir'], bw['yii'], bw['drad']]
        qlines.append('B9_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)
