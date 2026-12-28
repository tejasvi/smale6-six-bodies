import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys
import os
import json
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, ROOT_ + '/program/tree')
sys.path.insert(0, ROOT_ + '/program/record')
sys.path.insert(0, ROOT_ + '/program/roots')
import numpy as np
import npamh_emit_v5 as E5
import npamh_emit_b2_v1 as EB2
import npamh_emit_b2u_v1 as EBU
E5.set_cross()
E5.set_canon()
E5.set_rect2()
E5.set_u4()
E5.set_crossL()
E5.set_ysign()
M = ROOT_ + '/data/start'
TR = json.load(open(f'{M}/bulk/in/gen_NR_MM_K.json'))
RP = json.load(open(f'{M}/out/cchart/red_PNeP.json'))
RF = json.load(open(f'{M}/out/cchart/red_PNf.json'))
UG = json.load(open(f'{M}/bulk/in/gen_NR_MM_B2U_v1.json'))
SM = json.load(open(f'{M}/bulk/seeds/conv_N1_M.json'))
SW, SQ, ST = [float(Fr(x)) for x in SM['target_wqt']]
SP_PNEP_U = EBU.b2u_spec(TR, UG, 'PNeP')
SP_PNEP_B2 = EB2.b2_spec(TR, RP, RF, 'PNeP')
SP_PNEP_PL = TR['kinds']['PNeP']
SP_PNB_PL = TR['kinds']['PNb']
KP_PNEP = EBU.G.Kind({'rows': SP_PNEP_PL['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
KU_PNEP = EBU.G.Kind({'rows': SP_PNEP_U['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
KC_PNEP = EBU.G.Kind({'rows': SP_PNEP_B2['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
KP_PNB = EBU.G.Kind({'rows': SP_PNB_PL['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
SEEDS_PNEP = {s['idx']: np.array([complex(float(a), float(b)) for a, b in s['zeta']]) for s in SM['seeds'] if s['key'] == 'PNeP'}
SEEDS_PNB = {s['idx']: np.array([complex(float(a), float(b)) for a, b in s['zeta']]) for s in SM['seeds'] if s['key'] == 'PNb'}
KORD_B2 = sorted(E5.MENU8, key=lambda kid: (E5.nodes(E5.to_tuple(SP_PNEP_B2['kills'][kid])), E5.MENU8.index(kid)))
KORD_U = ['T3am64', 'T3am128', 'TKam64', 'TKam128', 'T3ab_U2', 'TKm_U2']

def track_plain(Kp, key, z0, wc, qc, tc):
    z = z0.copy()
    for s in range(1, 151):
        z, ok = Kp.newton(EBU.par_of(key, SW, SQ + (qc - SQ) * s / 150, ST + (tc - ST) * s / 150), z, 60)
        if not ok:
            return None
    for s in range(1, 61):
        z, ok = Kp.newton(EBU.par_of(key, SW + (wc - SW) * s / 60, qc, tc), z, 60)
        if not ok:
            return None
    return z

def track_wall_u(idx, wc, qc, tc):
    wc_wall = (tc ** 2 / (1.0 + tc ** 2 * (1.0 + qc ** 12))) ** (1.0 / 12.0)
    z = SEEDS_PNEP[idx].copy()
    for s in range(1, 151):
        z, ok = KP_PNEP.newton(EBU.par_of('PNeP', SW, SQ + (qc - SQ) * s / 150, ST + (tc - ST) * s / 150), z, 60)
        if not ok:
            return None
    wjoin = min(wc, max(SW + 0.005, min(0.885, wc_wall - 0.025)))
    for s in range(1, 61):
        z, ok = KP_PNEP.newton(EBU.par_of('PNeP', SW + (wjoin - SW) * s / 60, qc, tc), z, 60)
        if not ok:
            return None
    z4_sq = z[4] ** 2
    y = np.array([z[0], z[1], z[2] * z4_sq, (z[3] + 1.0) * z4_sq, 1.0 / z4_sq, z[5] / z[4], z[6] / z[4]])
    y, ok = KU_PNEP.newton(EBU.par_of('PNeP', wjoin, qc, tc), y, 60)
    if not ok:
        return None
    nst = max(25, int(abs(wc - wjoin) / 0.0005))
    prev = [(wjoin, y)]
    for s in range(1, nst + 1):
        w = wjoin + (wc - wjoin) * s / nst
        yg = prev[-1][1] + (prev[-1][1] - prev[-2][1]) if len(prev) >= 2 else prev[-1][1]
        y, ok = KU_PNEP.newton(EBU.par_of('PNeP', w, qc, tc), yg, 60)
        if not ok:
            y, ok = KU_PNEP.newton(EBU.par_of('PNeP', w, qc, tc), prev[-1][1], 80)
        if not ok:
            return None
        prev.append((w, y))
    return y

def build_check_single(sp, key, idx, zeta, w0, w1, q0, q1, t0, t1, kord, is_b2=False):
    R = EBU.C4.build(sp, key, zeta, EBU.box3_of(key, w0, w1, q0, q1, t0, t1), {}, want_kills=False)
    ok, ell_w = (bool(R['ok_ellOK4']), float(R['ell_worst']))
    if ok:
        ct = E5.CN.canon_tune(R['D'], sp['rows'], R['Q'])
        ok, ell_w = (bool(ct['ok']), float(ct['worst']))
        R['D']['rR'], R['D']['rI'], R['ell'] = (ct['rR'], ct['rI'], ct['ell'])
    if not ok:
        return (False, ell_w, 'ell', -ell_w, None)
    D, Q = (R['D'], [E5.to_tuple(q) for q in R['Q']])
    best_kid, best_mg, passed_k = ('none', -1000000000.0, False)
    for kid in kord:
        pk, mg = E5.posT4(D, E5.sh_tree(E5.to_tuple(sp['kills'][kid]), Q))
        mgf = float(mg) if mg is not None else -1000000000.0
        if mgf > best_mg:
            best_kid, best_mg = (kid, mgf)
        if pk:
            passed_k = True
            best_kid, best_mg = (kid, mgf)
            break
    if not passed_k:
        return (False, ell_w, best_kid, best_mg, None)
    nzx = bool(E5.nzT4(D, E5.sh_tree(E5.to_tuple(sp['ex']), Q)))
    nzy = bool(E5.nzT4(D, E5.sh_tree(E5.to_tuple(sp['ey']), Q)))
    eL = E5.to_tuple(sp['eL']) if is_b2 else E5.EONE
    nzL = bool(E5.nzT4(D, E5.sh_tree(eL, Q)))
    if not (nzx and nzy and nzL):
        return (False, ell_w, 'nz', -100.0, None)
    rr = E5.EM.rect_of(D, Q)
    if not E5.rect2_ok(D, R['Q'], rr):
        r2 = E5.rect2_of(D, R['Q'])
        rr = [[min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])] for a, b in zip(rr, r2)]
    rok = bool(E5.rect2_ok(D, R['Q'], rr))
    if not rok:
        return (False, ell_w, 'rect', -100.0, None)
    return (True, ell_w, best_kid, best_mg, {'rect': rr})

def check_one_box(box, why_kind, full_report=False):
    w0, w1, q0, q1, t0, t1 = box
    wc, qc, tc = (float((w0 + w1) / 2), float((q0 + q1) / 2), float((t0 + t1) / 2))
    details = {}
    worst_mg = 1000000000.0
    u_vals = []
    if why_kind == 'emit':
        LN = 2 ** 20
        E5._TC[0] = [LN] * 6
        E5._TC[1] = [int(Fr(LN) / (E5.E3.zbound(Fr(0), w1, e1) * E5.E3.zbound(q0, q1, e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
        E5._TC2[0] = [LN] * 6
        E5._TC2[1] = [int(Fr(LN) / (E5.E3.zbound(w0, w1, -e1) * E5.E3.zbound(q0, q1, -e2) * E5.E3.zbound(t0, t1, 0))) for e1, e2 in E5.EXQ6]
        KAP = 2 * E5.SC * w1.denominator ** 12 // w1.numerator ** 12
        rb_r, rp_r = ({}, {})
        for idx in (82, 83):
            z = track_plain(KP_PNB, 'PNb', SEEDS_PNB[idx], wc, qc, tc)
            if z is None:
                return (False, {'ok': False, 'worst_mg': -1000000.0, 'u_range': [], 'details': {'err': f'track_PNb_{idx}'}})
            g, el, bk, mg, rec = build_check_single(SP_PNB_PL, 'PNb', idx, [[repr(float(v.real)), repr(float(v.imag))] for v in z], w0, w1, q0, q1, t0, t1, E5.MENU8)
            if not g:
                return (False, {'ok': False, 'worst_mg': round(mg, 4), 'u_range': [], 'details': {f'PNb_{idx}': [bk, round(el, 3), round(mg, 4)]}})
            rb_r[idx] = rec['rect']
        for idx in (26, 27):
            z = track_plain(KP_PNEP, 'PNeP', SEEDS_PNEP[idx], wc, qc, tc)
            if z is None:
                return (False, {'ok': False, 'worst_mg': -1000000.0, 'u_range': [], 'details': {'err': f'track_PNeP_{idx}'}})
            g, el, bk, mg, rec = build_check_single(SP_PNEP_PL, 'PNeP', idx, [[repr(float(v.real)), repr(float(v.imag))] for v in z], w0, w1, q0, q1, t0, t1, E5.MENU8)
            if not g:
                return (False, {'ok': False, 'worst_mg': round(mg, 4), 'u_range': [], 'details': {f'PNeP_{idx}': [bk, round(el, 3), round(mg, 4)]}})
            rp_r[idx] = rec['rect']
        bad_p = [[bi, pi] for bi in (82, 83) for pi in (26, 27) if E5.pairMv(rb_r[bi], rp_r[pi], 1, 2, KAP) is None]
        if bad_p:
            return (False, {'ok': False, 'worst_mg': -float(len(bad_p)), 'u_range': [], 'details': {'bad_pairs': bad_p}})
        return (True, {'ok': True, 'worst_mg': 1.0, 'u_range': [], 'details': {'pairs_82_26': 'OK'}})
    if why_kind == 'notgood_PNb':
        for idx in (76, 77, 78, 79, 82, 83):
            z = track_plain(KP_PNB, 'PNb', SEEDS_PNB[idx], wc, qc, tc)
            if z is None:
                return (False, {'ok': False, 'worst_mg': -1000000.0, 'u_range': [], 'details': {'err': f'track_PNb_{idx}'}})
            g, el, bk, mg, _ = build_check_single(SP_PNB_PL, 'PNb', idx, [[repr(float(v.real)), repr(float(v.imag))] for v in z], w0, w1, q0, q1, t0, t1, E5.MENU8)
            details[f'PNb_{idx}'] = {'good': g, 'ell': round(el, 3), 'k': bk, 'mg': round(mg, 4)}
            worst_mg = min(worst_mg, mg)
            if not g and (not full_report):
                return (False, {'ok': False, 'worst_mg': round(worst_mg, 4), 'u_range': [], 'details': details})
        ok_all = all((v['good'] for v in details.values()))
        return (ok_all, {'ok': ok_all, 'worst_mg': round(worst_mg, 4), 'u_range': [], 'details': details})
    all_ok = True
    for idx in (23, 22, 29, 28, 39, 38):
        y = track_wall_u(idx, wc, qc, tc)
        if y is None:
            all_ok = False
            details[f'PNeP_{idx}'] = {'good': False, 'err': 'track'}
            worst_mg = min(worst_mg, -1000000.0)
            if not full_report:
                break
            continue
        uabs = abs(y[4])
        u_vals.append(uabs)
        zu = [[repr(float(v.real)), repr(float(v.imag))] for v in y]

        def run_u():
            return build_check_single(SP_PNEP_U, 'PNeP_B2U', idx, zu, w0, w1, q0, q1, t0, t1, KORD_U, is_b2=False)

        def run_b2():
            vv = np.sqrt(y[4])
            yb, okb = KC_PNEP.newton(EBU.par_of('PNeP', wc, qc, tc), np.array([y[0], y[1], y[2], y[3], vv, y[5], y[6]]), 60)
            if not okb:
                return (False, 999.0, 'newton', -999.0, None)
            zb = [[repr(float(v.real)), repr(float(v.imag))] for v in yb]
            return build_check_single(SP_PNEP_B2, 'PNeP_B2QR', idx, zb, w0, w1, q0, q1, t0, t1, KORD_B2, is_b2=True)
        if uabs <= 0.0065:
            gu, elu, ku, mgu, _ = run_u()
            if gu:
                details[f'PNeP_{idx}'] = {'good': True, 'ch': 'B2U', 'k': ku, 'ell': round(elu, 3), 'mg': round(mgu, 4), 'u': round(uabs, 6)}
                worst_mg = min(worst_mg, mgu)
                continue
            if uabs >= 0.004:
                gb, elb, kb, mgb, _ = run_b2()
                if gb:
                    details[f'PNeP_{idx}'] = {'good': True, 'ch': 'B2QR', 'k': kb, 'ell': round(elb, 3), 'mg': round(mgb, 4), 'u': round(uabs, 6)}
                    worst_mg = min(worst_mg, mgb)
                    continue
                mg_eff = max(mgu, mgb)
                details[f'PNeP_{idx}'] = {'good': False, 'u': round(uabs, 6), 'u_res': [ku, round(elu, 3), round(mgu, 4)], 'b2_res': [kb, round(elb, 3), round(mgb, 4)]}
            else:
                mg_eff = mgu
                details[f'PNeP_{idx}'] = {'good': False, 'u': round(uabs, 6), 'u_res': [ku, round(elu, 3), round(mgu, 4)]}
        else:
            gb, elb, kb, mgb, _ = run_b2()
            if gb:
                details[f'PNeP_{idx}'] = {'good': True, 'ch': 'B2QR', 'k': kb, 'ell': round(elb, 3), 'mg': round(mgb, 4), 'u': round(uabs, 6)}
                worst_mg = min(worst_mg, mgb)
                continue
            gu, elu, ku, mgu, _ = run_u()
            if gu:
                details[f'PNeP_{idx}'] = {'good': True, 'ch': 'B2U', 'k': ku, 'ell': round(elu, 3), 'mg': round(mgu, 4), 'u': round(uabs, 6)}
                worst_mg = min(worst_mg, mgu)
                continue
            mg_eff = max(mgu, mgb)
            details[f'PNeP_{idx}'] = {'good': False, 'u': round(uabs, 6), 'u_res': [ku, round(elu, 3), round(mgu, 4)], 'b2_res': [kb, round(elb, 3), round(mgb, 4)]}
        all_ok = False
        worst_mg = min(worst_mg, mg_eff)
        if not full_report:
            break
    return (all_ok, {'ok': all_ok, 'worst_mg': round(worst_mg, 4), 'u_range': [round(min(u_vals), 6), round(max(u_vals), 6)] if u_vals else [], 'details': details})

def split_box(box, axis):
    w0, w1, q0, q1, t0, t1 = box
    if axis == 'w':
        m = (w0 + w1) / 2
        return [(w0, m, q0, q1, t0, t1), (m, w1, q0, q1, t0, t1)]
    if axis == 't':
        m = (t0 + t1) / 2
        return [(w0, w1, q0, q1, t0, m), (w0, w1, q0, q1, m, t1)]
    if axis == 'q':
        m = (q0 + q1) / 2
        return [(w0, w1, q0, m, t0, t1), (w0, w1, m, q1, t0, t1)]
    raise ValueError(axis)
