"""As region_e, with two records in the H family where two roots change places."""
from fractions import Fraction as Fr
import mpmath as mp
import chart_w as wc
cm, g1, SC = wc.cm, wc.g1, wc.SC
mp.mp.dps = 60
CL = [('11', '1', '1', 'cOne', 'cOne', 'hAB_11M', False), ('1w', '1', 'om', 'cOne', 'cOm', 'hAB_1wM', False),
      ('w1', 'om', '1', 'cOm', 'cOne', 'hAB_w1M', False), ('ww', 'om', 'om', 'cOm', 'cOm', 'hAB_wwM', False),
      ('ww2', 'om', 'om ^ 2', 'cOm', 'cOm2', 'hAB_ww2M', True)]
MC = {'11': 12, '1w': 10, 'w1': 20, 'ww': 14, 'ww2': 16}


def hsign(sig, kind):
    """CE mirrors of EP1G1.MixRegI.hSgP13 / hSgM13 / hSgP12 / hSgM12 and EP1G1.WChart.hSg23 (pos = sig > 0)"""
    qp, W, al, ep, s1, T, G0, G1, G2, Z0, Z1, Z2, Z3, q6 = wc.hp_parts(sig)
    aZ1 = wc.mul(al, Z1)
    if kind == 'P13':
        return wc.sub(wc.nsqe(wc.add(aZ1, Z3)), wc.nsqe(wc.sub(aZ1, Z3)))
    if kind == 'M13':
        return wc.sub(wc.nsqe(wc.sub(aZ1, Z3)), wc.nsqe(wc.add(aZ1, Z3)))
    if kind == 'P12':
        return wc.sub(wc.nsqe(wc.add(aZ1, Z2)), wc.nsqe(wc.sub(aZ1, Z2)))
    if kind == 'M12':
        return wc.sub(wc.nsqe(wc.sub(aZ1, Z2)), wc.nsqe(wc.add(aZ1, Z2)))
    if kind == '23':
        if sig > 0:
            return wc.sub(wc.nsqe(wc.sub(Z2, Z3)), wc.nsqe(wc.add(Z2, Z3)))
        return wc.sub(wc.nsqe(wc.add(Z2, Z3)), wc.nsqe(wc.sub(Z2, Z3)))
    raise ValueError(kind)


SG = {(s, k): hsign(s, k) for s in (1, -1) for k in ('P13', 'M13', 'P12', 'M12', '23')}
# mirror of EP1G1.MixRegI.eSgM13 (old E chart: pv 0 = c, pv 1 = al, pv 2 = et; yv = Y)
ESGM13 = wc.sub(wc.nsqe(wc.sub(wc.mul(wc.mul(wc.pv(2), wc.pv(1)), wc.yv(1)), wc.yv(3))),
                wc.nsqe(wc.add(wc.mul(wc.mul(wc.pv(2), wc.pv(1)), wc.yv(1)), wc.yv(3))))
# mirrors of EP1G1.MixRegI.eSgP12 / eSgP23
ESGP12 = wc.sub(wc.nsqe(wc.add(wc.mul(wc.pv(1), wc.yv(1)), wc.yv(2))), wc.nsqe(wc.sub(wc.mul(wc.pv(1), wc.yv(1)), wc.yv(2))))
ESGP23 = wc.sub(wc.nsqe(wc.add(wc.mul(wc.pv(2), wc.yv(2)), wc.yv(3))), wc.nsqe(wc.sub(wc.mul(wc.pv(2), wc.yv(2)), wc.yv(3))))
ESG = {'M13': ESGM13, 'P12': ESGP12, 'P23': ESGP23}
EORDER = ('M13', 'P12', 'P23')
LEAN_SG = {'P13': 'hSgP13', 'M13': 'hSgM13', 'P12': 'hSgP12', 'M12': 'hSgM12'}


def coefs(cn):
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    s3 = mp.mpf(cm.S3C) / SC
    A, B, dA, dB = cm.coef(cn, s3)
    return A_ce, B_ce, A, B, singular


def fam_A6(cn, rng, info):
    A_ce, B_ce, A, B, _ = coefs(cn)
    pc, h = wc.fam_box(rng)
    envP = wc.envp_of(pc)
    F = g1.FR(A_ce, B_ce)
    sols = []
    for s3_ in (1, -1):
        Wp_ = 1 + envP[1] + s3_ * envP[2]
        for j in range(3):
            uu = g1.cbrt_c(Wp_, j)
            sols.append(wc.newtonCE(F, envP, [uu * uu, uu, uu, s3_ * uu]))
    b = int(mp.nint(SC * min(abs(X[0]) for X in sols) ** 2 / 4))
    sgn = wc.sub(wc.nsqe(wc.add(wc.yv(1), wc.yv(2))), wc.nsqe(wc.sub(wc.yv(1), wc.yv(2))))
    r = wc.family_records('A6', F, g1.gRCE, pc, h, sols, [cm.lbCE(b), sgn], info)
    return pc, h, b, r


def fam_Rp(cn, rng, info, div=4):
    A_ce, B_ce, A, B, _ = coefs(cn)
    pc, h = wc.fam_box(rng)
    env = wc.envp_of(pc)
    qc, wc_, ac = env[0], env[1], env[2]
    epc = wc_ ** 3 - 1 + ac
    F = wc.FRs(1, A_ce, B_ce)
    sols = []
    for j in range(3):
        Y1 = mp.expjpi(mp.mpf(2) * j / 3)
        u = [Y1 ** 2, Y1, -(1 + ac + (B - A) * epc) / 2, (A + ac * (1 - B) - A * epc) / 2]
        for t_ in range(1, 17):
            e2 = dict(env)
            e2[0] = qc * t_ / 16
            u = wc.newtonCE(F, e2, u)
        sols.append(u)
    b = int(mp.nint(SC * min(abs(u[0]) for u in sols) ** 2 / div))
    _, _, _, _, _, _, k_, _, Y1c, E2, E3, _, _ = wc.rp_parts(1)
    sgn12 = wc.sub(wc.nsqe(wc.sub(wc.mul(wc.TWO, Y1c), wc.mul(k_, E2))), wc.nsqe(wc.mul(k_, E2)))
    sgn13 = wc.sub(wc.nsqe(wc.add(wc.mul(wc.TWO, Y1c), wc.mul(k_, E3))), wc.nsqe(wc.mul(k_, E3)))
    r = wc.family_records('Rp', F, wc.gRs(1), pc, h, sols, [cm.lbCE(b), sgn12, sgn13], info)
    return pc, h, b, r


HROOT_TRIVIAL = mp.mpf(10) ** -8
HROOT_PS = ('0.9', '0.85', '0.8', '0.75', '0.7', '0.65')


TOL_MID = mp.mpf(10) ** -14
TOL_END = mp.mpf(10) ** -50
_HMEMO = {}


def newton_tol(F, envp, u, tol, it=100):
    """wc.newtonCE with a relative step tolerance argument (TOL_END = newtonCE's 1e-50)"""
    u = [mp.mpc(x) for x in u]
    for _ in range(it):
        env = dict(envp)
        for j in range(4):
            env[4 + j] = u[j]
        f = mp.matrix([wc.ceval(Fi, env) for Fi in F])
        J = wc.jac(F, env, [4, 5, 6, 7])
        st = mp.lu_solve(J, -f)
        u = [u[j] + st[j] for j in range(4)]
        if mp.norm(st) < tol * (1 + max(abs(x) for x in u)):
            break
    return u


def h_root(cn, sig, pc):
    """memoised per (class, sig, pc) (hp_modes asks three times for the same root); v7's continuation path
    (h_root_v7, loose Newton tolerance on the intermediate steps, full 1e-50 at the end); when it ends on the TRIVIAL root u = 0
    of FHs (max |u| < 1e-8, seen for U3 w1 H''(+1) near p -> 1), restart from a chart point p_s = W_s^(1/3) in HROOT_PS where
    v7 gives a non-trivial root and continue along the U3 chart path p_s -> p at fixed (q, w): W(t) = p(t)^3,
    al(t) = al + (W - W(t)) / 2, q'(t) = q' p^2 / p(t)^2 (any path is valid for the record; the Krawczyk check of the final
    root is unchanged)."""
    key = (cn, sig, tuple(pc))
    if key not in _HMEMO:
        if len(_HMEMO) > 4096:
            _HMEMO.clear()
        _HMEMO[key] = h_root_v8(cn, sig, pc)
    u, F, z0 = _HMEMO[key]
    return list(u), F, z0


def h_root_v8(cn, sig, pc):
    u, F, z0 = h_root_v7(cn, sig, pc)
    if max(abs(x) for x in u) >= HROOT_TRIVIAL:
        return u, F, z0
    env = wc.envp_of(pc)
    qt, Wt, at = env[0], env[1], env[2]
    if not (Wt > 0):
        return u, F, z0
    pt = mp.cbrt(Wt)
    for ps_ in HROOT_PS:
        ps = mp.mpf(ps_)
        if ps >= pt:
            continue
        def par(pp):
            return [int(mp.nint(SC * x)) for x in (qt * pt ** 2 / pp ** 2, pp ** 3, at + (Wt - pp ** 3) / 2)] + list(pc[3:])
        try:
            u2, F2, _ = h_root_v7(cn, sig, par(ps))
            if max(abs(x) for x in u2) < HROOT_TRIVIAL:
                continue
            n = max(12, int(mp.ceil(200 * (pt - ps))))
            for t_ in range(1, n + 1):
                pp = ps + (pt - ps) * t_ / n
                u2 = newton_tol(F2, wc.envp_of(par(pp)) if t_ < n else env, u2, TOL_MID if t_ < n else TOL_END)
        except Exception:
            continue
        if max(abs(x) for x in u2) < HROOT_TRIVIAL:
            continue
        e3 = dict(env)
        for j in range(4):
            e3[4 + j] = u2[j]
        if max(abs(wc.ceval(Fi, e3)) for Fi in F) > mp.mpf(10) ** -40 * (1 + max(abs(x) for x in u2)):
            continue
        Z0 = wc.hp_parts(sig)[9]
        return u2, F, abs(wc.ceval(Z0, e3))
    return u, F, z0


def h_root_v7(cn, sig, pc):
    A_ce, B_ce, A, B, _ = coefs(cn)
    env = wc.envp_of(pc)
    qc, Wc, ac = env[0], env[1], env[2]
    e00 = sig * (ac - 1)
    G2 = (A - B * ac - 1 - sig * B * e00) / (2 * ac)
    G1 = -G2
    T = (2 * sig * ac * ac * G1 + sig * (A - B * ac + ac) - A * e00) / (2 * ac * ac)
    G0 = -sig * T * (A - B * ac)
    u = [T, G0, G1, G2]
    F = wc.FHs(sig, A_ce, B_ce)
    for t_ in range(1, 31):
        e2 = dict(env)
        e2[0] = qc * t_ / 30
        e2[1] = Wc * t_ / 30
        u = newton_tol(F, e2, u, TOL_MID if t_ < 30 else TOL_END)
    Z0 = wc.hp_parts(sig)[9]
    e3 = dict(env)
    for j in range(4):
        e3[4 + j] = u[j]
    return u, F, abs(wc.ceval(Z0, e3))


HP_KM = (1.05, 1.2, 1.5, 2.0, 4, 'loose')
HDIVS = (1.25, 2, 4, 32, 128)
HM_KM = (1.05, 1.2, 1.5, 2.0, 3.0)


def h_alt_roots(cn, sig, pc, bad, ntry=40):
    """v9: other valid non-trivial roots of FHs(sig) at the family centre pc (Newton from deterministic pseudo-random starts:
    perturbations of the known roots and Gaussian starts, seeded by pc), excluding the roots in bad; valid = residual
    < 1e-30 (1 + |u|) and |g| >= 1e-6 |u|^3 (g = kill polynomial)"""
    import random as _r
    import hashlib as _h
    A_ce, B_ce = coefs(cn)[:2]
    F = wc.FHs(sig, A_ce, B_ce)
    G = wc.gHs(sig)
    env = wc.envp_of(pc)
    rnd = _r.Random(int(_h.sha256(repr((cn, sig, [int(x) for x in pc])).encode()).hexdigest()[:12], 16))
    found = []
    for k in range(ntry):
        if k % 2 == 0 and bad:
            b0 = bad[(k // 2) % len(bad)]
            st = [x * (1 + mp.mpc(rnd.gauss(0, 0.5), rnd.gauss(0, 0.5))) for x in b0]
        else:
            st = [mp.mpc(rnd.gauss(0, 2.5), rnd.gauss(0, 2.5)) for _ in range(4)]
        try:
            u = newton_tol(F, env, st, TOL_END, it=60)
        except Exception:
            continue
        e3 = dict(env)
        for j in range(4):
            e3[4 + j] = u[j]
        nu = max(abs(x) for x in u)
        if nu < HROOT_TRIVIAL or max(abs(wc.ceval(Fi, e3)) for Fi in F) > mp.mpf(10) ** -30 * (1 + nu):
            continue
        if abs(wc.ceval(G, e3)) < mp.mpf(10) ** -6 * nu ** 3:
            continue
        if any(max(abs(v[j] - u[j]) for j in range(4)) < mp.mpf(10) ** -20 for v in list(bad) + found):
            continue
        found.append(u)
    return found


def fam_H2(cn, sig, rng, signs, Kmults, info, roots):
    """H''(sig) family with SEVERAL roots (one record each, pairwise disjA checked by family_records), common
    extras [hUb KH, hLb bH] ++ signs: KH from the largest |Z0|, bH from the smallest; every record must pass base checks, the
    signs and the chosen bounds. Returns (pc, h, KH, bH, records, zmax) or records None."""
    pc, h = wc.fam_box(rng)
    F = wc.FHs(sig, *coefs(cn)[:2])
    Z0 = wc.hp_parts(sig)[9]
    zs = []
    for u in roots:
        e3 = dict(wc.envp_of(pc))
        for j in range(4):
            e3[4 + j] = u[j]
        zs.append(abs(wc.ceval(Z0, e3)))
    zmax, zmin = max(zs), min(zs)
    ex = [SG[(sig, k)] for k in signs]
    KHs = [int(mp.nint(SC * (m * zmax ** 2 + mp.mpf('0.05')))) if m != 'loose' else int(mp.nint(SC * 4 * (zmax ** 2 + 1)))
           for m in Kmults]
    bHs = [int(mp.nint(SC * zmin ** 2 / d)) for d in HDIVS]
    ub = [wc.sub(wc.cst(K, 0), wc.nsqe(Z0)) for K in KHs]
    lb = [wc.sub(wc.nsqe(Z0), wc.cst(b, 0)) for b in bHs]
    iP = {'ok': True, 'msg': []}
    r = wc.family_records('H%+d' % sig, F, wc.gHs(sig), pc, h, [list(u) for u in roots], ub + lb + ex, iP)
    if len(r) != len(roots) or any('disjA' in m for m in iP['msg']):
        info['ok'] = False
        info['msg'].append('H%+d x%d fail record/disjA' % (sig, len(roots)))
        return pc, h, 0, 0, None, zmax
    nK, nB = len(ub), len(lb)
    iK = iB = None
    for (D, rec, u) in r:
        if not (rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill']) or not all(rec['extra'][nK + nB:]):
            info['ok'] = False
            info['msg'].append('H%+d x%d fail base/sign' % (sig, len(roots)))
            return pc, h, 0, 0, None, zmax
        k_ = next((i for i in range(nK) if rec['extra'][i]), None)
        b_ = next((j for j in range(nB) if rec['extra'][nK + j]), None)
        if k_ is None or b_ is None:
            info['ok'] = False
            info['msg'].append('H%+d x%d fail ub/lb' % (sig, len(roots)))
            return pc, h, 0, 0, None, zmax
        iK = k_ if iK is None else max(iK, k_)
        iB = b_ if iB is None else max(iB, b_)
    KH, bH = KHs[iK], bHs[iB]
    iH = {'ok': True, 'msg': []}
    r2 = wc.family_records('H%+d' % sig, F, wc.gHs(sig), pc, h, [list(u) for u in roots], [ub[iK], lb[iB]] + ex, iH)
    if not iH['ok'] or len(r2) != len(roots):
        info['ok'] = False
        info['msg'].append('H%+d x%d fail recheck' % (sig, len(roots)))
        return pc, h, 0, 0, None, zmax
    return pc, h, KH, bH, r2, zmax


def fam_H(cn, sig, rng, signs, Kmults, info, u_override=None):
    """H''(sig) with extras [hUb KH, hLb bH] ++ signs (v6: one probe record with every candidate KH / bH extra, then the
    tightest passing KH and the largest passing bH re-recorded with exactly [hUb KH, hLb bH] ++ signs); v9: u_override
    replaces the continuation root (alternative roots for the E / H''(-1) assignment)"""
    pc, h = wc.fam_box(rng)
    if u_override is None:
        u, F, z0 = h_root(cn, sig, pc)
    else:
        u = list(u_override)
        F = wc.FHs(sig, *coefs(cn)[:2])
        e3 = dict(wc.envp_of(pc))
        for j in range(4):
            e3[4 + j] = u[j]
        z0 = abs(wc.ceval(wc.hp_parts(sig)[9], e3))
    Z0 = wc.hp_parts(sig)[9]
    ex = [SG[(sig, k)] for k in signs]
    KHs = [int(mp.nint(SC * (m * z0 ** 2 + mp.mpf('0.05')))) if m != 'loose' else int(mp.nint(SC * 4 * (z0 ** 2 + 1)))
           for m in Kmults]
    bHs = [int(mp.nint(SC * z0 ** 2 / d)) for d in HDIVS]
    ub = [wc.sub(wc.cst(K, 0), wc.nsqe(Z0)) for K in KHs]
    lb = [wc.sub(wc.nsqe(Z0), wc.cst(b, 0)) for b in bHs]
    iP = {'ok': True, 'msg': []}
    r = wc.family_records('H%+d' % sig, F, wc.gHs(sig), pc, h, [u], ub + lb + ex, iP)
    if not r:
        info['ok'] = False
        info['msg'].append('H%+d fail record z0=%.3f %s' % (sig, float(z0), ';'.join(iP['msg'])[:80]))
        return pc, h, 0, 0, None, z0
    rec = r[0][1]
    fl = rec['extra']
    nK, nB = len(ub), len(lb)
    base = rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill']
    sgn = fl[nK + nB:]
    iK = next((i for i in range(nK) if fl[i]), None)
    iB = next((j for j in range(nB) if fl[nK + j]), None)
    if not base or not all(sgn) or iK is None or iB is None:
        info['ok'] = False
        if not base:
            why = 'base k%d z%d n%d l%d' % (rec['kcheckA'], rec['zinvOK'], rec['nzA'], rec['kill'])
        elif not all(sgn):
            why = 'sign ' + ','.join(s for s, f in zip(signs, sgn) if not f)
        else:
            why = 'ub' if iK is None else 'lb'
        info['msg'].append('H%+d fail %s z0=%.3f' % (sig, why, float(z0)))
        return pc, h, 0, 0, None, z0
    KH, bH = KHs[iK], bHs[iB]
    iH = {'ok': True, 'msg': []}
    r = wc.family_records('H%+d' % sig, F, wc.gHs(sig), pc, h, [u], [ub[iK], lb[iB]] + ex, iH)
    if not iH['ok']:
        info['ok'] = False
        info['msg'].append('H%+d fail recheck z0=%.3f %s' % (sig, float(z0), ';'.join(iH['msg'])[:80]))
        return pc, h, 0, 0, None, z0
    return pc, h, KH, bH, r, z0


EPATHS = (((None, '0.05'), (None, None)), (('0.05', None), (None, None)), (('0.6', '0.3'), (None, None)),
          (('0.3', '0.1'), ('0.3', None), (None, None)), (('0.9', '0.1'), ('0.9', None), (None, None)),
          ((None, '0.5'), (None, None)), (('0.5', '0.95'), (None, None)))
EKM = (1.05, 1.2, 1.5, 2.0, 'loose')


def e_root(cn, env):
    """E-chart root at the box centre env: ray continuation from (al, et) = (0, 0); if |Y0| > 4, also the EPATHS waypoint
    continuations (residual-checked), keeping the root of least |Y0| (v6)"""
    A_ce, B_ce, A, B, singular = coefs(cn)
    kap = (A + B - 1) ** 2 - 4 * A * B
    if abs(kap) <= mp.mpf(10) ** -20:
        return None
    Y3 = kap / 2
    Ystart = [(1 - A - B) * Y3 / 2, (A - B - 1) * Y3 / 2, -(A - B + 1) * Y3 / 2, Y3]
    F = g1.FE(A_ce, B_ce)

    def track(waypoints):
        Yt = list(Ystart)
        prev = (mp.mpf(0), mp.mpf(0))
        for (wa, we) in waypoints:
            for t_ in range(1, 25):
                e2 = dict(env)
                e2[1] = prev[0] + (wa - prev[0]) * t_ / 24
                e2[2] = prev[1] + (we - prev[1]) * t_ / 24
                Yt = wc.newtonCE(F, e2, Yt)
            prev = (wa, we)
        return Yt

    def resid(Y):
        e3 = dict(env)
        for j in range(4):
            e3[4 + j] = Y[j]
        return max(abs(wc.ceval(Fi, e3)) for Fi in F)

    def valid(Y):
        try:
            my = max(abs(y) for y in Y)
            if not (my >= mp.mpf(10) ** -6) or resid(Y) >= mp.mpf(10) ** -30 * (1 + my):
                return False
            e3 = dict(env)
            for j in range(4):
                e3[4 + j] = Y[j]
            return abs(wc.ceval(g1.gECE, e3)) >= mp.mpf(10) ** -12 * (1 + my) ** 6
        except Exception:
            return False

    Yt = track([(env[1], env[2])])
    if abs(Yt[0]) > 4 or not valid(Yt):
        cands = [Yt] if valid(Yt) else []
        for path in EPATHS:
            wp = [(env[1] if a is None else mp.mpf(a), env[2] if e is None else mp.mpf(e)) for a, e in path]
            try:
                Y = track(wp)
                if valid(Y):
                    cands.append(Y)
            except Exception:
                pass
        if cands:
            Yt = min(cands, key=lambda Y: abs(Y[0]))
    return Yt


E_OVERRIDE = {}


def e_alt_roots(cn, pc, bad, ntry=40):
    """v10: other valid E-chart roots at the family centre pc (deterministic seeded Newton starts: perturbations of the known
    roots and Gaussian starts); valid exactly as e_root's filter (|Y| >= 1e-6, residual < 1e-30 (1 + |Y|),
    |gE| >= 1e-12 (1 + |Y|)^6); roots in bad excluded"""
    import random as _r
    import hashlib as _h
    A_ce, B_ce = coefs(cn)[:2]
    F = g1.FE(A_ce, B_ce)
    env = wc.envp_of(pc)
    rnd = _r.Random(int(_h.sha256(repr(('E', cn, [int(x) for x in pc])).encode()).hexdigest()[:12], 16))
    found = []
    for k in range(ntry):
        if k % 2 == 0 and bad:
            b0 = bad[(k // 2) % len(bad)]
            st = [x * (1 + mp.mpc(rnd.gauss(0, 0.6), rnd.gauss(0, 0.6))) for x in b0]
        else:
            st = [mp.mpc(rnd.gauss(0, 3), rnd.gauss(0, 3)) for _ in range(4)]
        try:
            Y = newton_tol(F, env, st, TOL_END, it=60)
        except Exception:
            continue
        e3 = dict(env)
        for j in range(4):
            e3[4 + j] = Y[j]
        my = max(abs(y) for y in Y)
        try:
            if not (my >= mp.mpf(10) ** -6) or max(abs(wc.ceval(Fi, e3)) for Fi in F) >= mp.mpf(10) ** -30 * (1 + my):
                continue
            if abs(wc.ceval(g1.gECE, e3)) < mp.mpf(10) ** -12 * (1 + my) ** 6:
                continue
        except Exception:
            continue
        if any(max(abs(v[j] - Y[j]) for j in range(4)) < mp.mpf(10) ** -20 for v in list(bad) + found):
            continue
        found.append(Y)
    found.sort(key=lambda Y: abs(Y[0]))
    return found


def fam_E(cn, rng, info, esigns=()):
    A_ce, B_ce, A, B, singular = coefs(cn)
    pc, h = wc.fam_box(rng)
    env = wc.envp_of(pc)
    Yt = E_OVERRIDE.get((cn, tuple(pc)))
    if Yt is None:
        Yt = e_root(cn, env)
    if Yt is None:
        return pc, h, 0, []
    sols = [Yt]
    y0 = abs(Yt[0])
    KEs = [int(mp.nint(SC * (m * y0 ** 2 + mp.mpf('0.05')))) if m != 'loose' else int(mp.nint(SC * 4 * (y0 ** 2 + 1)))
           for m in EKM]
    es = [ESG[k] for k in esigns]
    iP = {'ok': True, 'msg': []}
    r = wc.family_records('E', g1.FE(A_ce, B_ce), g1.gECE, pc, h, sols, [cm.ubCE(K) for K in KEs] + es, iP)
    if not r:
        info['ok'] = False
        info['msg'].append('E record fail y0=%.3f %s' % (float(y0), ';'.join(iP['msg'])[:80]))
        return pc, h, KEs[-1], r
    rec = r[0][1]
    fl = rec['extra']
    base = rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill']
    sg = fl[len(KEs):]
    iK = next((i for i in range(len(KEs)) if fl[i]), None)
    if not base or not all(sg) or iK is None:
        info['ok'] = False
        if not base:
            why = 'base t%d k%d z%d n%d l%d' % (rec['tune'], rec['kcheckA'], rec['zinvOK'], rec['nzA'], rec['kill'])
        elif not all(sg):
            why = 'sign ' + ','.join(s for s, f in zip(esigns, sg) if not f)
        else:
            why = 'ub'
        info['msg'].append('E fails %s y0=%.3f' % (why, float(y0)))
        return pc, h, KEs[-1], r
    KE = KEs[iK]
    iE = {'ok': True, 'msg': []}
    r = wc.family_records('E', g1.FE(A_ce, B_ce), g1.gECE, pc, h, sols, [cm.ubCE(KE)] + es, iE)
    if not iE['ok']:
        info['ok'] = False
        info['msg'].append('E fails recheck y0=%.3f %s' % (float(y0), ';'.join(iE['msg'])[:80]))
    return pc, h, KE, r


def ck(K, x, b):
    x = Fr(x)
    return K * x.numerator ** 4 <= x.denominator ** 4 * b


def hp_modes(cn, sig_rng, a1, p0, epl, info, base=()):
    """H''(+1) export: try S13, S12 (sign tests), then X0 (x0 vs 64 (eps c)^4)"""
    tried = []
    for mode in ('S13', 'S12', 'X0'):
        signs = list(base) + ({'S13': ['P13'], 'S12': ['P12'], 'X0': []}[mode])
        iH = {'ok': True, 'msg': []}
        pc, h, KH, bH, r, z0 = fam_H(cn, 1, sig_rng, signs, HP_KM, iH)
        if r is None:
            tried.append(mode + ':' + ';'.join(iH['msg'])[:40])
            continue
        if mode == 'X0':
            if not (epl > 0 and p0 > 0):
                tried.append('X0:epl')
                continue
            x6 = Fr(a1) / (Fr(p0) ** 3 * Fr(epl))
            if not ck(KH, x6, 64 * SC):
                tried.append('X0:bound')
                continue
            return mode, signs, pc, h, KH, bH, r, x6
        return mode, signs, pc, h, KH, bH, r, None
    info['ok'] = False
    info['msg'].append('Hp modes fail ' + '|'.join(tried))
    return None


def build4(cn, b):
    q0, q1, p0, p1, a0, a1 = b
    singular = cm.CLASSES[cn][4]
    epl = max(Fr(0), p0 ** 3 - 1 + a0)
    ehi = p1 ** 3 - 1 + a1
    if ehi <= 0 or a0 <= 0:
        return False, {'msg': ['ehi<=0 or a0<=0']}
    s1 = q1 * p1 ** 2
    info = {'ok': True, 'msg': []}
    pcP, hP, bP, rP = fam_A6(cn, [(Fr(0), s1), (a0, a1), (epl, ehi)], info)
    if not info['ok']:
        return False, info
    pcRp, hRp, bRp, rRp = fam_Rp(cn, [(q0, q1), (p0, p1), (a0, a1)], info)
    if not info['ok']:
        return False, info
    hm = hp_modes(cn, [(q0, q1), (p0 ** 3, p1 ** 3), (a0, a1)], a1, p0, epl, info)
    if hm is None:
        return False, info
    mode, signs, pcHp, hHp, KHp, bHp, rHp, x6 = hm
    pcE, hE, KE, rE = fam_E(cn, [(Fr(0), s1 ** 3), (a0, a1), (epl / a1, ehi / a0)], info)
    if not info['ok']:
        return False, info
    X = [q1 ** 2 * p1 * a1, ehi * s1 ** 2, q1 ** 2 * a1, ehi * q1 ** 2 * p1 ** 3, ehi * p1 ** 3 / a0]
    seps = [ck(KHp, X[0], bP), ck(KE, X[1], bP), ck(KHp, X[2], bRp), ck(KE, X[3], bRp), ck(KE, X[4], bHp)]
    esign = False
    if not seps[4] and mode == 'S13' and not singular:
        iE2 = {'ok': True, 'msg': []}
        pcE2, hE2, KE2, rE2 = fam_E(cn, [(Fr(0), s1 ** 3), (a0, a1), (epl / a1, ehi / a0)], iE2, esign=True)
        if iE2['ok']:
            pcE, hE, KE, rE, esign = pcE2, hE2, KE2, rE2, True
            seps = [ck(KHp, X[0], bP), ck(KE, X[1], bP), ck(KHp, X[2], bRp), ck(KE, X[3], bRp), True]
    ok = (all(seps) and min(bP, bRp, bHp) >= 0 and KE <= 64 * SC and len(rP) == 6 and len(rRp) == 3 and
          len(rHp) == 1 and len(rE) == (0 if singular else 1))
    if not ok:
        return False, {'msg': ['sep4 %s KE64 %s' % (''.join('1' if s else '0' for s in seps), KE <= 64 * SC)]}
    return True, {'pcP': pcP, 'hP': hP, 'pcRp': pcRp, 'hRp': hRp, 'pcHp': pcHp, 'hHp': hHp, 'pcE': pcE, 'hE': hE,
                  'bP': bP, 'bRp': bRp, 'KHp': KHp, 'bHp': bHp, 'KE': KE, 'rP': rP, 'rRp': rRp, 'rHp': rHp, 'rE': rE,
                  's1': s1, 'epl': epl, 'ehi': ehi, 'X': X, 'mode': mode, 'signs': signs, 'x6': x6, 'esign': esign}


def build3(cn, b):
    q0, q1, w0, w1, p0, p1 = b
    singular = cm.CLASSES[cn][4]
    wa = max(abs(w0), abs(w1))
    alo = 1 - (w1 ** 3 + p1 ** 3) / 2
    ahi = 1 - (w0 ** 3 + p0 ** 3) / 2
    ehi = (p1 ** 3 - w0 ** 3) / 2
    epl = max(Fr(0), (p0 ** 3 - w1 ** 3) / 2)
    if alo <= 0 or p0 <= 0 or ehi <= 0:
        return False, {'msg': ['alo/p0/ehi']}
    qpU = min(q1, q1 * wa ** 2 / p0 ** 2)
    shi = q1 * wa ** 2
    info = {'ok': True, 'msg': []}
    pcP, hP, bP, rP = fam_A6(cn, [(Fr(0), shi), (alo, ahi), (epl, ehi)], info)
    if not info['ok']:
        return False, info
    pcRp, hRp, bRp, rRp = fam_Rp(cn, [(Fr(0), qpU), (p0, p1), (alo, ahi)], info)
    if not info['ok']:
        return False, info
    hm = hp_modes(cn, [(Fr(0), qpU), (p0 ** 3, p1 ** 3), (alo, ahi)], ahi, p0, epl, info, base=('23',))
    if hm is None:
        return False, info
    mode, signs, pcHp, hHp, KHp, bHp, rHp, x6 = hm
    iM = {'ok': True, 'msg': []}
    pcHm, hHm, KHm, bHm, rHm, z0m = fam_H(cn, -1, [(q0, q1), (w0 ** 3, w1 ** 3), (alo, ahi)], ['23', 'M12', 'M13'],
                                         (1.2, 1.5, 2.0, 3.0), iM)
    if rHm is None:
        return False, iM
    pcE, hE, KE, rE = fam_E(cn, [(Fr(0), shi ** 3), (alo, ahi), (epl / ahi, ehi / alo)], info)
    if not info['ok']:
        return False, info
    X = {'X1': q1 ** 2 * wa * ahi, 'X3': ehi * shi ** 2, 'X4': q1 ** 2 * ahi, 'X8': ehi * q1 ** 2 * wa ** 3,
         'X10': ehi * wa ** 3 / alo, 'X11': ehi * p1 ** 3 / alo}
    seps = {'c2': ck(KHp, X['X1'], bP), 'c3': ck(KE, X['X3'], bP), 'c7': ck(KHp, X['X4'], bRp),
            'c9': ck(KE, X['X8'], bRp), 'c10': ck(KE, X['X10'], bHm), 'c11': ck(KE, X['X11'], bHp)}
    esign = False
    if not seps['c11'] and mode == 'S13' and not singular:
        iE2 = {'ok': True, 'msg': []}
        pcE2, hE2, KE2, rE2 = fam_E(cn, [(Fr(0), shi ** 3), (alo, ahi), (epl / ahi, ehi / alo)], iE2, esign=True)
        if iE2['ok']:
            pcE, hE, KE, rE, esign = pcE2, hE2, KE2, rE2, True
            seps = {'c2': ck(KHp, X['X1'], bP), 'c3': ck(KE, X['X3'], bP), 'c7': ck(KHp, X['X4'], bRp),
                    'c9': ck(KE, X['X8'], bRp), 'c10': ck(KE, X['X10'], bHm), 'c11': True}
    Mok = KHm * ahi.numerator ** 4 * 1 <= ahi.denominator ** 4 * MC[cn] * SC
    ok = (all(seps.values()) and Mok and min(bP, bRp, bHm, bHp, KHm) >= 0 and KE <= 64 * SC and len(rP) == 6 and
          len(rRp) == 3 and len(rHp) == 1 and len(rHm) == 1 and len(rE) == (0 if singular else 1))
    mval = float(Fr(KHm, SC) * ahi ** 4)
    if not ok:
        bad = [k for k, v in seps.items() if not v]
        return False, {'msg': ['sep3 %s M %s (%.3f / %d)' % (','.join(bad), Mok, mval, MC[cn])], 'mval': mval}
    return True, {'pcP': pcP, 'hP': hP, 'pcRp': pcRp, 'hRp': hRp, 'pcHp': pcHp, 'hHp': hHp, 'pcHm': pcHm, 'hHm': hHm,
                  'pcE': pcE, 'hE': hE, 'bP': bP, 'bRp': bRp, 'KHp': KHp, 'bHp': bHp, 'KHm': KHm, 'bHm': bHm, 'KE': KE,
                  'rP': rP, 'rRp': rRp, 'rHp': rHp, 'rHm': rHm, 'rE': rE, 'wa': wa, 'alo': alo, 'ahi': ahi,
                  'ehi': ehi, 'epl': epl, 'qpU': qpU, 'X': X, 'mode': mode, 'signs': signs, 'x6': x6, 'mval': mval, 'esign': esign}


def solve_seps(cn, singular, rngH, rngE, mode, msigns, hp, e0, need):
    """need = dict with keys 'EH', 'ERp', 'EM' -> True if the x0 check passed. Returns (hsigns, esigns, choice, Hfam, Efam) or None.
    choice: {'EH': 'x0'|'P13'|'M12'|'23', 'ERp': 'x0'|'P12'|'M13', 'EM': 'x0'|'P12'}"""
    eh = ['x0'] if need['EH'] else (['P13'] if 'P13' in msigns else []) + ['M12', '23']
    er = ['x0'] if need['ERp'] else ['P12', 'M13']
    em = ['x0'] if need.get('EM', True) else ['P12']
    if singular:
        # no E root: every E separation is vacuous; keep x0 choices (the Lean checks still need the integers to hold)
        if not (need['EH'] and need['ERp'] and need.get('EM', True)):
            return None
    for c1 in eh:
        for c2 in er:
            for c3 in em:
                es = set()
                hs = list(msigns)
                if c1 == 'P13': es.add('M13')
                if c1 == 'M12': es.add('P12'); hs = hs + (['M12'] if 'M12' not in hs else [])
                if c1 == '23': es.add('P23'); hs = hs + (['23'] if '23' not in hs else [])
                if c2 == 'P12': es.add('P12')
                if c2 == 'M13': es.add('M13')
                if c3 == 'P12': es.add('P12')
                esl = tuple(k for k in EORDER if k in es)
                Hfam = hp
                if hs != list(msigns):
                    iH = {'ok': True, 'msg': []}
                    pc, h, KH, bH, r, z0 = fam_H(cn, 1, rngH, hs, HP_KM, iH)
                    if r is None:
                        continue
                    Hfam = (pc, h, KH, bH, r)
                Efam = e0
                if esl:
                    iE = {'ok': True, 'msg': []}
                    Efam = fam_E(cn, rngE, iE, esigns=esl)
                    if not iE['ok']:
                        continue
                return hs, list(esl), {'EH': c1, 'ERp': c2, 'EM': c3}, Hfam, Efam
    return None


def build4v(cn, b):
    q0, q1, p0, p1, a0, a1 = b
    singular = cm.CLASSES[cn][4]
    epl = max(Fr(0), p0 ** 3 - 1 + a0)
    ehi = p1 ** 3 - 1 + a1
    if ehi <= 0 or a0 <= 0:
        return False, {'msg': ['ehi<=0 or a0<=0']}
    s1 = q1 * p1 ** 2
    info = {'ok': True, 'msg': []}
    pcP, hP, bP, rP = fam_A6(cn, [(Fr(0), s1), (a0, a1), (epl, ehi)], info)
    if not info['ok']:
        return False, info
    pcRp, hRp, bRp, rRp = fam_Rp(cn, [(q0, q1), (p0, p1), (a0, a1)], info)
    if not info['ok']:
        return False, info
    rngH = [(q0, q1), (p0 ** 3, p1 ** 3), (a0, a1)]
    hm = hp_modes(cn, rngH, a1, p0, epl, info)
    if hm is None:
        return False, info
    mode, msigns, pcHp, hHp, KHp, bHp, rHp, x6 = hm
    rngE = [(Fr(0), s1 ** 3), (a0, a1), (epl / a1, ehi / a0)]
    E0 = fam_E(cn, rngE, info)
    if not info['ok']:
        return False, info
    X = [q1 ** 2 * p1 * a1, ehi * s1 ** 2, q1 ** 2 * a1, ehi * q1 ** 2 * p1 ** 3, ehi * p1 ** 3 / a0]
    KE0 = E0[2]
    need = {'EH': ck(KE0, X[4], bHp), 'ERp': ck(KE0, X[3], bRp), 'EM': True}
    sol = solve_seps(cn, singular, rngH, rngE, mode, msigns, (pcHp, hHp, KHp, bHp, rHp), E0, need)
    if sol is None:
        return False, {'msg': ['sep4 EH %s ERp %s' % (need['EH'], need['ERp'])]}
    hs, es, choice, Hfam, Efam = sol
    pcHp, hHp, KHp, bHp, rHp = Hfam
    pcE, hE, KE, rE = Efam
    # re-check every x0 separation actually used with the final integers
    seps = [ck(KHp, X[0], bP), ck(KE, X[1], bP), ck(KHp, X[2], bRp)]
    if choice['ERp'] == 'x0': seps.append(ck(KE, X[3], bRp))
    if choice['EH'] == 'x0': seps.append(ck(KE, X[4], bHp))
    if mode == 'X0':
        seps.append(ck(KHp, x6, 64 * SC))
    ok = (all(seps) and min(bP, bRp, bHp) >= 0 and KE <= 64 * SC and len(rP) == 6 and len(rRp) == 3 and
          len(rHp) == 1 and len(rE) == (0 if singular else 1))
    if not ok:
        return False, {'msg': ['sep4b %s' % ''.join('1' if s else '0' for s in seps)]}
    return True, {'pcP': pcP, 'hP': hP, 'pcRp': pcRp, 'hRp': hRp, 'pcHp': pcHp, 'hHp': hHp, 'pcE': pcE, 'hE': hE,
                  'bP': bP, 'bRp': bRp, 'KHp': KHp, 'bHp': bHp, 'KE': KE, 'rP': rP, 'rRp': rRp, 'rHp': rHp, 'rE': rE,
                  's1': s1, 'epl': epl, 'ehi': ehi, 'X': X, 'mode': mode, 'signs': hs, 'x6': x6, 'esigns': es,
                  'choice': choice}


def build3v(cn, b):
    q0, q1, w0, w1, p0, p1 = b
    singular = cm.CLASSES[cn][4]
    wa = max(abs(w0), abs(w1))
    alo = 1 - (w1 ** 3 + p1 ** 3) / 2
    ahi = 1 - (w0 ** 3 + p0 ** 3) / 2
    ehi = (p1 ** 3 - w0 ** 3) / 2
    epl = max(Fr(0), (p0 ** 3 - w1 ** 3) / 2)
    if alo <= 0 or p0 <= 0 or ehi <= 0:
        return False, {'msg': ['alo/p0/ehi']}
    qpU = min(q1, q1 * wa ** 2 / p0 ** 2)
    wm = w0 if w0 >= 0 else (-w1 if w1 <= 0 else Fr(0))
    sL = q0 * wm ** 2
    qpL = q0 * wm ** 2 / p1 ** 2
    shi = q1 * wa ** 2
    info = {'ok': True, 'msg': []}
    pcP, hP, bP, rP = fam_A6(cn, [(sL, shi), (alo, ahi), (epl, ehi)], info)
    if not info['ok']:
        return False, info
    pcRp, hRp, bRp, rRp = fam_Rp(cn, [(qpL, qpU), (p0, p1), (alo, ahi)], info)
    if not info['ok']:
        return False, info
    rngH = [(qpL, qpU), (p0 ** 3, p1 ** 3), (alo, ahi)]
    hm = hp_modes(cn, rngH, ahi, p0, epl, info, base=('23',))
    if hm is None:
        return False, info
    mode, msigns, pcHp, hHp, KHp, bHp, rHp, x6 = hm
    iM = {'ok': True, 'msg': []}
    rngHm = [(q0, q1), (w0 ** 3, w1 ** 3), (alo, ahi)]
    pcHm, hHm, KHm, bHm, rHm, z0m = fam_H(cn, -1, rngHm, ['23', 'M12', 'M13'], HM_KM, iM)
    if rHm is None:
        return False, iM
    rngE = [(sL ** 3, shi ** 3), (alo, ahi), (epl / ahi, ehi / alo)]
    E0 = fam_E(cn, rngE, info)
    if not info['ok']:
        return False, info
    X = {'X1': q1 ** 2 * wa * ahi, 'X3': ehi * shi ** 2, 'X4': q1 ** 2 * ahi, 'X8': ehi * q1 ** 2 * wa ** 3,
         'X10': ehi * wa ** 3 / alo, 'X11': ehi * p1 ** 3 / alo}
    KE0 = E0[2]
    need = {'EH': ck(KE0, X['X11'], bHp), 'ERp': ck(KE0, X['X8'], bRp), 'EM': ck(KE0, X['X10'], bHm)}
    sol = solve_seps(cn, singular, rngH, rngE, mode, msigns, (pcHp, hHp, KHp, bHp, rHp), E0, need)
    if sol is None and not need['EM'] and not singular:
        # v9: the E root and the H''(-1) root may be the SAME solution (seen for class w1); try the other
        # non-trivial H''(-1) roots (each must pass the full H''(-1) record with its signs 23 / M12 / M13)
        uHm = rHm[0][2]
        for u_alt in h_alt_roots(cn, -1, pcHm, [uHm]):
            iM2 = {'ok': True, 'msg': []}
            c2 = fam_H(cn, -1, rngHm, ['23', 'M12', 'M13'], HM_KM, iM2, u_override=u_alt)
            if c2[4] is None:
                continue
            need2 = dict(need)
            need2['EM'] = ck(KE0, X['X10'], c2[3])
            sol2 = solve_seps(cn, singular, rngH, rngE, mode, msigns, (pcHp, hHp, KHp, bHp, rHp), E0, need2)
            if sol2 is not None:
                pcHm, hHm, KHm, bHm, rHm, z0m = c2
                need, sol = need2, sol2
                break
    if sol is None and not need['EM'] and not singular and E0[3]:
        # v10: or the OTHER E-chart roots (E root = the solution of smallest |x0| that is not the H''(-1) root; ehprobe3:
        # the third solution can lie below both); each candidate re-records the E family with the override root
        pcE_ = wc.fam_box(rngE)[0]
        keyE = (cn, tuple(pcE_))
        adopted = False
        for Y_alt in e_alt_roots(cn, pcE_, [E0[3][0][2]]):
            E_OVERRIDE[keyE] = Y_alt
            iE2 = {'ok': True, 'msg': []}
            E1 = fam_E(cn, rngE, iE2)
            if not iE2['ok'] or not E1[3]:
                continue
            need3 = {'EH': ck(E1[2], X['X11'], bHp), 'ERp': ck(E1[2], X['X8'], bRp), 'EM': ck(E1[2], X['X10'], bHm)}
            sol3 = solve_seps(cn, singular, rngH, rngE, mode, msigns, (pcHp, hHp, KHp, bHp, rHp), E1, need3)
            if sol3 is not None:
                E0, KE0, need, sol = E1, E1[2], need3, sol3
                adopted = True
                break
        if not adopted:
            E_OVERRIDE.pop(keyE, None)
    nHm = 1
    if sol is None and not need['EM'] and not singular:
        # v11: next to the surface where the two non-H''(+1) solutions S_a / S_b cross in |x0| (and agree in every sign test),
        # no pairwise separation of E from H''(-1) exists. Then H''(-1) records BOTH (two records, pairwise disjA, both with its
        # signs 23 / M12 / M13) and E records none with KE = 0 (as for the singular class): count 6 + 3 + 1 + 2 + 0 = 12, every
        # E separation holds trivially, H''(-1) is separated from A6 / R'(+1) / H''(+1) by its signs as before.
        uHm0 = rHm[0][2]
        for u_alt in h_alt_roots(cn, -1, pcHm, [uHm0]):
            iM3 = {'ok': True, 'msg': []}
            c3 = fam_H2(cn, -1, rngHm, ['23', 'M12', 'M13'], HM_KM, iM3, [uHm0, u_alt])
            if c3[4] is None:
                continue
            E00 = (E0[0], E0[1], 0, [])
            need0 = {'EH': True, 'ERp': True, 'EM': True}
            sol3 = solve_seps(cn, True, rngH, rngE, mode, msigns, (pcHp, hHp, KHp, bHp, rHp), E00, need0)
            if sol3 is not None:
                pcHm, hHm, KHm, bHm, rHm, z0m = c3
                need, sol, nHm = need0, sol3, 2
                break
    if sol is None:
        return False, {'msg': ['sep3 EH %s ERp %s EM %s' % (need['EH'], need['ERp'], need['EM'])]}
    hs, es, choice, Hfam, Efam = sol
    pcHp, hHp, KHp, bHp, rHp = Hfam
    pcE, hE, KE, rE = Efam

    def seps_of(bRp_):
        s_ = [ck(KHp, X['X1'], bP), ck(KE, X['X3'], bP), ck(KHp, X['X4'], bRp_)]
        if choice['ERp'] == 'x0': s_.append(ck(KE, X['X8'], bRp_))
        if choice['EM'] == 'x0': s_.append(ck(KE, X['X10'], bHm))
        if choice['EH'] == 'x0': s_.append(ck(KE, X['X11'], bHp))
        if mode == 'X0':
            s_.append(ck(KHp, x6, 64 * SC))
        return s_
    seps = seps_of(bRp)
    if not seps[2]:
        # v9: H''(+1) vs R'(+1) by |x0| (X4): retry the R'(+1) lower bound with min |Y0|^2 / 2 and / 1.5 instead of / 4
        for dv in (2, 1.5):
            iR = {'ok': True, 'msg': []}
            cR = fam_Rp(cn, [(qpL, qpU), (p0, p1), (alo, ahi)], iR, div=dv)
            if iR['ok'] and len(cR[3]) == 3 and ck(KHp, X['X4'], cR[2]):
                pcRp, hRp, bRp, rRp = cR
                seps = seps_of(bRp)
                break
    Mok = KHm * ahi.numerator ** 4 <= ahi.denominator ** 4 * MC[cn] * SC
    mval = float(Fr(KHm, SC) * ahi ** 4)
    if nHm == 2:
        okcount = len(rHm) == 2 and len(rE) == 0 and KE == 0
    else:
        okcount = len(rHm) == 1 and len(rE) == (0 if singular else 1)
    ok = (all(seps) and Mok and min(bP, bRp, bHm, bHp, KHm) >= 0 and KE <= 64 * SC and len(rP) == 6 and
          len(rRp) == 3 and len(rHp) == 1 and okcount)
    if not ok:
        return False, {'msg': ['sep3b %s M %s (%.3f / %d)' % (''.join('1' if s else '0' for s in seps), Mok, mval, MC[cn])], 'mval': mval}
    return True, {'pcP': pcP, 'hP': hP, 'pcRp': pcRp, 'hRp': hRp, 'pcHp': pcHp, 'hHp': hHp, 'pcHm': pcHm, 'hHm': hHm,
                  'pcE': pcE, 'hE': hE, 'bP': bP, 'bRp': bRp, 'KHp': KHp, 'bHp': bHp, 'KHm': KHm, 'bHm': bHm, 'KE': KE,
                  'rP': rP, 'rRp': rRp, 'rHp': rHp, 'rHm': rHm, 'rE': rE, 'wa': wa, 'alo': alo, 'ahi': ahi,
                  'ehi': ehi, 'epl': epl, 'qpU': qpU, 'wm': wm, 'sL': sL, 'qpL': qpL, 'X': X, 'mode': mode, 'signs': hs,
                  'x6': x6, 'mval': mval, 'esigns': es, 'choice': choice}
