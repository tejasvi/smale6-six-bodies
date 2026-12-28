#!/usr/bin/env python3
"""Writes the Lean text of one box (p, K, eta), p from 0 on, and one class (files PO)."""
import importlib.util, os, sys, time
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
import mpmath as mp

VEN = os.path.dirname(os.path.abspath(__file__))


def _load(name, path):
    s_ = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s_)
    s_.loader.exec_module(m)
    return m


pe = _load('pe6', VEN + '/pole_emit.py')
zt = _load('pzt', VEN + '/po_zs_trees.py')
pc, pl, cm, gk, SC = pe.pc, pe.pl, pe.cm, pe.gk, pe.SC
var, add, sub, mul, cst, C, nsq, cube = pc.var, pc.add, pc.sub, pc.mul, pc.cst, pc.C, pc.nsq, pc.cube
ONE, ZERO = pc.ONE, pc.ZERO
mp.mp.dps = 50

ZS_ROWS, ZS_JG = zt.make_trees(pc)
CI1 = cst(0, SC)
SIG_MAP = {
    1: {4: add(var(4), mul(mul(CI1, var(0)), var(5))),
        5: add(var(6), mul(mul(CI1, var(0)), var(7))),
        6: add(var(8), mul(mul(CI1, var(0)), var(9))),
        7: add(var(10), mul(CI1, var(11)))},
    2: {4: add(var(4), mul(mul(CI1, mul(var(0), var(0))), var(5))),
        5: add(var(6), mul(mul(CI1, var(0)), var(7))),
        6: add(var(8), mul(mul(CI1, mul(var(0), var(0))), var(9))),
        7: add(var(10), mul(mul(CI1, var(0)), var(11)))},
}
KE_HI = Fr(64, 1)
CLASSES = ['11', '1w', 'w1', 'ww', 'ww2']
_SL_ZS = {}
_SL_P = {}


def csubst_ce(sig, e):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return sig.get(e[1], e)
    if t in ('add', 'sub', 'mul'):
        return (t, csubst_ce(sig, e[1]), csubst_ce(sig, e[2]))
    if t in ('neg', 'conj'):
        return (t, csubst_ce(sig, e[1]))
    raise ValueError(t)


def sepORCE():
    return sub(nsq(sub(mul(C(2), var(4)), mul(var(0), var(6)))), nsq(mul(var(0), var(6))))


def x3bPs_ce(s, j):
    t3 = mul(C(256), cube(nsq(pe.x3sCE(s))))
    if j == 0:
        return sub(t3, mul(cube(nsq(var(0))), cube(nsq(pe.x0sCE()))))
    if j == 1:
        return sub(t3, cube(nsq(var(4))))
    if j == 2:
        return sub(t3, cube(nsq(pe.x2sCE())))
    return ZERO


def zsepD_ok(D1, D2):
    a1 = (D1['cR'][0], list(D1['V'][0][:4]), D1['rR'][0])
    a2 = (D2['cR'][0], list(D2['V'][0][:4]), D2['rR'][0])
    return gk.arad(a1, D1['h']) + gk.arad(a2, D2['h']) < abs(a1[0] - a2[0])


def sl_pole(sg, cn):
    key = (sg, cn)
    if key not in _SL_P:
        A_ce, B_ce = cm.CLASSES[cn][0], cm.CLASSES[cn][1]
        ch = pc.pchart(sg, A_ce, B_ce)
        _SL_P[key] = (ch, [[gk.slope3(ch['F'][i], 4 + j, 8) for j in range(4)] for i in range(4)])
    return _SL_P[key]


def sl_zs(cn, sg):
    key = (cn, sg)
    if key not in _SL_ZS:
        rows = ZS_ROWS[key]
        _SL_ZS[key] = [[gk.slope3(rows[i], 4 + j, 12) for j in range(8)] for i in range(8)]
    return _SL_ZS[key]


def pole_roots_at(p_, K_, eta_, A, B, cn=None):
    """Find the 4 P- and 4 P+ pole roots DIRECTLY in the pole charts via exact p=0 quartic
    X1^4 - (K + sg*eta) X1 + 1 = 0 + deterministic p-continuation in 4x4 chart Newton.
    Never lands on A6 or B31, works down to p_ = 0, and is ~10x faster than 14-root heavy-first homotopy."""
    fam = {}
    s3 = mp.sqrt(3)
    A_ce, B_ce = (cm.CLASSES[cn][0], cm.CLASSES[cn][1]) if cn is not None else (None, None)
    for sg in (-1, 1):
        # Exact p=0 roots of X1^4 - (K + sg*eta) X1 + 1 = 0
        # Slight perturbation if right on the double-root fold |K + sg*eta| ~ 4 / 3^(3/4)
        c0 = K_ + sg * eta_
        rs = mp.polyroots([1, 0, 0, -c0, 1])
        zs0 = []
        for X1 in rs:
            Y0 = X1
            Y2 = -mp.mpf(1)
            Y3 = (Y0 + (A - B) * X1) / (2 * sg * X1)
            zs0.append([X1, Y0, Y2, Y3])
        if p_ == 0 or cn is None:
            fam[sg] = zs0
            continue
        ch, _ = sl_pole(sg, cn)

        def newton_at(z_in, pv):
            env_p = {0: pv, 1: K_, 2: eta_, 3: s3}
            def FPn(zv):
                env = dict(env_p)
                env.update({4 + j: zv[j] for j in range(4)})
                return [pc.ce_eval(ch['F'][i], env) for i in range(4)]
            z = list(z_in)
            for _ in range(40):
                try:
                    Jz = pc.num_jac(FPn, z)
                    st = mp.lu_solve(Jz, -mp.matrix(FPn(z)))
                except Exception:
                    return None
                z = [z[j] + st[j] for j in range(4)]
                if mp.norm(st) < mp.mpf(10) ** -38 * (1 + mp.norm(mp.matrix(z))):
                    return z if mp.norm(mp.matrix(FPn(z))) < mp.mpf(10) ** -25 else None
            return z if mp.norm(mp.matrix(FPn(z))) < mp.mpf(10) ** -25 else None

        def distinct4(lst, pv):
            if any(z is None for z in lst) or len(lst) != 4:
                return False
            for i in range(4):
                # Reject B31 / zero roots (|x0s| = |X1^2 + p Y0| ~ p^4 eta^2 < 1e-4), while keeping genuine
                # small pole roots at large K (e.g. K=7.5, alpha=0.25 where |X1| ~ 0.018, |x0s| ~ 0.01!).
                if abs(lst[i][0] ** 2 + pv * lst[i][1]) < mp.mpf(1) / 10000:
                    return False
                for j in range(i + 1, 4):
                    if abs(lst[i][0] - lst[j][0]) < mp.mpf(10) ** -10:
                        return False
            return True

        # Try direct 1-step Newton from p=0, 4-step real continuation, then complex-arc gamma-trick continuations
        # (going around any real fold branch point in both half-planes!)
        got = None
        for nsteps, gamma in ((1, mp.mpc(0)), (4, mp.mpc(0)), (12, mp.mpc(0, 0.35)), (12, mp.mpc(0, -0.35)),
                              (24, mp.mpc(0, 0.5)), (24, mp.mpc(0, -0.5))):
            cur = [list(z) for z in zs0]
            ok_c = True
            for st_i in range(1, nsteps + 1):
                t = mp.mpf(st_i) / nsteps
                pv = p_ * (t + gamma * t * (1 - t))
                nxt = [newton_at(z, pv) for z in cur]
                if not distinct4(nxt, pv):
                    ok_c = False
                    break
                cur = nxt
            if ok_c:
                got = cur
                break
        if got is None:
            # Near a fold (where two roots merge/split between p=0 and p_), try perturbed complex starts around zs0
            # or fall back to pe.roots filtered strictly by |X1| > 0.05
            m = [p_ ** 2, p_ ** 2 * (1 - p_ * K_), p_ ** 3 * eta_]
            xBs = []
            if abs(A * B - 1) > mp.mpf(10) ** -20:
                ee = m[2]
                def Fb(Y):
                    return mp.matrix([ee * ee * Y[0] ** 2 - (m[0] * Y[1] + m[1] * Y[2] + Y[3]),
                                      ee * ee * Y[1] ** 2 - (Y[0] + m[1] * Y[2] + A * Y[3]),
                                      ee * ee * Y[2] ** 2 - (Y[0] + m[0] * Y[1] + B * Y[3]),
                                      Y[3] ** 2 - (Y[0] + A * m[0] * Y[1] + B * m[1] * Y[2])])
                def Jb(Y):
                    return mp.matrix([[2 * ee * ee * Y[0], -m[0], -m[1], -1], [-1, 2 * ee * ee * Y[1], -m[1], -A],
                                      [-1, -m[0], 2 * ee * ee * Y[2], -B], [-1, -A * m[0], -B * m[1], 2 * Y[3]]])
                for Y0 in pe.c31.famB31_start(m[0], m[1], A, B):
                    Yb = cm.newton(Fb, Jb, Y0)
                    xBs.append([ee * ee * Yb[0], ee * ee * Yb[1], ee * ee * Yb[2], ee * ee * Yb[3]])
            full, _ = pe.roots(m, A, B, xBs)
            pole_cands = [y for y in full if abs(y[1] / p_) > mp.mpf(1) / 20 and abs(y[1] + y[2]) < abs(y[1] - y[2])]
            if len(pole_cands) >= 8:
                ordP = sorted(pole_cands, key=lambda y: abs(y[1] + y[2]))[:8]
                ordM = sorted(ordP, key=lambda y: abs(y[3] + y[1]) / max(abs(y[3] - y[1]), mp.mpf(10) ** -30))
                sl_ = ordM[:4] if sg < 0 else ordM[4:]
                got = [[y[1] / p_, (y[0] / p_ ** 2 - (y[1] / p_) ** 2) / p_,
                        (y[2] / p_ + y[1] / p_) / p_, (y[3] / p_ - sg * y[1] / p_) / p_] for y in sl_]
            else:
                got = zs0
        fam[sg] = got
    return fam


def build_pair_z(sg, cn, za, zb, env0, pcP, hP, Frows4):
    """Exact mirror of pl.build using pole-chart roots za, zb directly (NO division by p -> regular at p0 = 0!)."""
    A_ce, B_ce = cm.CLASSES[cn][0], cm.CLASSES[cn][1]
    ch = pl.make(pe.PCNS, sg, A_ce, B_ce)
    Ev, Od = pl.evod(pe.PCNS, sg)
    ua = [za[0], za[0] * za[0], za[1], za[2], za[3]]
    ub = [zb[0], zb[0] * zb[0], zb[1], zb[2], zb[3]]
    w = pl.start(ua, ub)

    def Fw(z, pr=None):
        env = dict(env0 if pr is None else pr)
        env.update({4 + j: z[j] for j in range(10)})
        return [pc.ce_eval(ch['F'][i], env) for i in range(10)]

    for _ in range(80):
        Jz = pc.num_jac(Fw, w)
        st = mp.lu_solve(Jz, -mp.matrix(Fw(w)))
        w = [w[j] + st[j] for j in range(10)]
        if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(w))):
            break
    Jz = pc.num_jac(Fw, w)
    Fp = pc.num_jac(lambda pv: Fw(w, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
    sl = [[gk.slope3(ch['F'][i], 4 + j, 14) for j in range(10)] for i in range(10)]
    D = {'k': 4, 'n': 10, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
    # Overflow-safe Krawczyk tune + check
    k, n = 4, 10
    Ji = mp.inverse(Jz); dy = -(Ji * Fp)
    D['V'] = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(k)] for j in range(n)] + \
             [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(k)] for j in range(n)]
    Mi = mp.inverse(cm.realify(Jz))
    D['Y'] = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(2 * n)] for a_ in range(2 * n)]
    D['cR'] = [int(mp.nint(SC * mp.re(w[j]))) for j in range(n)]
    D['cI'] = [int(mp.nint(SC * mp.im(w[j]))) for j in range(n)]
    D['rR'] = [1] * n; D['rI'] = [1] * n
    _, _, r = gk.tune(D, slopes=sl)
    D['rR'], D['rI'] = r[:n], r[n:]
    okk, _, _ = gk.kcheckA(D, slopes=sl)
    Z = gk.zinv(D); okz = pe.zinvOK_safe(D, Z)
    D['Z'] = Z
    if not (okk and okz):
        return D, None, {'ok': False}
    ub5 = pl.ubound(gk, D, 5)
    E = pl.csqrt(ub5 * SC)
    for j in range(3):
        ubj = pl.ubound(gk, D, 7 + j)
        E = max(E, pl.csqrt(-((-(ub5 * ubj * ubj)) // SC)))
    D['E'] = E
    zz = gk.caeval(var(9), gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
    br = abs(zz[0][0]) + gk.arad(zz[0], D['h']); bi = abs(zz[1][0]) + gk.arad(zz[1], D['h'])
    B2r = mp.sqrt(mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC * mp.mpf('1.02') + mp.mpf(10) ** -20
    B2 = int(mp.ceil(SC * B2r)) + 1
    D['B2'] = B2
    kA = sub(nsq(Ev), mul(cst(B2, 0), nsq(Od)))
    kB = sub(mul(cst(B2, 0), cst(B2, 0)), nsq(var(9)))
    okA = pe.posA(D, kA); okB = pe.posA(D, kB)
    Dc = pl.dc4(pe.PCNS, D, E, Frows4)
    oknz = cm.nzA(Dc, 0)
    return D, Dc, {'ok': bool(okA and okB and oknz)}


def build_zs_rec(cn, sg, z, env0, pcP, hP, thrPB):
    """Build an 8-real-unknown scaled-imaginary Krawczyk record (PoleOnlyZsDefsV1.zsOKP)."""
    ordk = 2 if cn == 'ww' else 1
    rows = ZS_ROWS[(cn, sg)]
    jg = ZS_JG[(ordk, sg)]
    sig = SIG_MAP[ordk]
    pc_ = env0[0]
    if pc_ <= 0:
        return None, False
    if ordk == 1:
        u = [mp.re(z[0]), mp.im(z[0]) / pc_, mp.re(z[1]), mp.im(z[1]) / pc_,
             mp.re(z[2]), mp.im(z[2]) / pc_, mp.re(z[3]), mp.im(z[3])]
    else:
        u = [mp.re(z[0]), mp.im(z[0]) / (pc_ * pc_), mp.re(z[1]), mp.im(z[1]) / pc_,
             mp.re(z[2]), mp.im(z[2]) / (pc_ * pc_), mp.re(z[3]), mp.im(z[3]) / pc_]

    def FZ(uv, pr=None):
        env = dict(env0 if pr is None else pr)
        env.update({4 + j: uv[j] for j in range(8)})
        return [mp.re(pc.ce_eval(rows[i], env)) for i in range(8)]

    for _ in range(40):
        try:
            Jr = pc.num_jac(FZ, u)
            st = mp.lu_solve(Jr, -mp.matrix(FZ(u)))
        except Exception:
            return None, False
        u = [u[j] + st[j] for j in range(8)]
        if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(u))):
            break
    if mp.norm(mp.matrix(FZ(u))) > mp.mpf(10) ** -20:
        return None, False
    Jr = pc.num_jac(FZ, u)
    Fp = pc.num_jac(lambda pv: FZ(u, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
    try:
        Ji = mp.inverse(Jr)
    except Exception:
        return None, False
    du = -(Ji * Fp)
    D = {'k': 4, 'n': 8, 'F': rows, 'pc': list(pcP), 'h': list(hP)}
    # REAL box: cI = 0 and imaginary V rows = 0 (FarPoleE1.Zs.realBox = true!)
    D['cR'] = [int(mp.nint(SC * mp.re(u[j]))) for j in range(8)]
    D['cI'] = [0] * 8
    D['V'] = [[int(mp.nint(SC * mp.re(du[j, t]))) for t in range(4)] for j in range(8)] + [[0] * 4 for _ in range(8)]
    # realify(Jr) = block_diag(Jr, Jr) since Jr is purely real
    Ymat = [[0] * 16 for _ in range(16)]
    for a_ in range(8):
        for c_ in range(8):
            v = int(mp.nint(SC * mp.re(Ji[a_, c_])))
            Ymat[a_][c_] = v
            Ymat[8 + a_][8 + c_] = v
    D['Y'] = Ymat
    D['rR'] = [1] * 8; D['rI'] = [1] * 8
    slZ = sl_zs(cn, sg)
    try:
        _, _, r = gk.tune(D, slopes=slZ)
        D['rR'], D['rI'] = r[:8], r[8:]
        okk, _, _ = gk.kcheckA(D, slopes=slZ)
        Z = gk.zinv(D); okz = pe.zinvOK_safe(D, Z)
    except Exception:
        return None, False
    D['Z'] = Z; D['jn'] = 0
    if not (okk and okz and cm.nzA(D, 0)):
        return None, False
    envc = dict(env0); envc.update({4 + j: u[j] for j in range(8)})
    jgv = mp.re(pc.ce_eval(jg, envc))
    sgn = 1 if jgv >= 0 else -1
    cr = sgn * SC
    if not pe.posA(D, mul(cst(cr, 0), jg)):
        return None, False
    if not pe.posA(D, csubst_ce(sig, pe.lbX0sCE(thrPB))):
        return None, False
    if not pe.posA(D, csubst_ce(sig, sepORCE())):
        return None, False
    D['_phase'] = (cr, 0)
    D['_is_zs'] = True
    D['_ordk'] = ordk
    D['_u'] = u
    return D, True


def _item_x1_x3(D, sg, pc_):
    if D.get('_is_zs'):
        u = D['_u']; ordk = D['_ordk']
        if ordk == 1:
            x1 = mp.mpc(u[0], pc_ * u[1]); y3 = mp.mpc(u[6], u[7])
        else:
            x1 = mp.mpc(u[0], pc_ * pc_ * u[1]); y3 = mp.mpc(u[6], pc_ * u[7])
    else:
        x1 = mp.mpc(D['cR'][0], D['cI'][0]) / SC
        y3 = mp.mpc(D['cR'][3], D['cI'][3]) / SC
    return x1, sg * x1 + pc_ * y3


def separator_T(DM, DP, pc_, sigM=None, sigP=None):
    """Generalized P-/P+ separator (c1r, c1i, c3r, c3i, t) with optional csubst sigM / sigP."""
    x1M, x3M = _item_x1_x3(DM, -1, pc_)
    x1P, x3P = _item_x1_x3(DP, +1, pc_)
    d1, d3 = x1P - x1M, x3P - x3M
    cands = []
    nm = mp.sqrt(abs(d1) ** 2 + abs(d3) ** 2)
    if nm > 0:
        cands.append((mp.conj(d1) / nm, mp.conj(d3) / nm))
    if abs(d3) > 0:
        cands.append((mp.mpc(0), mp.conj(d3) / abs(d3)))
    if abs(d1) > 0:
        cands.append((mp.conj(d1) / abs(d1), mp.mpc(0)))
    for c1, c3 in cands:
        c1r, c1i = int(mp.nint(SC * mp.re(c1))), int(mp.nint(SC * mp.im(c1)))
        c3r, c3i = int(mp.nint(SC * mp.re(c3))), int(mp.nint(SC * mp.im(c3)))
        vM = mp.re(c1 * x1M + c3 * x3M); vP = mp.re(c1 * x1P + c3 * x3P)
        t = int(mp.nint(SC * (vM + vP) / 2))
        eM = pe.sepMCE2(c1r, c1i, c3r, c3i, t)
        eP = pe.sepPCE2(c1r, c1i, c3r, c3i, t)
        if sigM is not None:
            eM = csubst_ce(sigM, eM)
        if sigP is not None:
            eP = csubst_ce(sigP, eP)
        if pe.posA(DM, eM) and pe.posA(DP, eP):
            return True, (c1r, c1i, c3r, c3i, t)
    return False, None


def build_ponly_z(box, cn, DFP=0.35, ww_curve=True, jitter=True):
    """Build a complete PoleOnlyZsV1 certificate (certOKPoleOnly0 or certOKPoleOnlyZ) for one box and class.
    strictly widening [pcP - hP, pcP + hP] by ~10^-18 so box coverage is preserved identically)."""
    p0, p1, K0, K1, h0, h1 = [mp.mpf(Fr(v).numerator) / Fr(v).denominator for v in box]
    pcP, hP, _, _ = pc.boxparams(p0, p1, K0, K1, h0, h1)
    if jitter:
        JPC = (1000003, 1000033, 1000037)
        JH  = (1000038, 1000080, 1000098)  # even + boxparams's odd (+1) => odd hP[t] too!
        pcP = [pcP[0] + JPC[0], pcP[1] + JPC[1], pcP[2] + JPC[2], pcP[3]]
        hP  = [hP[0]  + JH[0],  hP[1]  + JH[1],  hP[2]  + JH[2],  hP[3]]
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    A, B, _, _ = cm.coef(cn, mp.mpf(pe.S3C) / SC)
    pc_, Kc, etac = [mp.mpf(pcP[t]) / SC for t in range(3)]
    notes, info = [], {'esc': [], 'nzs': 0}
    fam = pole_roots_at(pc_, Kc, etac, A, B, cn)
    env0 = {0: pc_, 1: Kc, 2: etac, 3: mp.sqrt(3)}
    Ds = {-1: [], 1: []}; Cl = {-1: [], 1: []}; Zs = {-1: [], 1: []}
    Y2m = mp.mpf(0); esc = False
    p_hi, h_hi = Fr(box[1]), Fr(box[5])
    thrPB = int((p_hi ** 8 * h_hi ** 4 * KE_HI * SC).__ceil__()) + 1
    sepOR = sepORCE()
    ordk = 2 if cn == 'ww' else 1
    sig = SIG_MAP[ordk] if cn != '11' else None

    for sg in (-1, 1):
        ch, slP = sl_pole(sg, cn)
        def FPn(z, prm=None, ch=ch):
            env = dict(env0 if prm is None else prm)
            env.update({4 + j: z[j] for j in range(4)})
            return [pc.ce_eval(ch['F'][i], env) for i in range(4)]
        zs = []
        for z0 in fam[sg]:
            z = list(z0)
            for _ in range(60):
                try:
                    Jz = pc.num_jac(FPn, z)
                    st = mp.lu_solve(Jz, -mp.matrix(FPn(z)))
                except Exception:
                    break
                z = [z[j] + st[j] for j in range(4)]
                if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(z))):
                    break
            zs.append(z)
        pairs = sorted((abs(zs[i][0] - zs[j][0]), i, j) for i in range(4) for j in range(i + 1, 4))
        pidx, plist = set(), []
        for (dd, i0, j0) in pairs:
            if dd >= DFP:
                break
            if i0 in pidx or j0 in pidx:
                continue
            pidx |= {i0, j0}; plist.append((dd, i0, j0))
        for (dd, i0, j0) in plist:
            try:
                Dp, Dc, pinfo = build_pair_z(sg, cn, zs[i0], zs[j0], env0, pcP, hP, ch['F'])
            except Exception as ex:
                Dp, Dc, pinfo = None, None, {'ok': False, 'exc': str(ex)[:50]}
            if not pinfo.get('ok'):
                notes.append('PAIR fail sg %+d' % sg)
            else:
                if not pe.posA(Dc, sepOR):
                    notes.append('PAIR sepOR sg %+d' % sg)
                try:
                    Y2m = max(Y2m, pc.absbound(Dc, var(6)))
                except Exception:
                    notes.append('PAIR bound')
                Dc['_pair'] = Dp; Cl[sg].append(Dc)
        for i, z in enumerate(zs):
            if i in pidx:
                continue
            Jz = pc.num_jac(FPn, z)
            Fp = pc.num_jac(lambda pv, z=z, FPn=FPn: FPn(z, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
            envg = dict(env0); envg.update({4 + j: z[j] for j in range(4)})
            gl = pc.ce_eval(ch['gL'], envg)
            cc = mp.conj(gl) / abs(gl) if abs(gl) > 0 else mp.mpf(1)
            D = {'k': 4, 'n': 4, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
            try:
                rec = pe.recordK2_safe(D, z, Jz, Fp, slP, ch['gL'], cc, [pe.lbX0sCE(thrPB), sepOR])
            except Exception as ex:
                notes.append('P rec exc sg %+d %s' % (sg, str(ex)[:40]))
                return False, None, notes, info
            if rec['kill'] is True:
                if not (rec['kcheckA'] and rec['zinvOK'] and cm.nzA(D, 0) and all(rec['extra'])):
                    notes.append('P rec fail sg %+d' % sg)
                D['_phase'] = rec['phase']; D['_z'] = z; D['_esc'] = False
                Ds[sg].append(D)
                continue
            # Plain kill failed! Only try scaled-imaginary kill when plain Krawczyk succeeded (so it's truly a kill failure,
            # not an oversized box!) and the root is near-real (|Im(X1)| < 0.25).
            if cn != '11' and rec['kcheckA'] and abs(mp.im(z[0])) < mp.mpf('0.25'):
                Dz, okz = build_zs_rec(cn, sg, z, env0, pcP, hP, thrPB)
                if okz:
                    Zs[sg].append(Dz); info['nzs'] += 1
                    continue
            # Otherwise allow escaper ONLY for class 11, or ww/ww2 strictly inside RECSLABS_s0_v1 when ww_curve=True
            s_ = sg > 0
            w1hit = pe.match_w1_slab(box, cn) if (ww_curve and cn in ('ww', 'ww2')) else None
            allow_esc = (cn == '11') or (w1hit is not None)
            if (allow_esc and rec['kcheckA'] and rec['zinvOK'] and cm.nzA(D, 0) and all(rec['extra'])
                    and pe.posA(D, pe.nonRegCE()) and all(pe.posA(D, x3bPs_ce(s_, j)) for j in range(3))):
                esc = True
                info['esc'].append((sg, len(Ds[sg])))
                if w1hit is not None:
                    info['w1rec'] = w1hit
                D['_phase'] = (SC, 0); D['_z'] = z; D['_esc'] = True
                Ds[sg].append(D)
            else:
                notes.append('P kill fail sg %+d' % sg)
                D['_phase'] = (SC, 0); D['_z'] = z; D['_esc'] = False
                Ds[sg].append(D)

        # Same-sign disjointness
        for i in range(len(Ds[sg])):
            for j in range(i + 1, len(Ds[sg])):
                if not cm.disjA(Ds[sg][i], Ds[sg][j]):
                    notes.append('disjP %+d' % sg)
        for Dc in Cl[sg]:
            for D in Ds[sg]:
                if not cm.disjA(D, Dc):
                    notes.append('disjRC %+d' % sg)
        for i in range(len(Cl[sg])):
            for j in range(i + 1, len(Cl[sg])):
                if not cm.disjA(Cl[sg][i], Cl[sg][j]):
                    notes.append('disjCC %+d' % sg)
        for i in range(len(Zs[sg])):
            for j in range(i + 1, len(Zs[sg])):
                if not zsepD_ok(Zs[sg][i], Zs[sg][j]):
                    notes.append('zsepZZ %+d' % sg)
        for Dz in Zs[sg]:
            for D in Ds[sg]:
                if not zsepD_ok(D, Dz):
                    notes.append('zsepRZ %+d' % sg)
            for Dc in Cl[sg]:
                if not zsepD_ok(Dc, Dz):
                    notes.append('zsepCZ %+d' % sg)

    # Cluster ubY2 & phase_x0
    thrY2 = int(mp.ceil(SC * mp.mpf('1.01') * Y2m ** 2)) + 1 if (Cl[-1] or Cl[1]) else 1
    for sg in (-1, 1):
        for Dc in Cl[sg]:
            if not pe.posA(Dc, pe.ubY2CE(thrY2)):
                notes.append('cl ubY2 %+d' % sg)
            okx, phR, phI, thrS = pl.phase_x0(pe.PCNS, gk, Dc, thrPB)
            if not okx:
                notes.append('PAIR x0ph %+d' % sg)
            Dc['_pair']['phR'], Dc['_pair']['phI'], Dc['_pair']['thrS'] = phR, phI, thrS

    # Cross-sign separators across all 9 {R, C, Z}_M x {R, C, Z}_P blocks
    seps = {}
    blocks = [
        ('sRR', Ds[-1], Ds[1], None, None),
        ('sRC', Ds[-1], Cl[1], None, None),
        ('sCR', Cl[-1], Ds[1], None, None),
        ('sCC', Cl[-1], Cl[1], None, None),
        ('sRZ', Ds[-1], Zs[1], None, sig),
        ('sCZ', Cl[-1], Zs[1], None, sig),
        ('sZR', Zs[-1], Ds[1], sig, None),
        ('sZC', Zs[-1], Cl[1], sig, None),
        ('sZZ', Zs[-1], Zs[1], sig, sig),
    ]
    for key, LM, LP, sM, sP in blocks:
        mat = []
        for DM in LM:
            row = []
            for DP in LP:
                ok, tup = separator_T(DM, DP, pc_, sM, sP)
                if not ok:
                    notes.append('sep %s' % key)
                    tup = (0, 0, 0, 0, 0)
                row.append(tup)
            mat.append(row)
        seps[key] = mat

    cnt = len(Ds[-1]) + len(Zs[-1]) + len(Ds[1]) + len(Zs[1]) + 2 * (len(Cl[-1]) + len(Cl[1]))
    if cnt != 8:
        notes.append('count %d' % cnt)
    escrecs = ','.join(('%s%d' % ('P' if s_ > 0 else 'M', idx)) for (s_, idx) in info['esc']) or '-'
    data = {'pcP': pcP, 'hP': hP, 'RM': Ds[-1], 'RP': Ds[1], 'CM': Cl[-1], 'CP': Cl[1],
            'ZM': Zs[-1], 'ZP': Zs[1], 'seps': seps, 'thrPB': thrPB, 'thrY2': thrY2,
            'esc': esc, 'escrecs': escrecs, 'w1rec': info.get('w1rec', '-'), 'singular': singular}
    return (not notes), data, notes, info


def _li(xs):
    return '[' + ', '.join(str(v) for v in xs) + ']'


def _lli(xss):
    return '[' + ', '.join(_li(r) for r in xss) + ']'


def _rec_lean(D, is_zs=False):
    cr, ci = D['_phase']
    return ('{ cR := %s, cI := %s, V := %s, rR := %s, rI := %s, Y := %s, Z := %s, jn := 0, kill := .g (%d) (%d) }'
            % (_li(D['cR']), _li(D['cI']), _lli(D['V']), _li(D['rR']), _li(D['rI']),
               _lli(D['Y']), _lli(D['Z']), cr, ci))


def _cl_lean(Dc):
    D = Dc['_pair']
    return ('{ cR := %s, cI := %s, V := %s, rR := %s, rI := %s, Y := %s, Z := %s, E := %d, B2 := %d, phR := %d, phI := %d, thrS := %d }'
            % (_li(D['cR']), _li(D['cI']), _lli(D['V']), _li(D['rR']), _li(D['rI']),
               _lli(D['Y']), _lli(D['Z']), D['E'], D['B2'], D['phR'], D['phI'], D['thrS']))


def _seps_lean(mat):
    return '[' + ', '.join('[' + ', '.join('(%d, %d, %d, %d, %d)' % t for t in row) + ']' for row in mat) + ']'


def _rat(s):
    f = Fr(s)
    if f.denominator == 1:
        return '(%d : ℝ)' % f.numerator
    return '((%d : ℝ) / %d)' % (f.numerator, f.denominator)


def lean_text(modname, box, cn, data):
    """The Lean text: one check by the kernel for each record, one for the separations, then the theorem (FarPoleP1.PoleOnlyZsV1)."""
    AB_MAP = {
        '11': ('1', '1', 'cOne', 'cOne', 'hAB_11M'),
        '1w': ('1', 'om', 'cOne', 'cOm', 'hAB_1wM'),
        'w1': ('om', '1', 'cOm', 'cOne', 'hAB_w1M'),
        'ww': ('om', 'om', 'cOm', 'cOm', 'hAB_wwM'),
        'ww2': ('om', 'om ^ 2', 'cOm', 'cOm2', 'hAB_ww2M'),
    }
    a_l, b_l, A_l, B_l, hAB_l = AB_MAP[cn]
    use_z = bool(data['ZM'] or data['ZP'])
    esc_s = 'true' if data['esc'] else 'false'
    fab_n = 6 if cn == 'ww2' else 7
    p0s, p1s, K0s, K1s, h0s, h1s = [_rat(v) for v in box]
    imports = ['import FarPoleP1.PoleOnlyZsV1']
    if use_z:
        imports.append(f'import FarPoleP1.PoleOnlyZsK{cn}V1')
    ordk = 2 if cn == 'ww' else 1
    sig_l = 'sigP2' if ordk == 2 else 'sigP1'
    jg_l = 'zsJgP2' if ordk == 2 else 'zsJgP1'
    im_l = 'zsP2_im' if ordk == 2 else 'zsP1_im'
    rows_l = f'zsRowsP{cn}'
    fe_l = f'zsP{cn}_FE'

    L = imports + [
        '',
        'set_option autoImplicit false',
        'set_option maxHeartbeats 16000000',
        'set_option maxRecDepth 100000',
        '',
        f'namespace {modname}',
        'open HA1.GK L8B.F1.Iv P1CN.B4 P1CN.B4.Cert RegMhR1.Mix RegMhR1.Mix31 FarPole1.Pole FarPoleE1.Gen FarPoleE1.Zs FarPoleP1.Fold',
        '',
        f'noncomputable def pcP : List Int := {_li(data["pcP"])}',
        f'noncomputable def hP : List Int := {_li(data["hP"])}',
        f'noncomputable def thrPB : Int := {data["thrPB"]}',
        f'noncomputable def thrY2 : Int := {data["thrY2"]}',
    ]
    for pref, lst, fn in (('rM', data['RM'], lambda D: _rec_lean(D, False)),
                          ('rP', data['RP'], lambda D: _rec_lean(D, False)),
                          ('cM', data['CM'], _cl_lean),
                          ('cP', data['CP'], _cl_lean),
                          ('zM', data['ZM'], lambda D: _rec_lean(D, True)),
                          ('zP', data['ZP'], lambda D: _rec_lean(D, True))):
        for i, it in enumerate(lst):
            ty = 'ClRecP' if pref.startswith('c') else 'Rec'
            L.append(f'noncomputable def {pref}{i} : {ty} := {fn(it)}')
    L.append('noncomputable def rsM : List Rec := [' + ', '.join(f'rM{i}' for i in range(len(data['RM']))) + ']')
    L.append('noncomputable def rsP : List Rec := [' + ', '.join(f'rP{i}' for i in range(len(data['RP']))) + ']')
    L.append('noncomputable def clsM : List ClRecP := [' + ', '.join(f'cM{i}' for i in range(len(data['CM']))) + ']')
    L.append('noncomputable def clsP : List ClRecP := [' + ', '.join(f'cP{i}' for i in range(len(data['CP']))) + ']')
    if use_z:
        L.append('noncomputable def zsM : List Rec := [' + ', '.join(f'zM{i}' for i in range(len(data['ZM']))) + ']')
        L.append('noncomputable def zsP : List Rec := [' + ', '.join(f'zP{i}' for i in range(len(data['ZP']))) + ']')
    skeys = ['sRR', 'sRC', 'sCR', 'sCC'] + (['sRZ', 'sCZ', 'sZR', 'sZC', 'sZZ'] if use_z else [])
    for sk in skeys:
        L.append(f'noncomputable def {sk} : List (List (Int × Int × Int × Int × Int)) := {_seps_lean(data["seps"][sk])}')

    # Per-record split decide +kernel theorems
    for i in range(len(data['RM'])):
        L.append(f'private theorem okM{i} : recOKPOZ {esc_s} false {A_l} {B_l} pcP hP thrPB rM{i} = true := by decide +kernel')
    for i in range(len(data['RP'])):
        L.append(f'private theorem okP{i} : recOKPOZ {esc_s} true {A_l} {B_l} pcP hP thrPB rP{i} = true := by decide +kernel')
    for i in range(len(data['CM'])):
        L.append(f'private theorem okCM{i} : clOKPO false {A_l} {B_l} pcP hP thrPB thrY2 cM{i} = true := by decide +kernel')
    for i in range(len(data['CP'])):
        L.append(f'private theorem okCP{i} : clOKPO true {A_l} {B_l} pcP hP thrPB thrY2 cP{i} = true := by decide +kernel')
    if use_z:
        for i in range(len(data['ZM'])):
            L.append(f'private theorem okZM{i} : zsOKP ({rows_l} false) ({jg_l} false) {sig_l} pcP hP thrPB zM{i} = true := by decide +kernel')
        for i in range(len(data['ZP'])):
            L.append(f'private theorem okZP{i} : zsOKP ({rows_l} true) ({jg_l} true) {sig_l} pcP hP thrPB zP{i} = true := by decide +kernel')

    ok_names = ([f'okM{i}' for i in range(len(data['RM']))] +
                [f'okP{i}' for i in range(len(data['RP']))] +
                [f'okCM{i}' for i in range(len(data['CM']))] +
                [f'okCP{i}' for i in range(len(data['CP']))] +
                ([f'okZM{i}' for i in range(len(data['ZM']))] + [f'okZP{i}' for i in range(len(data['ZP']))] if use_z else []))
    oks_s = ', '.join(ok_names)

    if not use_z:
        L.append(f'private theorem okRecs : certRecsPO0 {esc_s} {A_l} {B_l} pcP hP rsM rsP clsM clsP thrPB thrY2 = true := by')
        L.append(f'  simp only [certRecsPO0, rsM, rsP, clsM, clsP, List.all_cons, List.all_nil, Bool.and_true, {oks_s}]')
        L.append(f'private theorem okRest : certRestPO {A_l} {B_l} pcP hP rsM rsP clsM clsP sRR sRC sCR sCC = true := by decide +kernel')
        L.append(f'private theorem ok : certOKPoleOnly0 {esc_s} {A_l} {B_l} pcP hP rsM rsP clsM clsP sRR sRC sCR sCC thrPB thrY2 = true :=')
        L.append(f'  certOKPoleOnly0_of_split {esc_s} {A_l} {B_l} pcP hP rsM rsP clsM clsP sRR sRC sCR sCC thrPB thrY2 okRecs okRest')
    else:
        L.append(f'private theorem okRecs : certRecsPOZ {esc_s} {A_l} {B_l} ({rows_l} false) ({rows_l} true) ({jg_l} false) ({jg_l} true) {sig_l} pcP hP rsM rsP clsM clsP zsM zsP thrPB thrY2 = true := by')
        L.append(f'  simp only [certRecsPOZ, certRecsPO0, rsM, rsP, clsM, clsP, zsM, zsP, List.all_cons, List.all_nil, Bool.and_true, {oks_s}]')
        L.append(f'private theorem okRest : certRestPOZ {A_l} {B_l} ({rows_l} false) ({rows_l} true) {sig_l} pcP hP rsM rsP clsM clsP zsM zsP sRR sRC sCR sCC sRZ sCZ sZR sZC sZZ = true := by decide +kernel')
        L.append(f'private theorem ok : certOKPoleOnlyZ {esc_s} {A_l} {B_l} ({rows_l} false) ({rows_l} true) ({jg_l} false) ({jg_l} true) {sig_l} pcP hP rsM rsP clsM clsP zsM zsP sRR sRC sCR sCC sRZ sCZ sZR sZC sZZ thrPB thrY2 = true :=')
        L.append(f'  certOKPoleOnlyZ_of_split {esc_s} {A_l} {B_l} ({rows_l} false) ({rows_l} true) ({jg_l} false) ({jg_l} true) {sig_l} pcP hP rsM rsP clsM clsP zsM zsP sRR sRC sCR sCC sRZ sCZ sZR sZC sZZ thrPB thrY2 okRecs okRest')

    L += [
        'private theorem hgM : allGM rsM = true := by decide +kernel',
        'private theorem hgP : allGM rsP = true := by decide +kernel',
        'private theorem hs3P : |Real.sqrt 3 - ((pcP.getD 3 0 : Int) : ℝ) / ((SC : Int) : ℝ)| ≤ ((hP.getD 3 0 : Int) : ℝ) / ((SC : Int) : ℝ) := by',
        '  simpa [pcP, hP, S3Cm, S3Hm] using hs3M',
        f'private theorem hpP : ((pcP.getD 0 0 : Int) : ℝ) / ((SC : Int) : ℝ) - ((hP.getD 0 0 : Int) : ℝ) / ((SC : Int) : ℝ) ≤ {p0s} ∧ {p1s} ≤ ((pcP.getD 0 0 : Int) : ℝ) / ((SC : Int) : ℝ) + ((hP.getD 0 0 : Int) : ℝ) / ((SC : Int) : ℝ) := by',
        '  norm_num [pcP, hP, L8B.F1.Iv.SC]',
        f'private theorem hKP : ((pcP.getD 1 0 : Int) : ℝ) / ((SC : Int) : ℝ) - ((hP.getD 1 0 : Int) : ℝ) / ((SC : Int) : ℝ) ≤ {K0s} ∧ {K1s} ≤ ((pcP.getD 1 0 : Int) : ℝ) / ((SC : Int) : ℝ) + ((hP.getD 1 0 : Int) : ℝ) / ((SC : Int) : ℝ) := by',
        '  norm_num [pcP, hP, L8B.F1.Iv.SC]',
        f'private theorem hηP : ((pcP.getD 2 0 : Int) : ℝ) / ((SC : Int) : ℝ) - ((hP.getD 2 0 : Int) : ℝ) / ((SC : Int) : ℝ) ≤ {h0s} ∧ {h1s} ≤ ((pcP.getD 2 0 : Int) : ℝ) / ((SC : Int) : ℝ) + ((hP.getD 2 0 : Int) : ℝ) / ((SC : Int) : ℝ) := by',
        '  norm_num [pcP, hP, L8B.F1.Iv.SC]',
        f'private theorem hsBP : {p1s} ^ 8 * {h1s} ^ 4 * ((64 : ℚ) : ℝ) ≤ ((thrPB : Int) : ℝ) / ((SC : Int) : ℝ) := by',
        '  norm_num [thrPB, L8B.F1.Iv.SC]',
    ]

    hlen_rhs = (f'Or.inr ⟨by simp only [hFABn, rsM, rsP, clsM, clsP' + (', zsM, zsP' if use_z else '') + ', List.length_cons, List.length_nil]; norm_num, rfl, rfl⟩'
                if cn == 'ww2' else
                f'Or.inl (by simp only [hFABn, rsM, rsP, clsM, clsP' + (', zsM, zsP' if use_z else '') + ', List.length_cons, List.length_nil]; norm_num)')
    sig_f = 'sigP2_facts' if ordk == 2 else 'sigP1_facts'

    def call_box(thm_base):
        if not use_z:
            return (f'  {thm_base}0_box {esc_s} ({a_l}) ({b_l}) {A_l} {B_l} {hAB_l} pcP hP rsM rsP clsM clsP sRR sRC sCR sCC thrPB thrY2\n'
                    f'    hgM hgP hs3P {p0s} {p1s} {K0s} {K1s} {h0s} {h1s} ((64 : ℚ) : ℝ) (by norm_num) hpP hKP hηP hsBP\n'
                    f'    p K η hp hpos hd hK hη hηpos FAB hFAB ({hlen_rhs}) ok')
        return (f'  {thm_base}Z_box {esc_s} ({a_l}) ({b_l}) {A_l} {B_l} {hAB_l} ({rows_l} false) ({rows_l} true) ({jg_l} false) ({jg_l} true) {sig_l} {ordk}\n'
                f'    ({fe_l} false) ({fe_l} true) ({im_l} false) ({im_l} true) {sig_f}\n'
                f'    pcP hP rsM rsP clsM clsP zsM zsP sRR sRC sCR sCC sRZ sCZ sZR sZC sZZ thrPB thrY2\n'
                f'    hgM hgP hs3P {p0s} {p1s} {K0s} {K1s} {h0s} {h1s} ((64 : ℚ) : ℝ) (by norm_num) hpP hKP hηP hsBP\n'
                f'    p K η hp hpos hd hK hη hηpos FAB hFAB ({hlen_rhs}) ok')

    hdr = (f'(p K η : ℝ) (hp : {p0s} ≤ p ∧ p ≤ {p1s}) (hpos : 0 < p) (hd : 0 < 1 - p * K)\n'
           f'    (hK : {K0s} ≤ K ∧ K ≤ {K1s}) (hη : {h0s} ≤ η ∧ η ≤ {h1s}) (hηpos : 0 < η)\n'
           f'    (FAB : EP1G1.Gen.Fam (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) ({a_l}) ({b_l}))\n'
           f'    (hFABn : FAB.n = {fab_n})\n'
           f'    (hFAB : ∀ k x, x ∈ FAB.B k → Complex.normSq (x 1 - x 2) < Complex.normSq (x 1 + x 2) ∨\n'
           f'      Complex.normSq (x 0) < (p ^ 3 * η) ^ 4 * ((64 : ℚ) : ℝ))')

    if not data['esc']:
        L += [
            f'theorem census {hdr} :',
            f'    ClassCensusAllM (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) ({a_l}) ({b_l}) :=',
            call_box('classCensusAll_poleOnly').replace(f' {esc_s} ', ' ', 1),
            '',
            f'end {modname}',
            f'#print axioms {modname}.census',
        ]
    else:
        L += [
            f'theorem censusX {hdr} :',
            f'    ∀ y : Fin 4 → ℂ, y ≠ 0 → (∀ i, y i ^ 2 = linZ (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) (zN ({a_l}) ({b_l})) y i) →',
            f'      (RegY y ∨ ∃ j : Fin 4, 16 * ‖y 3‖ ^ 3 ≤ ‖y j‖ ^ 3) →',
            f'      gE (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) y ≠ 0 :=',
            call_box('classCensusX_poleOnly'),
            '',
            f'theorem escAt {hdr} :',
            f'    ClassEscAt (ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η]) ({a_l}) ({b_l}) (escAtP0 {A_l} {B_l} pcP hP rsM rsP p K η) :=',
            call_box('classEscAt_poleOnly'),
            '',
            f'end {modname}',
            f'#print axioms {modname}.censusX',
            f'#print axioms {modname}.escAt',
        ]

    return '\n'.join(L) + '\n'
