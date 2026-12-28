#!/usr/bin/env python3
"""Writes the Lean text of one box (p, K, eta) and one class (files FB)."""
import importlib.util, os, sys, time, random, types
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
import mpmath as mp
VEN = os.path.dirname(os.path.abspath(__file__))


def load(name, path):
    s_ = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s_); s_.loader.exec_module(m)
    return m


pc = load('pc', VEN + '/pole_cert.py')
pl = load('pl', VEN + '/pair_lib_p1.py')
cm, gk, SC, S3C, S3H, c31 = pc.cm, pc.gk, pc.SC, pc.S3C, pc.S3H, pc.c31
var, add, sub, mul, cst, C, nsq, cube = pc.var, pc.add, pc.sub, pc.mul, pc.cst, pc.C, pc.nsq, pc.cube
ONE, ZERO = pc.ONE, pc.ZERO
mp.mp.dps = 50
PCNS = types.SimpleNamespace(**{k: getattr(pc, k) for k in dir(pc) if not k.startswith('__')})


def x0sCE(): return add(mul(var(4), var(4)), mul(var(0), var(5)))
def x2sCE(): return add(sub(ZERO, var(4)), mul(var(0), var(6)))
def x3sCE(s): return add(mul(ONE if s else sub(ZERO, ONE), var(4)), mul(var(0), var(7)))
def ubY2CE(thr): return sub(cst(thr, 0), nsq(var(6)))
def lbX0sCE(thr): return sub(nsq(x0sCE()), cst(thr, 0))
def sepACE(thr): return sub(nsq(add(var(5), var(6))), cst(thr, 0))
def nonRegCE(): return sub(cube(nsq(var(4))), mul(C(256), mul(cube(mul(var(0), var(0))), cube(nsq(x0sCE())))))
def sepMCE(cr, ci, t): return sub(cst(t, 0), mul(cst(cr, ci), x3sCE(False)))
def sepPCE(cr, ci, t): return sub(mul(cst(cr, ci), x3sCE(True)), cst(t, 0))


def xPCE(s, j):
    return [mul(mul(var(0), var(0)), x0sCE()), mul(var(0), var(4)), mul(var(0), x2sCE()), mul(var(0), x3sCE(s))][j]


def x3bCE(s, j): return sub(mul(C(256), cube(nsq(xPCE(s, 3)))), cube(nsq(xPCE(s, j))))


def posA_mg(D, e):
    a = gk.aeval_box(D, e)[0]
    ar = gk.arad(a, D['h'])
    return ar < a[0], mp.mpf(a[0] - ar) / SC


def posA(D, e):
    try:
        return posA_mg(D, e)[0]
    except (OverflowError, KeyError):
        return False


def zinvOK_safe(D, Z):
    m2 = 2 * D['n']
    r = gk.rad_list(D)
    for a in range(m2):
        s = 0
        for b in range(m2):
            g = (SC * SC if a == b else 0) - sum(Z[a][c] * D['Y'][c][b] for c in range(m2))
            s += abs(g) * r[b]
        if not s < SC * SC * r[a]:
            return False
    return True


def recordK2_safe(D, y, Jc, Fp, slopes, killbase, cc, extra):
    k, n = D['k'], D['n']
    Ji = mp.inverse(Jc); dy = -(Ji * Fp)
    D['V'] = [[int(mp.nint(SC * mp.re(dy[j, t]))) for t in range(k)] for j in range(n)] + \
             [[int(mp.nint(SC * mp.im(dy[j, t]))) for t in range(k)] for j in range(n)]
    Mi = mp.inverse(cm.realify(Jc))
    D['Y'] = [[int(mp.nint(SC * Mi[a_, c_])) for c_ in range(2 * n)] for a_ in range(2 * n)]
    D['cR'] = [int(mp.nint(SC * mp.re(y[j]))) for j in range(n)]; D['cI'] = [int(mp.nint(SC * mp.im(y[j]))) for j in range(n)]
    D['rR'] = [1] * n; D['rI'] = [1] * n
    okt, worst, r = gk.tune(D, slopes=slopes); D['rR'], D['rI'] = r[:n], r[n:]
    okk, wk, _ = gk.kcheckA(D, slopes=slopes)
    Z = gk.zinv(D); okz = zinvOK_safe(D, Z)
    jn = max(range(n), key=lambda j: abs(complex(y[j]))); oknz = cm.nzA(D, jn)
    oke = [posA_mg(D, e_)[0] for e_ in extra]
    D['Z'] = Z; D['jn'] = jn
    rec = {'tune': okt, 'kcheckA': okk, 'worst': wk, 'zinvOK': okz, 'nzA': oknz, 'kill': False,
           'killmargin': None, 'phase': None, 'extra': oke, 'rmax': max(r)}
    if not okk:
        return rec
    best = None
    for rot in (1, mp.expjpi(mp.mpf(1) / 4), mp.expjpi(-mp.mpf(1) / 4), mp.mpc(0, 1), mp.mpc(0, -1)):
        ph = cc * rot; cr, ci = int(mp.nint(SC * mp.re(ph))), int(mp.nint(SC * mp.im(ph)))
        try:
            okp, mg = posA_mg(D, mul(cst(cr, ci), killbase))
        except (OverflowError, KeyError):
            okp, mg = False, None
        if best is None or (mg is not None and best[1] is not None and mg > best[1]):
            best = (okp, mg, (cr, ci))
        if okp:
            rec['kill'], rec['killmargin'], rec['phase'] = True, mg, (cr, ci)
            return rec
    rec['killmargin'] = best[1] if best else None
    return rec


_W1_SLABS = None


def _load_w1_slabs():
    global _W1_SLABS
    if _W1_SLABS is not None:
        return _W1_SLABS
    path = os.path.join(os.path.dirname(VEN), 'data', 'edge_slabs_ww.tsv')
    out = {'ww': [], 'ww2': []}
    if os.path.exists(path):
        for ln in open(path):
            if not ln.strip() or ln.startswith('#') or ln.startswith('sheet\t'):
                continue
            f = ln.rstrip('\n').split('\t')
            cn = 'ww' if f[0] == 'WW' else ('ww2' if f[0] == 'WW2' else None)
            if cn is None:
                continue
            rec_id = f[1]; s1, s2 = Fr(f[4]), Fr(f[5])
            faces = []
            for col in f[6:10]:
                up_s, pl_s, Bs, Cs, nus, als, bes = col.split(',')
                faces.append((up_s == 'true', pl_s == 'true', Fr(Bs), Fr(Cs), Fr(nus), Fr(als), Fr(bes)))
            out[cn].append((rec_id, s1, s2, faces))
    _W1_SLABS = out
    return out


def _face_ok_box(face, p0, p1, K0, K1, h0, h1):
    up, pl, B, C_, nu, al, be = face
    if not pl:
        # Q(p, K, eta) = K + nu*eta - C*p is affine -> exact on the 8 box corners
        for p in (p0, p1):
            for K in (K0, K1):
                for h in (h0, h1):
                    Q = K + nu * h - C_ * p
                    if (Q > B) if up else (Q < B):
                        return False
        return True
    # plane face: c - a + nu*e = p^3*(K + nu*eta) vs al + be*p^2
    # Sound interval check over [p0,p1] x [K0,K1] x [h0,h1] (p0 >= 0)
    lin_vals = [K + nu * h for K in (K0, K1) for h in (h0, h1)]
    lmin, lmax = min(lin_vals), max(lin_vals)
    t1_lo = min(p0 ** 3 * lmin, p1 ** 3 * lmin); t1_hi = max(p0 ** 3 * lmax, p1 ** 3 * lmax)
    t2_lo = min(be * p0 ** 2, be * p1 ** 2); t2_hi = max(be * p0 ** 2, be * p1 ** 2)
    if up:
        return t1_hi <= al + t2_lo
    return t1_lo >= al + t2_hi


def match_w1_slab(box, cn):
    """Return the name of the slab iff the ENTIRE box lies strictly in rho0 < 8 AND inside one certified slab of RECSLABS_v1.tsv."""
    if cn not in ('ww', 'ww2'):
        return None
    p0, p1, K0, K1, h0, h1 = [Fr(v) for v in box]
    # for p1 <= 1/8 the entire box has c <= 1/64 (outside the band); for p1 > 1/8 require rho0 < 8 on the whole box
    if p1 > Fr(1, 8) and (h0 <= 0 or (1 / p0 - K0) >= 8 * h0):
        return None
    for rec_id, s1, s2, faces in _load_w1_slabs().get(cn, ()):
        if p0 < s1 or p1 > s2:
            continue
        if all(_face_ok_box(fc, p0, p1, K0, K1, h0, h1) for fc in faces):
            return rec_id
    return None

def roots(m, A, B, xBs=()):
    """pole_cert_v7 roots: heavy starts with distinct-root restarts; homotopy if not 14 distinct or restarts were needed."""
    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])

    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]], [-1, -A*m[0], -B*m[1], 2*y[3]]])

    def conv(y):
        return mp.norm(Fa(y)) < mp.mpf(10) ** -35 * (1 + max(abs(v) for v in y) ** 2)
    full, nre = [], 0
    rng = random.Random(12345)
    for (y0, y1, y2) in c31.heavy_sols(m[0], m[1]):
        qq = mp.sqrt(y0 + A * m[0] * y1 + B * m[1] * y2)
        for s_ in (1, -1):
            st0 = [y0, y1, y2, s_ * qq]; got = None
            for tr in range(40):
                st = st0 if tr == 0 else [st0[i] * (1 + mp.mpf(10) ** (-6 + tr // 4) * mp.mpc(rng.uniform(-1, 1), rng.uniform(-1, 1))) for i in range(4)]
                try:
                    yy = cm.newton(Fa, Ja, st)
                except Exception:
                    continue
                if not conv(yy):
                    nre += 1; continue
                if all(pc._vdist(yy, u) > mp.mpf(10) ** -20 for u in full) and all(pc._vdist(yy, xb) > mp.mpf(10) ** -6 for xb in xBs) and max(abs(v) for v in yy) > mp.mpf(10) ** -12:
                    got = yy; nre += (tr > 0); break
            if got is not None:
                full.append(got)
    if len(full) != 14 or nre > 0:
        full2 = []
        for yh in pc.homotopy_roots(m, A, B):
            try:
                yy = cm.newton(Fa, Ja, [mp.mpc(complex(v)) for v in yh])
            except Exception:
                continue
            if not conv(yy):
                continue
            if max(abs(v) for v in yy) > mp.mpf(10) ** -12 and all(pc._vdist(yy, u) > mp.mpf(10) ** -20 for u in full2):
                full2.append(yy)
        if len(full2) in (14, 15):
            if len(full2) == 15:
                if xBs:
                    full2 = sorted(full2, key=lambda y: min(pc._vdist(y, xb) for xb in xBs))[1:]
                else:
                    full2 = sorted(full2, key=lambda y: abs(y[3]) / max(abs(y[0]), abs(y[1]), abs(y[2]), mp.mpf(10) ** -30))[:14]
            full = full2
    return full, Ja


def xcentre(D, s, pcen):
    """x3 / p = sg X1 + p Y3 at the centre of a pole-layout box"""
    X1 = mp.mpc(D['cR'][0], D['cI'][0]) / SC; Y3 = mp.mpc(D['cR'][3], D['cI'][3]) / SC
    return (1 if s else -1) * X1 + pcen * Y3


def sepMCE2(c1r, c1i, c3r, c3i, t):
    """Lean FarPoleP1.FamPDefsV2.sepMCE2: t/SC - (c1 X1 + c3 x3s(false))"""
    return sub(cst(t, 0), add(mul(cst(c1r, c1i), var(4)), mul(cst(c3r, c3i), x3sCE(False))))


def sepPCE2(c1r, c1i, c3r, c3i, t):
    """Lean FarPoleP1.FamPDefsV2.sepPCE2: (c1 X1 + c3 x3s(true)) - t/SC"""
    return sub(add(mul(cst(c1r, c1i), var(4)), mul(cst(c3r, c3i), x3sCE(True))), cst(t, 0))


def separator(DM, DP, pcen):
    """generalized separator (c1, c3, t): Re(c1 x1/p + c3 x3/p) < t on DM (P- item), > t on DP (P+ item); candidate
    directions: the full centre difference in (x1/p, x3/p), x3/p only (V1), x1/p only; first passing one is used"""
    um = mp.mpc(DM['cR'][0], DM['cI'][0]) / SC; up = mp.mpc(DP['cR'][0], DP['cI'][0]) / SC
    wm = xcentre(DM, False, pcen); wp = xcentre(DP, True, pcen)
    du, dw = up - um, wp - wm
    cands = []
    nrm = mp.sqrt(abs(du) ** 2 + abs(dw) ** 2)
    if nrm > 0:
        cands.append((mp.conj(du) / nrm, mp.conj(dw) / nrm))
    if abs(dw) > 0:
        cands.append((mp.mpc(0), mp.conj(dw) / abs(dw)))
    if abs(du) > 0:
        cands.append((mp.conj(du) / abs(du), mp.mpc(0)))
    last = (0, 0, SC, 0, 0)
    for (c1, c3) in cands:
        c1r, c1i = int(mp.nint(SC * mp.re(c1))), int(mp.nint(SC * mp.im(c1)))
        c3r, c3i = int(mp.nint(SC * mp.re(c3))), int(mp.nint(SC * mp.im(c3)))
        t = int(mp.nint(SC * mp.re(c1 * (um + up) / 2 + c3 * (wm + wp) / 2)))
        last = (c1r, c1i, c3r, c3i, t)
        if posA(DM, sepMCE2(*last)) and posA(DP, sepPCE2(*last)):
            return True, last
    return False, last


def build(box, cn, DFP, ww_curve=False):
    p0, p1, K0, K1, h0, h1 = [mp.mpf(Fr(v).numerator) / Fr(v).denominator for v in box]
    pcP, hP, pcA, hA = pc.boxparams(p0, p1, K0, K1, h0, h1)
    dlo, dhi = p0 ** 2 * (1 - p1 * K1), p1 ** 2 * (1 - p0 * K0)
    pcA = list(pcA); hA = list(hA); pcA[1], hA[1] = pc.pcm(dlo, dhi)
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    A, B, dA, dB = cm.coef(cn, mp.mpf(S3C) / SC)
    pc_, Kc, etac = [mp.mpf(pcP[t]) / SC for t in range(3)]
    m = [pc_ ** 2, pc_ ** 2 * (1 - pc_ * Kc), pc_ ** 3 * etac]
    notes, info = [], {'pairs': [], 'esc': []}
    # ---- B31 root first, so roots() excludes the exact B31 root (fixes R21 C0916)
    DsB, K2, solsB, xBs = [], int(SC), [], []
    if not singular:
        FBs = c31.FB31(A_ce, B_ce); slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
        ee = m[2]

        def Fb(Y):
            return mp.matrix([ee*ee*Y[0]**2 - (m[0]*Y[1] + m[1]*Y[2] + Y[3]), ee*ee*Y[1]**2 - (Y[0] + m[1]*Y[2] + A*Y[3]),
                              ee*ee*Y[2]**2 - (Y[0] + m[0]*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*m[0]*Y[1] + B*m[1]*Y[2])])

        def Jb(Y):
            return mp.matrix([[2*ee*ee*Y[0], -m[0], -m[1], -1], [-1, 2*ee*ee*Y[1], -m[1], -A], [-1, -m[0], 2*ee*ee*Y[2], -B], [-1, -A*m[0], -B*m[1], 2*Y[3]]])
        solsB = [cm.newton(Fb, Jb, Y) for Y in c31.famB31_start(m[0], m[1], A, B)]
        xBs = [[ee*ee*Y[0], ee*ee*Y[1], ee*ee*Y[2], ee*Y[3]] for Y in solsB]
    full, Ja = roots(m, A, B, xBs)
    if len(full) != 14:
        return False, None, ['roots %d' % len(full)], info
    ordP = sorted(full, key=lambda y: abs(y[1] + y[2]))
    pole, regA = ordP[:8], ordP[8:]
    ordM = sorted(pole, key=lambda y: abs(y[3] + y[1]) / max(abs(y[3] - y[1]), mp.mpf(10) ** -30))
    fam = {-1: ordM[:4], 1: ordM[4:]}
    b2 = int(mp.nint(SC * (min(abs(y[0]) for y in regA) ** 2) / 4))
    if not singular:
        K2 = int(mp.nint(SC * 4 * (max((abs(Y[0]) for Y in solsB), default=mp.mpf(1)) ** 2 + 1)))
        for Y in solsB:
            Fp = mp.matrix(4, 4)
            Fp[0, 0], Fp[0, 1], Fp[0, 2] = -Y[1], -Y[2], 2*ee*Y[0]**2
            Fp[1, 1], Fp[1, 2], Fp[1, 3] = -Y[2], 2*ee*Y[1]**2, -dA*Y[3]
            Fp[2, 0], Fp[2, 2], Fp[2, 3] = -Y[1], 2*ee*Y[2]**2, -dB*Y[3]
            Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*Y[1], -B*Y[2], -(dA*m[0]*Y[1] + dB*m[1]*Y[2])
            D = {'k': 4, 'n': 4, 'F': FBs, 'pc': list(pcA), 'h': list(hA)}

            def kfB(Y):
                g = ee*ee*(Y[0]**3 + m[0]*Y[1]**3 + m[1]*Y[2]**3) + Y[3]**3; cc = mp.conj(g) / abs(g)
                cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
                return mul(cst(cr, ci), c31.gB31CE), ('g', cr, ci)
            try:
                rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)])
            except (OverflowError, ZeroDivisionError, ValueError) as ex:
                notes.append("B rec exc %s" % str(ex)[:40]); return False, None, notes, info
            if not (rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill'] and all(rec['extra'])):
                notes.append('B fail')
            DsB.append(D)
    e_hi = Fr(box[1]) ** 3 * Fr(box[5])
    if not e_hi ** 4 * Fr(K2, SC) <= Fr(b2, SC):
        notes.append('sepAB')
    # ---- P families (plain records + at most one cluster per family)
    env0 = {0: pc_, 1: Kc, 2: etac, 3: mp.sqrt(3)}
    Ds = {-1: [], 1: []}; Cl = {-1: [], 1: []}; Y2m = mp.mpf(0); esc = False
    p_hi, h_hi = Fr(box[1]), Fr(box[5])
    thrPB = int((p_hi ** 8 * h_hi ** 4 * K2).__ceil__()) + 1
    for sg in (-1, 1):
        ch = pc.pchart(sg, A_ce, B_ce)
        slP = [[gk.slope3(ch['F'][i], 4 + j, 8) for j in range(4)] for i in range(4)]

        def FPn(z, prm=None, ch=ch):
            env = dict(env0 if prm is None else prm); env.update({4 + j: z[j] for j in range(4)})
            return [pc.ce_eval(ch['F'][i], env) for i in range(4)]
        sols = fam[sg]
        pairs = sorted((abs(sols[i][1] - sols[j][1]) / pc_, i, j) for i in range(4) for j in range(i + 1, 4))
        # greedy disjoint close pairs (X1 distance in units of p below DFP): each becomes a cluster record
        pidx, plist = set(), []
        for (dd, i0, j0) in pairs:
            if dd >= DFP:
                break
            if i0 in pidx or j0 in pidx:
                continue
            pidx |= {i0, j0}; plist.append((dd, i0, j0))
        for (dd, i0, j0) in plist:
            t0 = time.process_time()
            try:
                Dp, Dc, pinfo = pl.build(PCNS, gk, cm, sg, cn, sols[i0], sols[j0], env0, pcP, hP, ch['F'])
            except (OverflowError, ZeroDivisionError, ValueError) as ex:
                Dp, Dc, pinfo = None, None, {'ok': False, 'exc': str(ex)[:60]}
            pinfo['cpu'] = time.process_time() - t0; pinfo['dmin'] = float(dd)
            info['pairs'].append((sg, {k_: (v if not isinstance(v, complex) else str(v)) for k_, v in pinfo.items()}))
            if not pinfo.get('ok'):
                notes.append('PAIR fail sg %+d %s' % (sg, {k_: pinfo.get(k_) for k_ in ('kc', 'zi', 'kA', 'kB', 'nz', 'worst', 'exc')}))
            else:
                try:
                    Y2m = max(Y2m, pc.absbound(Dc, var(6)))
                except Exception:
                    notes.append('PAIR bound')
                Dc['_pair'] = Dp
                Cl[sg].append(Dc)
        for i, y in enumerate(sols):
            if i in pidx:
                continue
            X1v = y[1] / pc_; z = [X1v, (y[0] / pc_ ** 2 - X1v ** 2) / pc_, (y[2] / pc_ + X1v) / pc_, (y[3] / pc_ - sg * X1v) / pc_]
            for _ in range(60):
                Jz = pc.num_jac(FPn, z); st = mp.lu_solve(Jz, -mp.matrix(FPn(z))); z = [z[j] + st[j] for j in range(4)]
                if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(z))):
                    break
            Jz = pc.num_jac(FPn, z)
            Fp = pc.num_jac(lambda pv, z=z, FPn=FPn: FPn(z, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
            envg = dict(env0); envg.update({4 + j: z[j] for j in range(4)}); gl = pc.ce_eval(ch['gL'], envg)
            cc = mp.conj(gl) / abs(gl)
            D = {'k': 4, 'n': 4, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
            try:
                rec = recordK2_safe(D, z, Jz, Fp, slP, ch['gL'], cc, [lbX0sCE(thrPB)])
            except (OverflowError, ZeroDivisionError, ValueError) as ex:
                notes.append('P rec exc sg %+d %s' % (sg, str(ex)[:40]))
                return False, None, notes, info
            D['kill'] = ('g', rec['phase'][0], rec['phase'][1]) if rec.get('phase') else ('g', int(SC), 0)
            D['jn'] = 0
            if rec['kill'] is not True:
                s_ = sg > 0
                w1hit = match_w1_slab(box, cn) if (ww_curve and cn in ('ww', 'ww2')) else None
                allow_esc = (cn == '11') or (w1hit is not None)
                if allow_esc and rec['kcheckA'] and posA(D, nonRegCE()) and all(posA(D, x3bCE(s_, j)) for j in range(3)):
                    esc = True; info['esc'].append((sg, len(Ds[sg])))
                    if w1hit is not None:
                        info['w1rec'] = w1hit
                else:
                    notes.append('P kill fail sg %+d' % sg)
            if not (rec['kcheckA'] and rec['zinvOK'] and cm.nzA(D, 0) and all(rec['extra'])):
                notes.append('P rec fail sg %+d' % sg)
            try:
                Y2m = max(Y2m, pc.absbound(D, var(6)))
            except Exception:
                notes.append('bound')
            D['_z'] = z
            Ds[sg].append(D)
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
    thrY2 = int(mp.ceil(SC * mp.mpf('1.01') * Y2m ** 2)) + 1
    thrA = int((p_hi ** 4 * thrY2).__ceil__()) + 1
    for D in Ds[-1] + Ds[1] + Cl[-1] + Cl[1]:
        if not posA(D, ubY2CE(thrY2)):
            notes.append('ubY2')
    for sg in (-1, 1):
        for Dc in Cl[sg]:
            okx, phR, phI, thrS = pl.phase_x0(PCNS, gk, Dc, thrPB)
            Dc['_ph'] = (phR, phI, thrS)
            if not okx:
                notes.append('PAIR x0ph %+d' % sg)
    # ---- separators
    seps = {}
    for key, LM, LP in (('RR', Ds[-1], Ds[1]), ('RC', Ds[-1], Cl[1]), ('CR', Cl[-1], Ds[1]), ('CC', Cl[-1], Cl[1])):
        rows = []
        for DM in LM:
            row = []
            for DP in LP:
                ok, sep = separator(DM, DP, pc_)
                if not ok:
                    notes.append('sep%s' % key)
                row.append(sep)
            rows.append(row)
        seps[key] = rows
    # ---- A family
    FA = cm.sysF(A_ce, B_ce); slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    DsA = []
    for y in regA:
        Fp = mp.matrix(4, 4)
        Fp[0, 0], Fp[0, 1], Fp[0, 2] = -y[1], -y[2], -y[3]
        Fp[1, 1], Fp[1, 2], Fp[1, 3] = -y[2], -A*y[3], -dA*m[2]*y[3]
        Fp[2, 0], Fp[2, 2], Fp[2, 3] = -y[1], -B*y[3], -dB*m[2]*y[3]
        Fp[3, 0], Fp[3, 1], Fp[3, 3] = -A*y[1], -B*y[2], -(dA*m[0]*y[1] + dB*m[1]*y[2])
        D = {'k': 4, 'n': 4, 'F': FA, 'pc': list(pcA), 'h': list(hA)}

        def kfA(y):
            g = y[0]**3 + m[0]*y[1]**3 + m[1]*y[2]**3 + m[2]*y[3]**3; cc = mp.conj(g) / abs(g)
            cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
            return mul(cst(cr, ci), cm.gCE), ('g', cr, ci)
        try:
            rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2), sepACE(thrA)])
        except (OverflowError, ZeroDivisionError, ValueError) as ex:
            notes.append("A rec exc %s" % str(ex)[:40]); return False, None, notes, info
        if not (rec['kcheckA'] and rec['zinvOK'] and rec['nzA'] and rec['kill'] and all(rec['extra'])):
            notes.append('A fail')
        DsA.append(D)
    for kind, L in (('A', DsA), ('B', DsB)):
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                if not cm.disjA(L[i], L[j]):
                    notes.append('disj' + kind)
    cnt = len(DsA) + len(DsB) + len(Ds[-1]) + len(Ds[1]) + 2 * (len(Cl[-1]) + len(Cl[1]))
    if cnt != (14 if singular else 15):
        notes.append('count %d' % cnt)
    data = {'pcA': pcA, 'hA': hA, 'pcP': pcP, 'hP': hP, 'K2': K2, 'b2': b2, 'thrA': thrA, 'thrPB': thrPB, 'thrY2': thrY2,
            'A': DsA, 'B': DsB, 'M': Ds[-1], 'P': Ds[1], 'CM': Cl[-1], 'CP': Cl[1], 'lA': lA, 'lB': lB, 'seps': seps,
            'esc': esc, 'escrecs': list(info['esc']), 'w1rec': info.get('w1rec', '-')}
    return (not notes), data, notes, info


def lean_seps(rows):
    """5-tuples (c1r, c1i, c3r, c3i, t) for FarPoleP1.FamPDefsV2.sepsOKG2"""
    if not rows:
        return '[]'
    return '[' + ',\n  '.join('[' + ', '.join('((%d), (%d), (%d), (%d), (%d))' % s for s in row) + ']' for row in rows) + ']'


def lean_list(items):
    return '[\n' + ',\n'.join(items) + '\n  ]' if items else '[]'


CL = {'11': ('1', '1', 'hAB_11M'), '1w': ('1', 'om', 'hAB_1wM'), 'w1': ('om', '1', 'hAB_w1M'),
      'ww': ('om', 'om', 'hAB_wwM'), 'ww2': ('om', 'om ^ 2', 'hAB_ww2M')}


def lean_module(mod, cn, box, d):
    """split-form module on FarPoleP1.FoldBoxV2 (certOKPoleFX2, generalized separators)"""
    esc = 'true' if d['esc'] else 'false'
    lA, lB = d['lA'], d['lB']
    L = ['import FarPoleP1.FoldBoxV2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! # %s (%s pole_emit_p1_v3, split form, generalized separators): corner-chart FOLD census certificate' % (mod, mod[0].lower() + mod[1:].split('.')[0]),
         '  (esc = %s), class %s, box (p, K, eta) = %s; %d P- / %d P+ records, %d P- / %d P+ cluster records. -/'
         % (esc, cn, ' '.join(box), len(d['M']), len(d['P']), len(d['CM']), len(d['CP'])), '',
         'namespace %s' % mod, '',
         'open FarPoleP1.Fold FarPole1.Pole RegMhR1.Mix RegMhR1.Mix31 P1CN.B4 P1CN.B4.Cert HA1.GK L8B.F1.Iv', '']
    for nm in ('pcA', 'hA', 'pcP', 'hP'):
        L.append('noncomputable def %s : List Int := %s' % (nm, cm.lean_li(d[nm])))
    for nm in ('K2', 'b2', 'thrA', 'thrPB', 'thrY2'):
        L.append('noncomputable def %s : Int := %d' % (nm, d[nm]))
    for key in ('RR', 'RC', 'CR', 'CC'):
        L.append('noncomputable def s%s : List (List (Int × Int × Int × Int × Int)) := %s' % (key, lean_seps(d['seps'][key])))
    names = {}
    for key in ('A', 'B', 'M', 'P'):
        names[key] = []
        for i, D in enumerate(d[key]):
            nm = 'r%s%d' % (key, i); names[key].append(nm)
            L += ['', 'noncomputable def %s : Rec :=' % nm, cm.lean_rec(D)]
        L += ['', 'noncomputable def recs%s : List Rec := [%s]' % (key, ', '.join(names[key]))]
    for key in ('CM', 'CP'):
        names[key] = []
        for i, Dc in enumerate(d[key]):
            nm = 'c%s%d' % (key[1], i); names[key].append(nm)
            L += ['', 'noncomputable def %s : ClRecP :=' % nm, pl.lean_clrec(cm, Dc['_pair'], *Dc['_ph'])]
        L += ['', 'noncomputable def cls%s : List ClRecP := [%s]' % (key[1], ', '.join(names[key]))]
    L.append('')
    oks = []
    for i, nm in enumerate(names['A']):
        L.append('theorem okA%d : recOKAP %s %s pcA hA b2 thrA %s = true := by decide +kernel' % (i, lA, lB, nm)); oks.append('okA%d' % i)
    for i, nm in enumerate(names['B']):
        L.append('theorem okB%d : recOKB31 %s %s pcA hA K2 %s = true := by decide +kernel' % (i, lA, lB, nm)); oks.append('okB%d' % i)
    for key, s in (('M', 'false'), ('P', 'true')):
        for i, nm in enumerate(names[key]):
            L.append('theorem ok%s%d : recOKPX %s %s %s %s pcP hP thrPB thrY2 %s = true := by decide +kernel' % (key, i, esc, s, lA, lB, nm))
            oks.append('ok%s%d' % (key, i))
    for key, s in (('CM', 'false'), ('CP', 'true')):
        for i, nm in enumerate(names[key]):
            L.append('theorem ok%s%d : clOKP %s %s %s pcP hP thrPB thrY2 %s = true := by decide +kernel' % (key, i, s, lA, lB, nm))
            oks.append('ok%s%d' % (key, i))
    ac = 'pcA hA pcP hP recsA recsB recsM recsP clsM clsP'
    L += ['', 'theorem okRecs : certRecsFX %s %s %s %s K2 b2 thrA thrPB thrY2 = true := by' % (esc, lA, lB, ac),
          '  simp [certRecsFX, recsA, recsB, recsM, recsP, clsM, clsP, %s]' % ', '.join(oks),
          '', 'theorem okRest : certRestFX2 %s %s %s sRR sRC sCR sCC = true := by decide +kernel' % (lA, lB, ac),
          '', 'theorem ok : certOKPoleFX2 %s %s %s %s sRR sRC sCR sCC K2 b2 thrA thrPB thrY2 = true :=' % (esc, lA, lB, ac),
          '  certOKPoleFX2_of_split %s %s %s %s sRR sRC sCR sCC K2 b2 thrA thrPB thrY2 okRecs okRest' % (esc, lA, lB, ac)]
    for nm in ('A', 'B', 'M', 'P'):
        L.append('theorem g%s : allGM recs%s = true := by decide +kernel' % (nm, nm))
    av, bv, hab = CL[cn]
    P0, P1, K0, K1, H0, H1 = ['(%s : ℝ)' % str(Fr(v)) for v in box]
    lists = '[recsA, recsB, recsM, recsP, clsM, clsP]'
    hlen = ('(by left; simp %s)' % lists if cn != 'ww2' else '(by right; exact ⟨by simp %s, rfl, rfl⟩)' % lists)
    nn = '(by norm_num [pcA, hA, pcP, hP, K2, b2, thrA, thrPB, thrY2, L8B.F1.Iv.SC])'
    mass = '(ofR ![p ^ 2, p ^ 2 * (1 - p * K), p ^ 3 * η])'
    hyp = ('(p K η : ℝ) (hp : %s ≤ p ∧ p ≤ %s) (hpos : 0 < p) (hK : %s ≤ K ∧ K ≤ %s) (hη : %s ≤ η ∧ η ≤ %s) (hηpos : 0 < η)'
           % (P0, P1, K0, K1, H0, H1))
    args = ('(a := %s) (b := %s) (A := %s) (B := %s) (hAB := %s) (pcA := pcA) (hA := hA) (pcP := pcP) (hP := hP)\n'
            '    (rsA := recsA) (rsB := recsB) (rsM := recsM) (rsP := recsP) (clsM := clsM) (clsP := clsP)\n'
            '    (sRR := sRR) (sRC := sRC) (sCR := sCR) (sCC := sCC) (K2 := K2) (b2 := b2) (thrA := thrA) (thrPB := thrPB)\n'
            '    (thrY2 := thrY2) (hgA := gA) (hgB := gB) (hgM := gM) (hgP := gP) (hlen := %s)\n'
            '    (hs3A := (by simpa [pcA, hA, S3Cm, S3Hm] using hs3M)) (hs3P := (by simpa [pcP, hP, S3Cm, S3Hm] using hs3M))\n'
            '    (p0 := %s) (p1 := %s) (K0 := %s) (K1 := %s) (η0 := %s) (η1 := %s)\n'
            '    (hp0 := by norm_num) (hK0 := by norm_num) (hη0 := by norm_num) (hdd := by norm_num)\n'
            '    (hK2 := %s) (hY2 := %s) (hc := %s) (hdh := %s) (heh := %s)\n'
            '    (hpP := %s) (hKP := %s) (hηP := %s) (hsAB := %s) (hsAP := %s) (hsBP := %s)\n'
            '    (p := p) (K := K) (η := η) (hp := hp) (hpos := hpos) (hK := hK) (hη := hη) (hηpos := hηpos) (hok := ok)'
            % (av, bv, lA, lB, hab, hlen, P0, P1, K0, K1, H0, H1, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn))
    if d['esc']:
        L += ['', 'theorem censusX %s :' % hyp,
              '    ∀ y : Fin 4 → ℂ, y ≠ 0 → (∀ i, y i ^ 2 = linZ %s (zN (%s) (%s)) y i) →' % (mass, av, bv),
              '      (RegY y ∨ ∃ j : Fin 4, 16 * ‖y 3‖ ^ 3 ≤ ‖y j‖ ^ 3) → gE %s y ≠ 0 :=' % mass,
              '  classCensusX_poleFX2_box (esc := true) %s' % args,
              '', 'theorem censusReg %s :' % hyp, '    ClassCensus %s (%s) (%s) :=' % (mass, av, bv),
              '  classCensus_poleFX2_box (esc := true) %s' % args]
        tops = ('ok', 'gA', 'gB', 'gM', 'gP', 'censusX', 'censusReg')
    else:
        L += ['', 'theorem census %s :' % hyp, '    ClassCensusAllM %s (%s) (%s) :=' % (mass, av, bv),
              '  classCensusAll_poleFX2_box %s' % args]
        tops = ('ok', 'gA', 'gB', 'gM', 'gP', 'census')
    L += ['', 'end %s' % mod, ''] + ['#print axioms %s.%s' % (mod, t) for t in tops]
    return '\n'.join(L) + '\n'
