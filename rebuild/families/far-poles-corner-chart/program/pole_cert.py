#!/usr/bin/env python3
"""Part of the program: the system in the coordinates (p, K, eta) and the search for its solutions at the centre of a box.
Masses, heavy bodies first: (1, c, a, e) = (1, p^2, p^2 (1 - p K), p^3 eta), so K = (1 - a/c)/sqrt c and eta = e / c^1.5."""
import importlib.util, json, os, sys, time
import types
sys.set_int_max_str_digits(0)
import mpmath as mp
mp.mp.dps = 50
KIT = os.path.dirname(os.path.abspath(__file__))
def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, KIT + '/' + fn); m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m); return m
c31 = load('c31', 'certmix31.py')
cm = c31.cm; gk = cm.gk; SC = cm.SC; S3C, S3H = cm.S3C, cm.S3H
cst, var, add, sub, mul, conj = cm.cst, cm.var, cm.add, cm.sub, cm.mul, cm.conj
def C(x): return cst(int(x * SC), 0)
def cube(e): return mul(e, mul(e, e))
def nsq(e): return mul(e, conj(e))
ZERO = cst(0, 0); ONE = cst(SC, 0)
def neg(e): return sub(ZERO, e)
def ce_eval(e, env):
    t = e[0]
    if t == 'cst': return mp.mpc(e[1], e[2]) / SC
    if t == 'var': return env[e[1]]
    if t == 'add': return ce_eval(e[1], env) + ce_eval(e[2], env)
    if t == 'sub': return ce_eval(e[1], env) - ce_eval(e[2], env)
    if t == 'mul': return ce_eval(e[1], env) * ce_eval(e[2], env)
    if t == 'conj': return mp.conj(ce_eval(e[1], env))
    if t == 'neg': return -ce_eval(e[1], env)
    raise ValueError(t)
def pchart(sg, A, B):
    """P(sg) CE objects: rows G0..G3, kill Gg, x CEs (chart -> unscaled), extras."""
    P, K, ETA = var(0), var(1), var(2); X1, Y0, Y2, Y3 = var(4), var(5), var(6), var(7)
    SG = ONE if sg > 0 else neg(ONE)
    ap = sub(ONE, mul(P, K))                       # a / p^2
    x0s = add(mul(X1, X1), mul(P, Y0)); x2s = add(neg(X1), mul(P, Y2)); x3s = add(mul(SG, X1), mul(P, Y3))
    G0 = add(sub(sub(sub(mul(x0s, x0s), mul(ETA, x3s)), Y2), mul(K, X1)), mul(mul(P, K), Y2))
    G1 = sub(sub(neg(Y0), mul(ap, x2s)), mul(mul(mul(A, P), ETA), x3s))
    G2 = sub(sub(sub(add(mul(mul(C(-2), X1), Y2), mul(P, mul(Y2, Y2))), Y0), X1), mul(mul(mul(B, P), ETA), x3s))
    G3 = sub(sub(sub(add(mul(mul(mul(C(2), SG), X1), Y3), mul(P, mul(Y3, Y3))), Y0), mul(A, X1)), mul(mul(B, ap), x2s))
    Gg = add(add(add(add(cube(x0s), mul(ETA, cube(x3s))), mul(mul(C(3), mul(X1, X1)), Y2)),
                 add(neg(mul(mul(mul(C(3), P), X1), mul(Y2, Y2))), mul(mul(P, P), cube(Y2)))), neg(mul(K, cube(x2s))))
    X = [mul(mul(P, P), x0s), mul(P, X1), mul(P, x2s), mul(P, x3s)]
    return {'F': [G0, G1, G2, G3], 'gL': Gg, 'X': X, 'x0s': x0s, 'Y2': Y2, 'Y3': Y3, 'X1': X1}
def num_jac(fun, z, h=mp.mpf(10) ** -22):
    n = len(z); base = fun(z); J = mp.matrix(len(base), n)
    for j in range(n):
        zp = list(z); zm = list(z); zp[j] += h; zm[j] -= h
        fp, fm = fun(zp), fun(zm)
        for i in range(len(base)): J[i, j] = (fp[i] - fm[i]) / (2 * h)
    return J
def recordK(D, y, Jc, Fp, slopes, killce, extra):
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
    Z = gk.zinv(D); okz, wz = gk.zinvOK(D, Z)
    jn = max(range(n), key=lambda j: abs(complex(y[j]))); oknz = cm.nzA(D, jn)
    okp, mg = gk.posA(D, killce) if killce is not None else (None, None)
    oke = [gk.posA(D, e_)[0] for e_ in extra]
    D['Z'] = Z; D['jn'] = jn
    return {'tune': okt, 'kcheckA': okk, 'worst': float(wk), 'zinvOK': okz, 'nzA': oknz, 'kill': okp,
            'killmargin': (float(mg) if mg is not None else None), 'extra': oke, 'rmax': max(r)}
def absbound(D, e_):
    z = gk.caeval(e_, gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
    re_, im_ = z
    br = abs(re_[0]) + gk.arad(re_, D['h']); bi = abs(im_[0]) + gk.arad(im_, D['h'])
    return mp.sqrt(mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC
def pcm(lo, hi): return (int(mp.nint(SC * (lo + hi) / 2)), int(mp.ceil(SC * (hi - lo) / 2)) + 1)
FAILREC = {'tune': False, 'kcheckA': False, 'worst': -1, 'zinvOK': False, 'nzA': False, 'kill': False, 'killmargin': None, 'extra': [False], 'rmax': -1}
def recordK2(D, y, Jc, Fp, slopes, killbase, cc, extra):
    """recordK with a phase-flexible kill: tries phase cc, cc e^(+-i pi/4), cc e^(+-i pi/2) on Re(phase * killbase) > 0."""
    rec = recordK(D, y, Jc, Fp, slopes, None, extra)
    rec["kill"], rec["killmargin"], rec["phase"] = False, None, None
    if not rec["kcheckA"]: return rec
    best = None
    for rot in (1, mp.expjpi(mp.mpf(1) / 4), mp.expjpi(-mp.mpf(1) / 4), mp.mpc(0, 1), mp.mpc(0, -1)):
        ph = cc * rot; cr, ci = int(mp.nint(SC * mp.re(ph))), int(mp.nint(SC * mp.im(ph)))
        try: okp, mg = gk.posA(D, mul(cst(cr, ci), killbase))
        except (OverflowError, KeyError): okp, mg = False, None
        if best is None or (mg is not None and best[1] is not None and mg > best[1]): best = (okp, mg, (cr, ci))
        if okp: rec["kill"], rec["killmargin"], rec["phase"] = True, float(mg), (cr, ci); return rec
    rec["killmargin"] = float(best[1]) if best and best[1] is not None else None
    return rec
PL = None
def _pl():
    global PL
    if PL is None:
        s_ = importlib.util.spec_from_file_location('pl', KIT + '/pair_lib.py')
        PL = importlib.util.module_from_spec(s_); s_.loader.exec_module(PL)
    return PL
def _ivl(D, ce):
    z = gk.caeval(ce, gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
    out = []
    for part in z:
        c0 = mp.mpf(part[0]) / SC; r = mp.mpf(gk.arad(part, D['h'])) / SC; out.append((c0 - r, c0 + r))
    return out
def _sep(i1, i2):
    return any(a[1] < b[0] or b[1] < a[0] for a, b in zip(i1, i2))
def _vdist(u, v):
    return max(abs(u[i] - v[i]) for i in range(4)) / max(max(abs(u[i]) for i in range(4)), mp.mpf(10) ** -30)
from homotopy_plain import homotopy_roots          # all finite roots of sysF(A, B) at masses m by a homotopy with 16 paths, in steps that give the same digits on every processor
def run_class_ab(cn, pcA, hA, pcP, hP, phi, ehi, verbose=True, early=False, DFP=0.35):
    """v7: per-pair separators replace the tests A / B (alias kept for the covers)."""
    return run_class(cn, pcA, hA, pcP, hP, phi, ehi, verbose, early, DFP)
def run_class(cn, pcA, hA, pcP, hP, phi, ehi, verbose=True, early=False, DFP=0.35, septest='A'):
    """v4: pole_cert_v3 + fold PAIR records (pair_lib_v3) for the closest root pair of a family when dmin < DFP.
    v6: absolute split, distinct-root restarts, septest 'A' / 'B'."""
    t0 = time.process_time()
    A_ce, B_ce, lA, lB, singular = cm.CLASSES[cn]
    A, B, dA, dB = cm.coef(cn, mp.mpf(S3C) / SC)
    notes = []
    pc_, Kc, etac = [mp.mpf(pcP[t]) / SC for t in range(3)]
    m = [pc_ ** 2, pc_ ** 2 * (1 - pc_ * Kc), pc_ ** 3 * etac]
    def Fa(y):
        return mp.matrix([y[0]**2 - (m[0]*y[1] + m[1]*y[2] + m[2]*y[3]), y[1]**2 - (y[0] + m[1]*y[2] + A*m[2]*y[3]),
                          y[2]**2 - (y[0] + m[0]*y[1] + B*m[2]*y[3]), y[3]**2 - (y[0] + A*m[0]*y[1] + B*m[1]*y[2])])
    def Ja(y):
        return mp.matrix([[2*y[0], -m[0], -m[1], -m[2]], [-1, 2*y[1], -m[1], -A*m[2]], [-1, -m[0], 2*y[2], -B*m[2]], [-1, -A*m[0], -B*m[1], 2*y[3]]])
    full = []; nre = 0
    rng = __import__('random').Random(12345)
    for (y0, y1, y2) in c31.heavy_sols(m[0], m[1]):
        qq = mp.sqrt(y0 + A * m[0] * y1 + B * m[1] * y2)
        for s_ in (1, -1):
            st0 = [y0, y1, y2, s_ * qq]
            got = None
            for tr in range(40):
                if tr == 0: st = st0
                else:
                    rad = mp.mpf(10) ** (-6 + tr // 4)
                    st = [st0[i] * (1 + rad * mp.mpc(rng.uniform(-1, 1), rng.uniform(-1, 1))) for i in range(4)]
                try: yy = cm.newton(Fa, Ja, st)
                except Exception as ex:
                    notes.append('newton fail ' + str(ex)[:40]); continue
                if all(_vdist(yy, u) > mp.mpf(10) ** -20 for u in full) and max(abs(v) for v in yy) > mp.mpf(10) ** -30:
                    got = yy; nre += (tr > 0); break
            if got is not None: full.append(got)
    if nre: notes.append('distinct-root restarts %d' % nre)
    if len(full) != 14 or nre > 0:
        # restarts signal unreliable heavy starts (e.g. eps = e/c not small: a restart may land on the B31 root): use the homotopy
        full2 = []
        for yh in homotopy_roots(m, A, B):
            try: yy = cm.newton(Fa, Ja, [mp.mpc(complex(v)) for v in yh])
            except Exception: continue
            if max(abs(v) for v in yy) > mp.mpf(10) ** -30 and all(_vdist(yy, u) > mp.mpf(10) ** -20 for u in full2):
                full2.append(yy)
        notes.append('homotopy roots %d' % len(full2))
        if len(full2) in (14, 15):
            if len(full2) == 15:
                # drop the B31 root (certified in its own chart): y = (e^2 Y0, e^2 Y1, e^2 Y2, e Y3), largest |y3| / max |y0..2|
                full2 = sorted(full2, key=lambda y: abs(y[3]) / max(abs(y[0]), abs(y[1]), abs(y[2]), mp.mpf(10) ** -30))[:14]
            full = full2
    ordP = sorted(full, key=lambda y: abs(y[1] + y[2]))
    pole = ordP[:8] if len(full) >= 8 else ordP
    regA = ordP[8:]
    ordM = sorted(pole, key=lambda y: abs(y[3] + y[1]) / max(abs(y[3] - y[1]), mp.mpf(10) ** -30))
    fam = {-1: ordM[:4], 1: ordM[4:]}
    info = {'fail': [], 'esc': [], 'x3big': [], 'pairs': [], 'septest': septest, 'restarts': nre}
    if len(full) != 14:
        notes.append('found %d distinct roots of 14' % len(full)); info['fail'].append('roots')
        if early:
            dt = time.process_time() - t0
            return False, dt, notes, info
    def done(ok):
        dt = time.process_time() - t0
        if verbose:
            print('class %-3s ok %s cpu %.1f esc %s pairs %s fail %s' % (cn, ok, dt, info['esc'], info['pairs'], info['fail'][:8]), flush=True)
            for mm in notes[:10]: print('   ', mm[:300], flush=True)
        return ok, dt, notes, info
    if (len(regA), len(fam[-1]), len(fam[1])) != (6, 4, 4):
        notes.append('split A %d P- %d P+ %d' % (len(regA), len(fam[-1]), len(fam[1]))); info['fail'].append('split')
        if early: return done(False)
    allx0 = [abs(y[0]) for y in regA] or [mp.mpf(1)]
    b2 = int(mp.nint(SC * (min(allx0) ** 2) / 4))
    def recfail(kind, rc):
        kil = rc['kill'] in (True, 'ESCAPER')
        if not (rc['kcheckA'] and rc.get('zinvOK', True) and rc.get('nzA', True) and kil and all(rc.get('extra', []))):
            notes.append('%s %s' % (kind, json.dumps({k_: (rc[k_] if k_ != 'rmax' else 'e%d' % len(str(abs(int(rc[k_]))))) for k_ in ('kcheckA', 'worst', 'zinvOK', 'nzA', 'kill', 'killmargin', 'extra', 'rmax', 'y') if k_ in rc}, default=str)[:240]))
            info['fail'].append(kind); return True
        return False
    # ---- B31
    DsB = []; K2 = int(SC)
    if not singular:
        FBs = c31.FB31(A_ce, B_ce); slB = [[gk.slope3(FBs[i], 4 + j, 8) for j in range(4)] for i in range(4)]
        ee = m[2]
        def Fb(Y):
            return mp.matrix([ee*ee*Y[0]**2 - (m[0]*Y[1] + m[1]*Y[2] + Y[3]), ee*ee*Y[1]**2 - (Y[0] + m[1]*Y[2] + A*Y[3]),
                              ee*ee*Y[2]**2 - (Y[0] + m[0]*Y[1] + B*Y[3]), Y[3]**2 - (Y[0] + A*m[0]*Y[1] + B*m[1]*Y[2])])
        def Jb(Y):
            return mp.matrix([[2*ee*ee*Y[0], -m[0], -m[1], -1], [-1, 2*ee*ee*Y[1], -m[1], -A], [-1, -m[0], 2*ee*ee*Y[2], -B], [-1, -A*m[0], -B*m[1], 2*Y[3]]])
        solsB = [cm.newton(Fb, Jb, Y) for Y in c31.famB31_start(m[0], m[1], A, B)]
        maxY0 = max((abs(Y[0]) for Y in solsB), default=mp.mpf(1))
        K2 = int(mp.nint(SC * 4 * (maxY0 ** 2 + 1)))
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
            try: rec = cm.record(D, Y, Jb(Y), Fp, slB, kfB, [cm.ubCE(K2)])
            except (OverflowError, ZeroDivisionError, ValueError) as ex: rec = dict(FAILREC); rec['y'] = str(ex)[:60]
            DsB.append(D)
            if recfail('B%d' % (len(DsB) - 1), rec) and early: return done(False)
        eh = max(abs(mp.mpf(pcA[2] - hA[2])), abs(mp.mpf(pcA[2] + hA[2]))) / SC
        if not (eh ** 4) * K2 <= b2: notes.append('sepB'); info['fail'].append('sepB')
    thrPB = int(mp.ceil(phi ** 8 * ehi ** 4 * K2)) + 1
    # ---- P families (plain records + optional fold pair)
    env0 = {0: pc_, 1: Kc, 2: etac, 3: mp.sqrt(3)}
    KY3m = None; Y2bounds = []; cnt = 0
    order = (-1, 1)
    Dz = {-1: [], 1: []}
    for sg in order:
        sols = fam[sg]
        ch = pchart(sg, A_ce, B_ce)
        slP = [[gk.slope3(ch['F'][i], 4 + j, 8) for j in range(4)] for i in range(4)]
        def FPn(z, prm=None, ch=ch):
            env = dict(env0 if prm is None else prm); env.update({4 + j: z[j] for j in range(4)})
            return [ce_eval(ch['F'][i], env) for i in range(4)]
        ext = [sub(nsq(ch['x0s']), cst(thrPB, 0))]
        smallx3 = [sub(mul(C(256), cube(nsq(ch['X'][3]))), cube(nsq(ch['X'][j]))) for j in range(3)]
        pairs = sorted((abs(sols[i][1] - sols[j][1]) / pc_, i, j) for i in range(len(sols)) for j in range(i + 1, len(sols)))
        usep = bool(pairs) and pairs[0][0] < DFP
        pidx = (pairs[0][1], pairs[0][2]) if usep else ()
        DsPlain, X1iv, Y3max = [], [], mp.mpf(0)
        if usep:
            try:
                prec, Dp, Dc, pinfo = _pl().build(types.SimpleNamespace(**globals()), gk, cm, sg, cn, sols[pidx[0]], sols[pidx[1]], env0, pcP, hP)
            except (OverflowError, ZeroDivisionError, ValueError) as ex:
                prec, Dc, pinfo = dict(FAILREC), None, {'exc': str(ex)[:60]}
            info['pairs'].append((sg, round(float(pairs[0][0]), 3), pinfo.get('kc'), pinfo.get('kill')))
            if recfail('PAIR%+d' % sg, prec) and early: return done(False)
            if Dc is not None:
                cnt += 2
                try:
                    X1iv.append(_ivl(Dc, var(4)))
                    def phre(ce, thr_r):
                        cv = ce_eval(ce, dict(list(env0.items()) + [(4 + jj, mp.mpc(Dc['cR'][jj], Dc['cI'][jj]) / SC) for jj in range(5)]))
                        ph = mp.conj(cv) / abs(cv); cr, ci = int(mp.nint(SC * mp.re(ph))), int(mp.nint(SC * mp.im(ph)))
                        return gk.posA(Dc, sub(mul(cst(cr, ci), ce), cst(int(mp.ceil(SC * thr_r)) + 1, 0)))[0]
                    okx = phre(add(var(5), mul(var(0), var(6))), mp.sqrt(mp.mpf(thrPB) / SC))
                    if not okx: info['fail'].append('PAIRext%+d' % sg)
                    Y3max = max(Y3max, absbound(Dc, var(8))); Y2bounds.append(absbound(Dc, var(7)))
                except (OverflowError, KeyError): info['fail'].append('PAIRbnd%+d' % sg)
        for i, y in enumerate(sols):
            if i in pidx: continue
            X1v = y[1] / pc_; z = [X1v, (y[0] / pc_ ** 2 - X1v ** 2) / pc_, (y[2] / pc_ + X1v) / pc_, (y[3] / pc_ - sg * X1v) / pc_]
            D = {'k': 4, 'n': 4, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
            try:
                for _ in range(60):
                    Jz = num_jac(FPn, z); st = mp.lu_solve(Jz, -mp.matrix(FPn(z))); z = [z[j] + st[j] for j in range(4)]
                    if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(z))): break
                Jz = num_jac(FPn, z)
                Fp = num_jac(lambda pv_, z=z, FPn=FPn: FPn(z, dict(list(env0.items()) + [(t, pv_[t]) for t in range(4)])), [env0[t] for t in range(4)])
                envg = dict(env0); envg.update({4 + j: z[j] for j in range(4)}); gl = ce_eval(ch['gL'], envg)
                cc = mp.conj(gl) / abs(gl)
                rec = recordK2(D, z, Jz, Fp, slP, ch['gL'], cc, ext)
            except (OverflowError, ZeroDivisionError, ValueError) as ex:
                rec = dict(FAILREC); rec['y'] = str(ex)[:60]
            if rec['kill'] is False and rec['kcheckA'] and cn == '11':
                rec['kill'] = 'ESCAPER'; info['esc'].append((sg, i))
                try: info['x3big'].append(all(gk.posA(D, e_)[0] for e_ in smallx3))
                except (OverflowError, KeyError): info['x3big'].append(False)
            DsPlain.append(D); cnt += 1; Dz[sg].append((D, z))
            if recfail('P%+d.%d' % (sg, i), rec) and early: return done(False)
            try:
                X1iv.append(_ivl(D, var(4))); Y3max = max(Y3max, absbound(D, var(7))); Y2bounds.append(absbound(D, var(6)))
            except (OverflowError, KeyError): info['fail'].append('bnd')
        for i1 in range(len(DsPlain)):
            for i2 in range(i1 + 1, len(DsPlain)):
                try: dj = cm.disjA(DsPlain[i1], DsPlain[i2])
                except (OverflowError, KeyError): dj = False
                if not dj: info['fail'].append('disjP%+d' % sg)
        if usep and X1iv:
            for iv in X1iv[1:]:
                if not _sep(X1iv[0], iv): info['fail'].append('sepPair%+d' % sg)
        if sg == order[0]: KY3m = Y3max
        if early and info['fail']: return done(False)
    # ---- per-pair P- / P+ separators (Lean FarPole1.PoleDefsV2.sepsOK) on the plain records
    nsep = 0
    def x3sv(s):
        return add(mul(ONE if s else neg(ONE), var(4)), mul(var(0), var(7)))
    for (Dm, zm) in Dz[-1]:
        vm = -zm[0] + pc_ * zm[3]
        for (Dp, zp) in Dz[1]:
            vp = zp[0] + pc_ * zp[3]
            d_ = vp - vm
            okS = False
            if abs(d_) > 0:
                ph = mp.conj(d_) / abs(d_)
                cr, ci = int(mp.nint(SC * mp.re(ph))), int(mp.nint(SC * mp.im(ph)))
                tt = int(mp.nint(SC * mp.re(ph * (vm + vp) / 2)))
                try:
                    okS = gk.posA(Dm, sub(cst(tt, 0), mul(cst(cr, ci), x3sv(False))))[0] and \
                          gk.posA(Dp, sub(mul(cst(cr, ci), x3sv(True)), cst(tt, 0)))[0]
                except (OverflowError, KeyError): okS = False
            nsep += 1
            if not okS:
                info['fail'].append('sepMP'); break
        if early and info['fail']: return done(False)
    info['nsep'] = nsep
    # ---- A family
    TA = phi ** 2 * (max(Y2bounds) if Y2bounds else mp.mpf(10) ** 6)
    FA = cm.sysF(A_ce, B_ce); slA = [[gk.slope3(FA[i], 4 + j, 8) for j in range(4)] for i in range(4)]
    sepce = sub(nsq(add(var(5), var(6))), cst(int(mp.ceil(SC * TA ** 2)) + 1, 0))
    nA = 0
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
        try: rec = cm.record(D, y, Ja(y), Fp, slA, kfA, [cm.lbCE(b2), sepce])
        except (OverflowError, ZeroDivisionError, ValueError) as ex: rec = dict(FAILREC); rec['y'] = str(ex)[:60]
        nA += 1
        if recfail('A%d' % (nA - 1), rec) and early: return done(False)
    want = 14 if singular else 15
    if cnt + nA + len(DsB) != want: notes.append('count %d != %d' % (cnt + nA + len(DsB), want)); info['fail'].append('count')
    if info['x3big'] and not all(info['x3big']): info['fail'].append('x3small')
    return done(not info['fail'])
def boxparams(p0, p1, K0, K1, h0, h1):
    pcP_, hP_ = zip(pcm(p0, p1), pcm(K0, K1), pcm(h0, h1), (S3C, S3H))
    cs = [p0 ** 2, p1 ** 2]; ds = [pp ** 2 * (1 - pp * KK) for pp in (p0, p1) for KK in (K0, K1)]
    es = [pp ** 3 * hh for pp in (p0, p1) for hh in (h0, h1)]
    pcA = [pcm(min(cs), max(cs))[0], pcm(min(ds), max(ds))[0], pcm(min(es), max(es))[0], S3C]
    hA = [pcm(min(cs), max(cs))[1], pcm(min(ds), max(ds))[1], pcm(min(es), max(es))[1], S3H]
    return list(pcP_), list(hP_), pcA, hA
def main():
    p0, p1, K0, K1, h0, h1 = [mp.mpf(v) for v in sys.argv[1:7]]; rest = sys.argv[7:]
    classes = rest[0].split(',') if rest and rest[0] != '-' else ['11', '1w', 'w1', 'ww', 'ww2']
    pcP, hP, pcA, hA = boxparams(p0, p1, K0, K1, h0, h1)
    print('BOX p [%s, %s] K [%s, %s] eta [%s, %s]' % tuple(mp.nstr(v, 8) for v in (p0, p1, K0, K1, h0, h1)), flush=True)
    allok, tot = True, 0.0
    for cn in classes:
        ok, dt, _, inf_ = run_class_ab(cn, pcA, hA, pcP, hP, p1, h1)
        print('   septest %s restarts %s' % (inf_.get('septest'), inf_.get('restarts')), flush=True)
        allok = allok and ok; tot += dt
    print('BOXRESULT %s allok %s cpu %.1f' % (' '.join(sys.argv[1:7]), allok, tot), flush=True)
if __name__ == '__main__':
    main()
