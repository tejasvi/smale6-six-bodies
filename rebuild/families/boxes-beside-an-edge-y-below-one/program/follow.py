# follow.py : one solution over the whole box: path following with step control, the fit of polynomials, the Krawczyk test, and the tests by which it drops out
import edge as CK
import tests_one as CK2
import tests_two as CK3
EK = CK.EK; TK = CK.TK; mp = CK.mp


def newton(pr, b, z, refs, it=30):
    """Newton's method with a stop when it runs away; (z, values of the steps, first correction) or None"""
    first = None; last = None
    for k in range(it):
        Fv, xs, _ = CK.resid_pt(pr, b, z, refs)
        hh = mp.mpf(10) ** -25 * max(1, abs(z))
        F1, _, _ = CK.resid_pt(pr, b, z + hh, xs); F0, _, _ = CK.resid_pt(pr, b, z - hh, xs)
        dF = (F1 - F0) / (2 * hh)
        if dF == 0: return None
        dz = Fv / dF; z -= dz; refs = xs; a = abs(dz)
        if first is None: first = a
        if a < mp.mpf(10) ** -45 * max(1, abs(z)): return z, refs, first
        if k >= 3 and last is not None and a > last * 4: return None
        last = a
    return None


def path(pr, p0, p1, z, refs, scale_t):
    """the solution carried along a straight line from p0 = (tau, t) to p1; a step is halved when a root changes its branch or the solution moves too far"""
    tol = mp.mpf('0.12'); lam = mp.mpf(0); dl = mp.mpf(1); prev = None; n = 0
    pt = lambda l: (p0[0] + l * (p1[0] - p0[0]), p0[1] + l * (p1[1] - p0[1]))
    while lam < 1:
        l1 = min(mp.mpf(1), lam + dl); q = pt(l1); b = CK.base_pt(q[0], q[1])
        if prev is not None: g = z + (z - prev[1]) * (l1 - lam) / (lam - prev[0])
        elif scale_t: g = z * pt(lam)[1] / q[1]
        else: g = z
        try: r = newton(pr, b, g, refs)
        except Exception: r = None
        ok = r is not None
        if ok:
            z1, x1, first = r
            ok = all(abs(a - c) <= tol * abs(c) for a, c in zip(x1, refs)) and abs(z1 - g) <= tol * max(abs(z1 - z), abs(z) * mp.mpf('1e-9')) + tol * tol * abs(z)
        n += 1
        if ok:
            prev = (lam, z); lam = l1; z = z1; refs = x1; dl = dl * 2
        else:
            dl = dl / 2
            if dl < mp.mpf(2) ** -16 or n > 400: raise ValueError("path stuck at %s" % mp.nstr(lam, 5))
    return z, refs


def track(pr, kind, tau, h, t, ht, z0, refs0, rot):
    """polynomials for z, the steps and (forms X and Y) the steps with a turned root, out of the solutions at (K + 3)^2 points of the box"""
    G = EK.GRID; nst = len(pr['steps']); sol = {}
    for i in sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2):
        a, c = G[i]; p1 = (tau + h * a, t + ht * c)
        if sol:
            j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - c) ** 2); zs, rs, rr = sol[j]; p0 = (tau + h * G[j][0], t + ht * G[j][1])
        else: zs, rs, rr = z0, refs0, rot; p0 = (tau, t)
        if p0 != p1: zn, xs = path(pr, p0, p1, zs, list(rs)[:nst], kind in ('F', 'N'))
        else: zn, xs = newton(pr, CK.base_pt(tau, t), zs, list(rs)[:nst])[:2]
        if rot is None: sol[i] = (zn, xs, [])
        else: sol[i] = (zn,) + CK.full_pt(pr, CK.base_pt(p1[0], p1[1]), zn, xs, rr)
    cols = lambda k, n: [EK.fit([sol[i][k][j] for i in range(len(G))], h) for j in range(n)]
    return EK.fit([sol[i][0] for i in range(len(G))], h), cols(1, nst), [] if rot is None else cols(2, len(pr['rot']))


def small_im(f):
    lim = 1 << (EK.P - 68)
    return all(abs(p[2] - p[3]) < lim for row in f[0] for p in row) and all(abs(p[2] - p[3]) < lim for p in f[1])


def realify(f):
    return ([[(p[0], p[1], 0, 0) for p in row] for row in f[0]], [(p[0], p[1], 0, 0) for p in f[1]], f[2])


def krawczyk(pr, BT, zC, xc):
    """the radius: the smallest multiple of the fit error that passes"""
    C = BT['C']; envb = BT['env']; P = EK.P; one = TK.tk_cst(P, False, 1); zero = TK.tk_cst(P, False, 0)
    envC = EK.cert_steps(C, pr['steps'], [zC] + envb, xc)
    if envC is None: return None, 'steps at the middle'
    ssC = EK.slope_steps(C, pr['steps'], envC, [(zC, one)] + [(x, zero) for x in envb])
    if ssC is None: return None, 'slope at the middle'
    A = TK.noE(TK.invCand(P, EK.K, C.D, EK.ev_ss(pr['F'].t, ssC, C)[1])); A = (A[0][:EK.Kd + 1], [], 0)
    err = EK.cb_up(C.cb(C.mul(A, EK.ev_tk(pr['F'].t, envC, C))))
    for m in (1.1, 1.25, 1.5, 2, 3, 5, 10, 30, 100, 1000):
        rad = int(mp.mpf(err) * mp.mpf(m)) + 16
        if rad > EK.ONE >> 5: break
        zB = TK.tk_ballAt(zC, rad); envB = EK.cert_steps(C, pr['steps'], [zB] + envb, xc)
        if envB is None: break
        ssB = EK.slope_steps(C, pr['steps'], envB, [(zB, one)] + [(x, zero) for x in envb])
        if ssB is None: break
        lip = EK.cb_up(C.cb(EK.sub(one, C.mul(A, EK.ev_ss(pr['F'].t, ssB, C)[1]))))
        if lip >= EK.ONE: break
        if err + ((lip * rad) >> P) + 1 <= rad: return dict(rad=rad, A=A, envB=envB), 'ok'
    return None, 'no radius'


def flat(S, x):
    """a real polynomial R with R * x nearly constant in its larger part, when the imaginary part of the product then has a sign"""
    h = mp.mpf(S.C.D[0]) / EK.TWO_P; vals = [CK2.tk_eval(x, a * h, b * h) for a, b in EK.GRID]; best = None
    for part in (mp.re, mp.im):
        w = [part(z) for z in vals]
        if any(a == 0 for a in w) or not (all(a > 0 for a in w) or all(a < 0 for a in w)): continue
        R = EK.fit([1 / a for a in w], h, real=True); cb = S.C.cb(S.C.mul(R, x)); m = mp.mpf(abs(cb[2] - cb[3])) / max(1, cb[4])
        if best is None or m > best[2]: best = (EK.cb_imNz(cb), R, m)
    return best[1] if best and best[0] else None


def flat_neg(S, x):
    """a real polynomial R with R * (R * x) near -1 for a real x < 0"""
    h = mp.mpf(S.C.D[0]) / EK.TWO_P; w = [mp.re(CK2.tk_eval(x, a * h, b * h)) for a, b in EK.GRID]
    if not all(a < 0 for a in w): return None
    R = EK.fit([1 / mp.sqrt(-a) for a in w], h, real=True)
    return R if EK.cb_reNeg(S.C.cb(S.C.mul(R, S.C.mul(R, x)))) else None


def tests(pr, BT, env, real):
    """form S: for both signs of the square roots the first test that shows a contradiction: (the free exponents, [(name, polynomial)] * 2) or None"""
    C = BT['C']; S = CK.make_S(BT); q = dict(CK.base_sv(BT))
    for n, (ex, e) in pr['sv'](0).items(): q[n] = (EK.ev_tk(ex.t, env, C), e)
    q0 = {}; fs = []
    for n in CK2.ORDER20:
        f = S.tdeg(q[n][0]) if n in q else 0; fs.append(f)
        if n in q: q0[n] = (S.C.mul(S.upow(-f), q[n][0]) if f else q[n][0], q[n][1], f)
    fp = CK.sv_formulas_c1(S, q0, 1); fm = CK.sv_formulas_c1(S, q0, -1); out = []
    if not all(EK.cb_nz(C.cb(fp[n][0])) for n in ('P', 'Q', 'R')): return None
    for f in (fp, fm):
        got = None
        if EK.cb_notNonnegReal(C.cb(CK.sgm(S, f['E3']))): got = ('e3d', None)
        elif EK.cb_reNeg(C.cb(CK.sgm(S, f['Hol']))): got = ('holder', None)
        elif EK.cb_imNz(C.cb(f['N5N3c'][0])): got = ('imNz', None)
        elif EK.cb_reNeg(C.cb(CK.sgm(S, f['N5N3c']))): got = ('reNeg', None)
        elif real: got = ('real', None)
        else:
            for name, how, x in (('imR', flat, f['N5N3c'][0]), ('e3R', flat, f['E3'][0]), ('holR', flat_neg, f['Hol'][0])):
                R = how(S, x)
                if R is not None:
                    got = (name, R)
                    break
        if got is None: return None
        out.append(got)
    return [fs, [], []], out


def old_tests(pr, BT, env):
    """forms X and Y: the free exponents also for the two turned roots, and no real polynomials"""
    ok, r, _ = CK3.class_tests_v3(pr, BT, env)
    return (r['fs'], [(r['kill' + s], r['j5' + s]) for s in 'PM']) if ok else None
