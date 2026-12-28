"""certificates.py: a tube for each of the 120 solutions over a box |tau - tauc| <= h, |t - tc| <= ht."""
import edge_kit as CK
import end_kit as EK
mp = EK.mp


def newton2(pr, b, z, refs, it=30):
    """Newton's iteration, stopped when it moves away; (z, steps, first correction) or None"""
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

def path(pr, p0, p1, z, refs, scale_t=False, tol=mp.mpf('0.12'), dl0=mp.mpf(1), dmin=mp.mpf(2) ** -16):
    """follow a solution from p0 = (tau, t) to p1 on a straight line with step control: a step counts when every value keeps its branch and moves little"""
    lam = mp.mpf(0); dl = dl0; prev = None; n = 0
    pt = lambda l: (p0[0] + l * (p1[0] - p0[0]), p0[1] + l * (p1[1] - p0[1]))
    while lam < 1:
        l1 = min(mp.mpf(1), lam + dl); q = pt(l1); b = CK.base_pt(q[0], q[1])
        if prev is not None: g = z + (z - prev[1]) * (l1 - lam) / (lam - prev[0])
        elif scale_t: g = z * pt(lam)[1] / q[1]
        else: g = z
        r = None
        try: r = newton2(pr, b, g, refs)
        except Exception: r = None
        ok = r is not None
        if ok:
            z1, x1, first = r
            for a, c in zip(x1, refs):
                if abs(a - c) > tol * abs(c): ok = False; break
            if ok and abs(z1 - g) > tol * max(abs(z1 - z), abs(z) * mp.mpf('1e-9')) + tol * tol * abs(z): ok = False
        if ok:
            prev = (lam, z); lam = l1; z = z1; refs = x1; dl = dl * 2; n += 1
        else:
            dl = dl / 2; n += 1
            if dl < dmin or n > 400: raise ValueError("path stuck at %s" % mp.nstr(lam, 5))
    return z, refs

def track3(pr, kind, tauc, h, tc, ht, z0, refs0):
    """polynomials through the solution at the 81 points"""
    G = EK.GRID; nst = len(pr['steps']); sol = {}
    for i in sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2):
        a, c = G[i]; p1 = (tauc + h * a, tc + ht * c)
        if sol:
            j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - c) ** 2); zs, rs = sol[j]; p0 = (tauc + h * G[j][0], tc + ht * G[j][1])
        else: zs, rs = z0, refs0; p0 = (tauc, tc)
        if p0 != p1: sol[i] = path(pr, p0, p1, zs, list(rs)[:nst], scale_t=(kind in ('F', 'N')))
        else: r = newton2(pr, CK.base_pt(tauc, tc), zs, list(rs)[:nst]); sol[i] = (r[0], r[1])
    return EK.fit([sol[i][0] for i in range(len(G))], h), [EK.fit([sol[i][1][j] for i in range(len(G))], h) for j in range(nst)]

def kraw2(pr, BT, zC, xc_c, mults=(1.1, 1.25, 1.5, 2, 3, 5, 10, 30, 100, 1000)):
    """the radius of a tube in which there is exactly one solution: the smallest multiple m of the error of the polynomials that passes"""
    C = BT['C']; envb = BT['env']; TK = EK.TK; P = EK.P
    envC = EK.cert_steps(C, pr['steps'], [zC] + envb, xc_c)
    if envC is None: return None, "centre_steps"
    FC = EK.ev_tk(pr['F'].t, envC, C); one = TK.tk_cst(P, False, 1); zero = TK.tk_cst(P, False, 0)
    ssC = EK.slope_steps(C, pr['steps'], envC, [(zC, one)] + [(x, zero) for x in envb])
    if ssC is None: return None, "centre_slope"
    _, sl = EK.ev_ss(pr['F'].t, ssC, C)
    A = TK.noE(TK.invCand(P, EK.K, C.D, sl)); A = (A[0][:EK.Kd + 1], [], 0)
    aEw = EK.cb_up(C.cb(C.mul(A, FC))); kl = None
    for m in mults:
        rad = int(mp.mpf(aEw) * mp.mpf(m)) + 16
        if rad > EK.ONE >> 5: break
        zB = TK.tk_ballAt(zC, rad); envB = EK.cert_steps(C, pr['steps'], [zB] + envb, xc_c)
        if envB is None: break
        ssB = EK.slope_steps(C, pr['steps'], envB, [(zB, one)] + [(x, zero) for x in envb])
        if ssB is None: break
        _, slB = EK.ev_ss(pr['F'].t, ssB, C); kLip = EK.cb_up(C.cb(EK.sub(one, C.mul(A, slB)))); kl = kLip
        if kLip >= EK.ONE: break
        if aEw + ((kLip * rad) >> P) + 1 <= rad: return dict(rad=rad, A=A, aEw=aEw, kLip=kLip, envB=envB, zB=zB), "ok"
    return None, "no radius"


def small_im(f): return all(abs(p[2] - p[3]) < 1 << (EK.P - 68) for row in f[0] for p in row)


def realify(f): return ([[(p[0], p[1], 0, 0) for p in row] for row in f[0]], [], f[2])


def branch(pr, b, z, word):
    """values of the steps at a rough solution; word: for a cube root 0, 1, 2 = which of the three, for a square root 0 or 1 = its sign"""
    env = [z] + CK.base_env_pt(b); out = []; word = iter(word)
    for kind, R in pr['steps']:
        v = EK.ev_c(R.t, env); x = 1 / v if kind == 'inv' else mp.cbrt(v) * CK.W3 ** int(next(word)) if kind == 'cbrt' else (-1) ** int(next(word)) / mp.sqrt(v); env.append(x); out.append(x)
    return out


def mend(polys, fix):
    """last digits (data/last_digits.tsv): add whole numbers to single coefficients"""
    for p, j, re, im in fix:
        d = 0
        while j > d: d += 1; j -= d
        a = polys[p][0][d][j]; x, y = a[0] - a[1] + re, a[2] - a[3] + im; polys[p][0][d][j] = (max(x, 0), max(-x, 0), max(y, 0), max(-y, 0))


def one(kind, word, z, BT, box, zero, fix):
    pr = CK.PROGS[kind]; b0 = BT['b0']; C = BT['C']; z1, refs = CK.newton(pr, b0, z, branch(pr, b0, z, word)); assert abs(z1 - z) < mp.mpf('1e-3') * max(1, abs(z)), 'another solution'
    zf, xf = track3(pr, kind, *box, z1, refs); mend([zf] + xf, fix); real = kind in ('N', 'F') and abs(mp.im(z1)) < mp.mpf(10) ** -30 and all(small_im(f) for f in [zf] + xf)
    if real: zf, *xf = map(realify, [zf] + xf)
    kc, why = kraw2(pr, BT, zf, xf); assert kc is not None, why; envD = kc['envB']; fs, kills = CK.class_data(pr, BT, envD, real, zero)
    return dict(kind=kind, rad=kc['rad'], A=kc['A'], zf=zf, xf=xf, fs=fs, kills=kills, zsT=EK.ev_tk(CK.ZS[kind].t, envD, C), comps=[EK.ev_tk(e.t, envD, C) for e in pr['comps'].values()])


def edge(box, starts, fix):
    """starts: (family, branches, rough z) for each solution, in the order of the files; with 192 binary digits the exponents of t are 0"""
    BT, why = CK.base_tk(*box); assert BT is not None, why; return dict(box=box, recs=[one(kind, word, z, BT, box, EK.P > 128, fix.get(i, ())) for i, (kind, word, z) in enumerate(starts)], basecands=BT['cands'])
