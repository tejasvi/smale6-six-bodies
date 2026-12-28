#!/usr/bin/env python3
"""Part of the program: two solutions close to each other in one record."""
import math
import mpmath as mp


def make(pc, sg, A, B):
    """make (verbatim trees)."""
    var, add, sub, mul, cst, ONE, C, neg = pc.var, pc.add, pc.sub, pc.mul, pc.cst, pc.ONE, pc.C, pc.neg
    P, K, ETA = var(0), var(1), var(2)
    SG = ONE if sg > 0 else neg(ONE)
    ap = sub(ONE, mul(P, K))
    s = [var(4 + j) for j in range(5)]; SIG = var(9); uh = [ONE] + [var(10 + j) for j in range(4)]

    def Hrows(X1, Z, Y0, Y2, Y3):
        x3s = add(mul(SG, X1), mul(P, Y3)); x2s = add(neg(X1), mul(P, Y2)); zz = add(Z, mul(P, Y0))
        return [add(sub(sub(sub(mul(zz, zz), mul(ETA, x3s)), Y2), mul(K, X1)), mul(mul(P, K), Y2)),
                sub(sub(neg(Y0), mul(ap, x2s)), mul(mul(mul(A, P), ETA), x3s)),
                sub(sub(sub(add(mul(mul(C(-2), X1), Y2), mul(P, mul(Y2, Y2))), Y0), X1), mul(mul(mul(B, P), ETA), x3s)),
                sub(sub(sub(add(mul(mul(mul(C(2), SG), X1), Y3), mul(P, mul(Y3, Y3))), Y0), mul(A, X1)), mul(mul(B, ap), x2s)),
                sub(Z, mul(X1, X1))]
    X1, Z, Y0, Y2, Y3 = s; uX1, uZ, uY0, uY2, uY3 = uh
    Hs = Hrows(X1, Z, Y0, Y2, Y3)
    Q = [mul(add(uZ, mul(P, uY0)), add(uZ, mul(P, uY0))), cst(0, 0),
         add(mul(mul(C(-2), uX1), uY2), mul(P, mul(uY2, uY2))),
         add(mul(mul(mul(C(2), SG), uX1), uY3), mul(P, mul(uY3, uY3))), neg(mul(uX1, uX1))]
    E = [add(Hs[i], mul(SIG, Q[i])) for i in range(5)]
    zz = add(Z, mul(P, Y0)); uzz = add(uZ, mul(P, uY0)); ux3 = add(mul(SG, uX1), mul(P, uY3)); ux2 = add(neg(uX1), mul(P, uY2))
    G = [add(sub(sub(sub(mul(C(2), mul(zz, uzz)), mul(ETA, ux3)), uY2), mul(K, uX1)), mul(mul(P, K), uY2)),
         sub(sub(neg(uY0), mul(ap, ux2)), mul(mul(mul(A, P), ETA), ux3)),
         sub(sub(sub(add(mul(C(-2), add(mul(X1, uY2), mul(uX1, Y2))), mul(mul(C(2), P), mul(Y2, uY2))), uY0), uX1), mul(mul(mul(B, P), ETA), ux3)),
         sub(sub(sub(add(mul(mul(C(2), SG), add(mul(X1, uY3), mul(uX1, Y3))), mul(mul(C(2), P), mul(Y3, uY3))), uY0), mul(A, uX1)), mul(mul(B, ap), ux2)),
         sub(uZ, mul(mul(C(2), X1), uX1))]
    return {'F': E + G}


def evod(pc, sg):
    """evod (verbatim trees): Gg(s + r uhat) = Ev + r Od, r^2 = sig."""
    var, add, sub, mul, ONE, C, neg = pc.var, pc.add, pc.sub, pc.mul, pc.ONE, pc.C, pc.neg
    P, K, ETA = var(0), var(1), var(2)
    SG = ONE if sg > 0 else neg(ONE)
    sX1, sZ, sY0, sY2, sY3 = [var(4 + j) for j in range(5)]; SIG = var(9)
    uX1, uZ, uY0, uY2, uY3 = [ONE] + [var(10 + j) for j in range(4)]

    def cub(a, b):
        return (add(mul(a, mul(a, a)), mul(mul(C(3), SIG), mul(a, mul(b, b)))), add(mul(mul(C(3), mul(a, a)), b), mul(SIG, mul(b, mul(b, b)))))

    def sq_lin(x, xu, y, yu):
        ev = add(mul(mul(x, x), y), mul(SIG, add(mul(mul(xu, xu), y), mul(mul(C(2), mul(x, xu)), yu))))
        od = add(add(mul(mul(x, x), yu), mul(mul(C(2), mul(x, xu)), y)), mul(SIG, mul(mul(xu, xu), yu)))
        return ev, od

    def lin_sq(x, xu, y, yu):
        ev = add(mul(x, mul(y, y)), mul(SIG, add(mul(mul(C(2), mul(xu, y)), yu), mul(x, mul(yu, yu)))))
        od = add(add(mul(xu, mul(y, y)), mul(mul(C(2), mul(x, y)), yu)), mul(SIG, mul(xu, mul(yu, yu))))
        return ev, od
    e1, o1 = cub(add(sZ, mul(P, sY0)), add(uZ, mul(P, uY0)))
    e2, o2 = cub(add(mul(SG, sX1), mul(P, sY3)), add(mul(SG, uX1), mul(P, uY3)))
    e3, o3 = sq_lin(sX1, uX1, sY2, uY2)
    e4, o4 = lin_sq(sX1, uX1, sY2, uY2)
    e5, o5 = cub(sY2, uY2)
    e6, o6 = cub(add(neg(sX1), mul(P, sY2)), add(neg(uX1), mul(P, uY2)))

    def comb(t1, t2, t3, t4, t5, t6):
        return add(add(add(add(add(t1, mul(ETA, t2)), mul(C(3), t3)), neg(mul(mul(C(3), P), t4))), mul(mul(P, P), t5)), neg(mul(K, t6)))
    return comb(e1, e2, e3, e4, e5, e6), comb(o1, o2, o3, o4, o5, o6)


def start(ua, ub):
    s = [(ua[j] + ub[j]) / 2 for j in range(5)]
    r = (ua[0] - ub[0]) / 2
    uh = [(ua[j] - ub[j]) / (2 * r) for j in range(5)]
    return s + [r * r] + uh[1:]


def aug(y, pcen, sg):
    X1 = y[1] / pcen; Y0 = (y[0] / pcen ** 2 - X1 ** 2) / pcen; Y2 = (y[2] / pcen + X1) / pcen; Y3 = (y[3] / pcen - sg * X1) / pcen
    return [X1, X1 * X1, Y0, Y2, Y3]


def csqrt(v):
    """smallest integer r >= 0 with r^2 >= v (v integer)"""
    if v <= 0:
        return 0
    r = math.isqrt(v)
    return r if r * r >= v else r + 1


def ubound(gk, D, j):
    """Lean P1CN.B4.CertCl.ubound: fbound(real form) + fbound(imag form), fbound = |c| + arad (exact Ints)"""
    n, k = D['n'], D['k']
    fR = (D['cR'][j], list(D['V'][j][:k]), D['rR'][j]); fI = (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j])
    return abs(fR[0]) + gk.arad(fR, D['h']) + abs(fI[0]) + gk.arad(fI, D['h'])


def cix(j):
    return 0 if j == 0 else j + 1


def dc4(pc, D, E, Frows):
    """Lean dcP: pole-record layout (n = 4) box of the pair s-forms of X1, Y0, Y2, Y3, radii + E"""
    return {'k': 4, 'n': 4, 'F': Frows, 'pc': list(D['pc']), 'h': list(D['h']),
            'cR': [D['cR'][cix(j)] for j in range(4)], 'cI': [D['cI'][cix(j)] for j in range(4)],
            'V': [list(D['V'][cix(j)][:4]) for j in range(4)] + [list(D['V'][10 + cix(j)][:4]) for j in range(4)],
            'rR': [D['rR'][cix(j)] + E for j in range(4)], 'rI': [D['rI'][cix(j)] + E for j in range(4)]}


def build(pc, gk, cm, sg, cn, ya, yb, env0, pcP, hP, Frows4):
    """pair record (Krawczyk on the pair system) + pair kill (Lean kAP / kBP) + widening E (Lean ubound) + cluster box Dc4.
    Returns (D, Dc, info); D carries V, Y, Z, cR, cI, rR, rI, B2, E; info['ok'] = all pair-side checks of clOKP that do not
    depend on the census thresholds (kcheckA, zinvOK, E bounds, nzA(Dc4, 0), kA, kB)."""
    SC = pc.SC
    A_ce, B_ce = cm.CLASSES[cn][0], cm.CLASSES[cn][1]
    ch = make(pc, sg, A_ce, B_ce)
    Ev, Od = evod(pc, sg)
    nsq = pc.nsq
    pcen = env0[0]
    w = start(aug(ya, pcen, sg), aug(yb, pcen, sg))

    def Fw(z, pr=None):
        env = dict(env0 if pr is None else pr); env.update({4 + j: z[j] for j in range(10)})
        return [pc.ce_eval(ch['F'][i], env) for i in range(10)]
    for _ in range(80):
        Jz = pc.num_jac(Fw, w); st = mp.lu_solve(Jz, -mp.matrix(Fw(w))); w = [w[j] + st[j] for j in range(10)]
        if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(w))):
            break
    res = mp.norm(mp.matrix(Fw(w)))
    Jz = pc.num_jac(Fw, w)
    Fp = pc.num_jac(lambda pv: Fw(w, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
    sl = [[gk.slope3(ch['F'][i], 4 + j, 14) for j in range(10)] for i in range(10)]
    D = {'k': 4, 'n': 10, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
    rec = pc.recordK(D, w, Jz, Fp, sl, None, [])
    info = {'res': float(res), 'sig': complex(w[5]), 'kc': rec['kcheckA'], 'zi': rec['zinvOK'], 'worst': rec['worst'],
            'ok': False}
    if not (rec['kcheckA'] and rec['zinvOK']):
        return D, None, info
    # widening E (Lean clOKP: ub5 * SC <= E^2, ub5 * ub(7+j)^2 <= E^2 SC)
    ub5 = ubound(gk, D, 5)
    E = csqrt(ub5 * SC)
    for j in range(3):
        ubj = ubound(gk, D, 7 + j)
        E = max(E, csqrt(-((-(ub5 * ubj * ubj)) // SC)))
    D['E'] = E
    # pair kill: B2 >= 1.02 max|sig| (Euclidean max over the pair box) + margin
    zz = gk.caeval(pc.var(9), gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
    br = abs(zz[0][0]) + gk.arad(zz[0], D['h']); bi = abs(zz[1][0]) + gk.arad(zz[1], D['h'])
    B2r = mp.sqrt(mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC * mp.mpf('1.02') + mp.mpf(10) ** -20
    B2 = int(mp.ceil(SC * B2r)) + 1
    D['B2'] = B2
    kA = pc.sub(nsq(Ev), pc.mul(pc.cst(B2, 0), nsq(Od)))
    kB = pc.sub(pc.mul(pc.cst(B2, 0), pc.cst(B2, 0)), nsq(pc.var(9)))
    try:
        okA, mgA = gk.posA(D, kA); okB, mgB = gk.posA(D, kB)
    except (OverflowError, KeyError):
        okA, okB, mgA = False, False, None
    Dc = dc4(pc, D, E, Frows4)
    oknz = cm.nzA(Dc, 0)
    info.update({'E': float(E) / SC, 'B2': float(B2r), 'kA': okA, 'kB': okB, 'killmargin': (float(mgA) if mgA is not None else None),
                 'nz': oknz, 'ok': bool(okA and okB and oknz)})
    return D, Dc, info


def phase_x0(pc, gk, Dc, thrPB):
    """Lean lbX0phP on Dc4: phase ph = conj(x0s(centre)) / |x0s(centre)| (|ph| <= 1 at scale SC), thrS = csqrt(thrPB SC);
    returns (ok, phR, phI, thrS)."""
    SC = pc.SC
    env = {0: mp.mpf(Dc['pc'][0]) / SC, 1: mp.mpf(Dc['pc'][1]) / SC, 2: mp.mpf(Dc['pc'][2]) / SC, 3: mp.sqrt(3)}
    env.update({4 + j: mp.mpc(Dc['cR'][j], Dc['cI'][j]) / SC for j in range(4)})
    x0s = pc.add(pc.mul(pc.var(4), pc.var(4)), pc.mul(pc.var(0), pc.var(5)))
    v = pc.ce_eval(x0s, env)
    if abs(v) == 0:
        return False, SC, 0, 0
    ph = mp.conj(v) / abs(v)
    cr, ci = int(mp.nint(SC * mp.re(ph))), int(mp.nint(SC * mp.im(ph)))
    while cr * cr + ci * ci > SC * SC:
        if abs(cr) >= abs(ci):
            cr -= 1 if cr > 0 else -1
        else:
            ci -= 1 if ci > 0 else -1
    thrS = csqrt(thrPB * SC)
    ce_ = pc.sub(pc.mul(pc.cst(cr, ci), x0s), pc.cst(thrS, 0))
    try:
        ok = gk.posA(Dc, ce_)[0]
    except (OverflowError, KeyError):
        ok = False
    return ok, cr, ci, thrS


def lean_clrec(cm, D, phR, phI, thrS):
    return ('  { cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n'
            '    E := (%d), B2 := (%d), phR := (%d), phI := (%d), thrS := (%d) }' %
            (cm.lean_li(D['cR']), cm.lean_li(D['cI']), cm.lean_lli([rw[:4] for rw in D['V']]), cm.lean_li(D['rR']),
             cm.lean_li(D['rI']), cm.lean_lli(D['Y']), cm.lean_lli(D['Z']), D['E'], D['B2'], phR, phI, thrS))
