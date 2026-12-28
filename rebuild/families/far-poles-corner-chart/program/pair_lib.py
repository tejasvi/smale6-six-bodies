#!/usr/bin/env python3
"""Part of the program: two solutions close to each other in one record."""
import mpmath as mp
def make(pc, sg, A, B):
    var, add, sub, mul, cst, ONE, C, neg = pc.var, pc.add, pc.sub, pc.mul, pc.cst, pc.ONE, pc.C, pc.neg
    P, K, ETA = var(0), var(1), var(2)
    SG = ONE if sg > 0 else neg(ONE)
    ap = sub(ONE, mul(P, K))
    s = [var(4 + j) for j in range(5)]; SIG = var(9); uh = [ONE] + [var(10 + j) for j in range(4)]
    def Hrows(X1, Z, Y0, Y2, Y3, lin_only=False):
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
    # kill on the augmented cluster record (unknowns var 4..8 = (X1, Z, Y0, Y2, Y3))
    a = [var(4 + j) for j in range(5)]
    x0s = add(a[1], mul(P, a[2])); x2s = add(neg(a[0]), mul(P, a[3])); x3s = add(mul(SG, a[0]), mul(P, a[4]))
    cube = pc.cube
    Gg = add(add(add(add(cube(x0s), mul(ETA, cube(x3s))), mul(mul(C(3), mul(a[0], a[0])), a[3])),
                 add(neg(mul(mul(mul(C(3), P), a[0]), mul(a[3], a[3]))), mul(mul(P, P), cube(a[3])))), neg(mul(K, cube(x2s))))
    Haug = Hrows(*a)
    return {'F': E + G, 'Gg': Gg, 'Haug': Haug}
def evod(pc, sg):
    """Even / odd parts of Gg(s + r u^) (augmented chart, cubic in u), r^2 = sig: Gg(u+-) = Ev +- r Od. CE trees on the pair record vars."""
    var, add, sub, mul, ONE, C, neg = pc.var, pc.add, pc.sub, pc.mul, pc.ONE, pc.C, pc.neg
    P, K, ETA = var(0), var(1), var(2)
    SG = ONE if sg > 0 else neg(ONE)
    sX1, sZ, sY0, sY2, sY3 = [var(4 + j) for j in range(5)]; SIG = var(9)
    uX1, uZ, uY0, uY2, uY3 = [ONE] + [var(10 + j) for j in range(4)]
    def cub(a, b):      # (a + r b)^3
        return (add(mul(a, mul(a, a)), mul(mul(C(3), SIG), mul(a, mul(b, b)))), add(mul(mul(C(3), mul(a, a)), b), mul(SIG, mul(b, mul(b, b)))))
    def sq_lin(x, xu, y, yu):   # (x + r xu)^2 (y + r yu)
        ev = add(mul(mul(x, x), y), mul(SIG, add(mul(mul(xu, xu), y), mul(mul(C(2), mul(x, xu)), yu))))
        od = add(add(mul(mul(x, x), yu), mul(mul(C(2), mul(x, xu)), y)), mul(SIG, mul(mul(xu, xu), yu)))
        return ev, od
    def lin_sq(x, xu, y, yu):   # (x + r xu)(y + r yu)^2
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
def build(pc, gk, cm, sg, cn, ya, yb, env0, pcP, hP):
    """pair record + even/odd kill (|Ev|^4 - |sig|^2 |Od|^4 > 0) + cluster box Dc (for disjointness). Returns (rec, D, Dc, info)."""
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
        if mp.norm(st) < mp.mpf(10) ** -40 * (1 + mp.norm(mp.matrix(w))): break
    res = mp.norm(mp.matrix(Fw(w)))
    Jz = pc.num_jac(Fw, w)
    Fp = pc.num_jac(lambda pv: Fw(w, {t: pv[t] for t in range(4)}), [env0[t] for t in range(4)])
    sl = [[gk.slope3(ch['F'][i], 4 + j, 14) for j in range(10)] for i in range(10)]
    D = {'k': 4, 'n': 10, 'F': ch['F'], 'pc': list(pcP), 'h': list(hP)}
    rec = pc.recordK(D, w, Jz, Fp, sl, None, [])
    info = {'res': float(res), 'sig': complex(w[5]), 'kc': rec['kcheckA'], 'worst': rec['worst']}
    if not rec['kcheckA']:
        rec['kill'] = False; return rec, D, None, info
    def mag0(j):
        zz = gk.caeval(pc.var(4 + j), gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
        re_, im_ = zz; br = abs(re_[0]) + gk.arad(re_, D['h']); bi = abs(im_[0]) + gk.arad(im_, D['h'])
        return mp.sqrt(mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC
    B2r = mag0(5) * mp.mpf(1.02) + mp.mpf(10) ** -20
    B2 = int(mp.ceil(SC * B2r)) + 1
    kA = pc.sub(nsq(Ev), pc.mul(pc.cst(B2, 0), nsq(Od)))
    kB = pc.sub(pc.cst(int(mp.ceil(SC * B2r * B2r)) + 1, 0), nsq(pc.var(9)))
    try:
        okA, mgA = gk.posA(D, kA); okB, mgB = gk.posA(D, kB)
        okk = okA and okB; mg = mgA
    except (OverflowError, KeyError): okk, mg = False, None
    info['B2'] = float(B2r)
    rec['kill'] = okk; info['kill'] = okk; info['killmargin'] = (float(mg) if mg is not None else None)
    def mag(j):
        zz = gk.caeval(pc.var(4 + j), gk.envX_fn(D), D['h'], D['k'], gk.hsum(D['h']), {})
        re_, im_ = zz
        br = abs(re_[0]) + gk.arad(re_, D['h']); bi = abs(im_[0]) + gk.arad(im_, D['h'])
        return mp.sqrt(mp.mpf(br) ** 2 + mp.mpf(bi) ** 2) / SC
    smax = mag(5); umax = max([mp.mpf(1)] + [mag(6 + j) for j in range(4)])
    E = int(mp.ceil(SC * mp.sqrt(smax) * umax)) + 1
    Dc = {'k': 4, 'n': 5, 'F': ch['Haug'], 'pc': list(pcP), 'h': list(hP), 'cR': D['cR'][:5], 'cI': D['cI'][:5],
          'V': D['V'][:5] + D['V'][10:15], 'rR': [D['rR'][j] + E for j in range(5)], 'rI': [D['rI'][j] + E for j in range(5)]}
    info['E'] = float(E) / SC
    return rec, D, Dc, info
