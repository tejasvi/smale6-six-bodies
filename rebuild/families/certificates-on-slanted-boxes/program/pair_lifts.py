"""Both members of a pair are excluded by the quotient that has to be a ratio of real masses: two theorems, one for each sign of the lift, for the data part of a pair module (Lean module CFWD.PairKillSV1). When one test over the whole box does not close, OpenLift is raised."""
import math


class OpenLift(Exception):
    pass


def isq(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def shE(T, F, K, E0, c2, m3, ms):
    """as SCSL.shE"""
    cst = lambda a, b, e: F.ccstD(K, a, b, e)
    Q = list(E0)
    d = T.csub(K, Q[0], cst(c2, 0, 64))
    Q[1] = T.cadd(K, Q[1], T.cmulC(K, cst(m3, 0, 40), d))
    Q[2] = T.cadd(K, Q[2], T.cmulC(K, cst(ms, 0, 40), d))
    return Q


def one_node(T, E, F, K, En, xi):
    """the mass quotient of both members on the environment En, tau may vanish: (sj, sk, R2, lift A closes, lift B closes)"""
    S = K.S
    add, sub, mul = (lambda x, y: T.cadd(K, x, y)), (lambda x, y: T.csub(K, x, y)), (lambda x, y: T.cmulC(K, x, y))
    cst, m1, cnj = (lambda a, b, e: F.ccstD(K, a, b, e)), (lambda x: T.mag1(K, x)), E.cnj
    one, t = cst(1, 0, 0), En[13]
    eta = lambda j: one if j == xi else En[9 + (j - 1 if j < xi else j - 2)]
    pm = lambda a, b: (add(mul(a[0], b[0]), mul(t, mul(a[1], b[1]))), add(mul(a[0], b[1]), mul(a[1], b[0])))
    z = [None] + [(En[3 + j], eta(j)) for j in range(1, 6)]
    Z, X = [z[1], z[2]], [pm(z[1], z[3]), pm(z[2], z[4]), pm(z[1], pm(z[2], z[5]))]
    mag = lambda p: sum(m1(q) for c in p for q in c) / 2.0 ** S
    ex = lambda L: max(0, math.ceil(math.log2(max(1e-9, max(mag(p) for p in L)))))
    sj, sk = ex(Z), ex(X)
    if sj:
        c = cst(1, 0, sj)
        Z = [(mul(a, c), mul(b, c)) for a, b in Z]
    if sk:
        c = cst(1, 0, sk)
        X = [(mul(a, c), mul(b, c)) for a, b in X]
    cu = lambda a: pm(pm(a, a), a)
    i3 = T.ckmul(K, mul(mul(En[2], En[2]), En[2]), 0, 1)
    Aa, Bb = sub(one, i3), add(one, i3)
    U, V = add(Bb, mul(mul(En[0], En[3]), Aa)), mul(En[1], Aa)
    V2, U2, a22 = mul(V, V), mul(U, U), mul(En[3], En[3])
    k, X, Z = [mul(sub(a22, one), V2), sub(U2, V2), sub(U2, mul(a22, V2))], [cu(a) for a in X], [cu(a) for a in Z]
    N = [add(sub(mul(k[0], X[0][i]), mul(k[1], X[1][i])), mul(k[2], X[2][i])) for i in (0, 1)]
    D = [mul(V2, sub(Z[0][i], Z[1][i])) for i in (0, 1)]
    T2 = m1(t[0]) + m1(t[1])
    R2 = isq(T2 << S)
    a, b, c, g = mul(N[0], cnj(D[0])), mul(N[1], cnj(D[1])), mul(N[1], cnj(D[0])), cnj(mul(N[0], cnj(D[1])))
    W = add(a, mul(cst(T2, 0, S + 1), b))
    f = lambda q, be: T2 * m1(q) // 2 ** (S + 1) + 1 + (R2 * (m1(be[0]) + m1(be[1])) // 2 ** S + 1)
    W = T.caddErr(W, f(b[0], add(c, g)), f(b[1], sub(c, g)))
    im = E.posT(K, W[1]) or E.negT(K, W[1])
    return sj, sk, R2, bool(im or E.negT(K, W[0])), bool(im or E.posT(K, W[0]))


def lines(T, E, F, Ks, x, n):
    assert x['W'] == 160 and tuple(x['cfg']) == (12, 7, 8, 4), 'kits'
    Ks = Ks or [T.mk_kit(g, 64, 160) for g in range(13)]
    K = Ks[4]
    E0 = E.envMof(Ks[12], K, 11, x['pc'], x['h'], x['rR'], x['rI'], E.xR(Ks[12], Ks[8], x['X']))
    sj, sk, R2, a, b = one_node(T, E, F, K, shE(T, F, K, E0, x['pc'][0], x['m3'], x['ms']), x['xi'])
    if not (a and b):
        raise OpenLift('%s: lift %s open at the one node' % (x.get('id', n), '' if a else 'A' + ('' if b else 'B')))
    L = []
    for lf, nA, nB, sg in (('A', 'true', 'false', 'false'), ('B', 'false', 'true', 'true')):
        L += ['theorem %s_kill_%s {Q : RG.GPt → Prop} : HVRKM.CoreP.LPQ Q %s_data.slotA %s ∧ HVRKM.CoreP.LPQ Q %s_data.slotB %s :=' % (n, lf, n, sg, n, sg),
              '  CFWD.pairKillS_lpq %s_data K12 K8 K4 K12_lok K4_lok rfl rfl %d rfl %s_pc %s_h %s_S %s_rR %s_rI %s_nw.1 (by decide +kernel) (fun _ _ _ _ h => h) %d %d %s %s (.d (.m %d)) %s rfl (by decide +kernel)' % (n, x['xi'], n, n, n, n, n, n, sj, sk, nA, nB, R2, sg), '']
    return L
