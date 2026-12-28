#!/usr/bin/env python3
"""w0h_kill_v1"""
import ln_ptm_v2 as LN


def prune(nodes, outs):
    n, need, stack = len(nodes), [False] * len(nodes), list(outs)
    while stack:
        i = stack.pop()
        if need[i]: continue
        need[i] = True
        nd = nodes[i]; t = nd[0]
        if t in ('add', 'sub', 'mul'): stack += [i - nd[1], i - nd[2]]
        elif t in ('neg', 'norm', 'rcp'): stack.append(i - nd[1])
        elif t == 'smul': stack.append(i - nd[2])
    remap, out = {}, []
    for i in range(n):
        if not need[i]: continue
        nd = nodes[i]; t = nd[0]; j = len(out)
        if t in ('add', 'sub', 'mul'): nd = (t, j - remap[i - nd[1]], j - remap[i - nd[2]])
        elif t in ('neg', 'norm'): nd = (t, j - remap[i - nd[1]])
        elif t == 'smul': nd = (t, nd[1], j - remap[i - nd[2]])
        elif t == 'rcp': nd = (t, j - remap[i - nd[1]], nd[2])
        remap[i] = j
        out.append(nd)
    return out, remap


def forms(V, inv):
    """V: e s G m1 m2 m3 U2 U3 x y a b h; inv(q, k) = reciprocal with seed k"""
    e, s, G, m1, m2, m3, U2, U3, x, y, a, b, h = (V[k] for k in ('e', 's', 'G', 'm1', 'm2', 'm3', 'U2', 'U3', 'x', 'y', 'a', 'b', 'h'))
    e2, s2 = e * e, s * s
    A, B = U2 * U2, U3 * U3
    pa, pb = e2 * B, e2 * A
    a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
    X, Y = U3 * y, U2 * x
    X2, Y2 = X * X, Y * Y
    X3 = X2 * X
    C12, C13, C23 = X * b, Y * a, (X * Y) * h
    x3 = ((e2 * e) * G) * X3
    D1 = 1 - x3
    n2, n3 = m2 * U2, m3 * U3
    x2, y2 = x * x, y * y
    N2 = (b3 * (U3 * (y * y2))) * ((pa - 1) * (m1 * pa + m3)) + (m2 * (U2 * (x * x2))) * (a3 * (pb - 1) + (e2 * (B - A)) * (X3 * h3))
    LL = n2 * ((x * a3) * (A - s2 * x2)) + n3 * ((y * b3) * (B - s2 * y2))
    nu = s2 + (n2 * (A * x) + n3 * (B * y))
    rD, rL, rC = inv(D1, 1), inv(LL, 2), inv(C23, 3)
    M = N2 * rD
    mu = -((M * nu) * rL)
    eps = ((m3 * C12 + m2 * C13) - M * ((m3 * X + m2 * Y) + e2 * s2)) * rC
    om = ((((C23 * C23) * C23) - (X3 * b3)) * (pa - 1) - M * X3) * ((rC * rC) * rC)
    P = m2 * m3
    AA = (1 - m1) + mu
    ma, me = m1 * AA, m1 * eps
    P3 = 3 * P
    PP = P3 * P
    F1, F2 = P + ma, P + me
    Nd = ((AA * ((PP + P3 * ma) + ma * ma) - eps * ((PP + P3 * me) + me * me)) + om * ((F1 * F1) * F1)) - mu * ((F2 * F2) * F2)
    Wd = 1 + m1 * om
    return dict(e2=e2, s2=s2, A=A, B=B, pa=pa, pb=pb, a3=a3, b3=b3, h3=h3, X=X, Y=Y, X3=X3, C12=C12, C13=C13, C23=C23, x3=x3, D1=D1, x2=x2, y2=y2, N2=N2, LL=LL, nu=nu, rD=rD, rL=rL, rC=rC,
                M=M, mu=mu, eps=eps, om=om, P=P, AA=AA, ma=ma, me=me, F1=F1, F2=F2, Nd=Nd, Wd=Wd, mNd=-Nd)


NAMES = ('e2', 's2', 'A', 'B', 'pa', 'pb', 'a3', 'b3', 'h3', 'X', 'Y', 'X3', 'C12', 'C13', 'C23', 'x3', 'D1', 'x2', 'y2', 'N2', 'LL', 'nu', 'rD', 'rL', 'rC', 'M', 'mu', 'eps', 'om', 'P', 'AA',
         'ma', 'me', 'F1', 'F2', 'Nd', 'Wd', 'mNd')


def kill_prog_full(ch='W0'):
    P = LN.Prog()
    Bq = LN.base_trace(P)
    U2, V3 = LN.pv(P, 3), LN.pv(P, 4)
    x, y, a, b, h = (LN.fv(P, j) for j in range(5))
    U3 = Bq['iu'] * U2 + Bq['G'] * V3
    inv = lambda q, k: LN.T(P, P.node1('rcp', q.i, k))
    F = forms(dict(e=Bq['e'], s=Bq['s'], G=Bq['G'], m1=Bq['m1'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, x=x, y=y, a=a, b=b, h=h), inv)
    KOt = [F['mNd'], F['Wd'], F['mu'], F['LL'], F['D1'], F['C23']]
    CHK = {nm: Bq[nm].i for nm in ('S', 'Pv', 'G', 'm1', 'dl', 'm2', 'm3') if nm in Bq}
    CHK['U3'] = U3.i
    for nm in NAMES: CHK[nm] = F[nm].i
    nodes, remap = prune(P.nodes, [q.i for q in KOt])
    return nodes, [remap[q.i] for q in KOt], {nm: remap[i] for nm, i in CHK.items() if i in remap}, [remap[F[k].i] for k in ('D1', 'LL', 'C23')], dict(pin='LN', chart=ch, S=2, D=(0, 1), ge=[3, 4, 5])


if __name__ == '__main__':
    from collections import Counter
    LN.set_sc(96)
    n, KO, CHK, DENS, _ = kill_prog_full()
    print(len(n), Counter(q[0] for q in n), KO, 'DENS', DENS, 'checkpoints', len(CHK))
