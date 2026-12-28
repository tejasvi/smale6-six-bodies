#!/usr/bin/env python3
"""The packed arithmetic of the Lean kit of order 3, number for number."""
KB = 2 ** 256
KO = 2 ** 255
KBIG = 2 ** 255
KSC = 2 ** 80
SC = KSC
KOB = KO - KBIG // KSC
W5 = [0, 1, 3, 7, 12]
PQL = []
for _t in range(5):
    for _s in range(_t + 1):
        PQL.append((_s, _t, W5[_s] + W5[_t]))


def KP(p):
    return 1 << (256 * p)


OL = sum(KP(p) for p in W5)
OQ = sum(KP(p) for (_, _, p) in PQL)
M80L = (KSC - 1) * OL
M80Q = (KSC - 1) * OQ
OOL = KO * OL
OOQ = KO * OQ
CC = KO * KO + KBIG
CL = 2 * KO * KO * OL + KBIG * OL
CQ = 2 * KO * KO * OQ + KO * KO * (OL * OL) + KBIG * OQ
CCC = (4 * KO * KO + KBIG) * OQ


def nsub(a, b):
    return a - b if a >= b else 0


def kdig(Y, p):
    return (Y >> (256 * p)) % KB


def kad(x, y):
    return x - y if y <= x else y - x


def kcd(x, y):
    return (x + nsub(y, 1)) // y


def toNat(x):
    return x if x > 0 else 0



def pconst(x):
    return (toNat(KO + x), OOL, OOQ, 0, 0, 0, abs(x) < KBIG)


def paff(c, l0, l1, l2, l3, l4):
    ls = [l0, l1, l2, l3, l4]
    bl = max(abs(v) for v in ls)
    L = toNat(OOL + l0 * KP(0) + l1 * KP(1) + l2 * KP(3) + l3 * KP(7) + l4 * KP(12))
    return (toNat(KO + c), L, OOQ, 0, bl, 0, (abs(c) < KBIG) and (bl < KBIG))


def pla(h, x):
    L = x[1]
    s = 0
    for t in range(5):
        s += kad(kdig(L, W5[t]), KO) * h[t]
    return kcd(s, KSC)


def qraw(h, Y):
    tot = 0
    for t in range(5):
        r = 0
        for s in range(t + 1):
            r += kad(kdig(Y, W5[s] + W5[t]), KO) * h[s]
        tot += r * h[t]
    return tot


def pqa(h, x):
    return kcd(qraw(h, x[2]), KSC * KSC)


def pYL(a, b):
    return nsub(a[0] * b[1] + b[0] * a[1] + CL, KO * (a[1] + b[1]) + OOL * (a[0] + b[0]))


def pYQ(a, b):
    return nsub(a[0] * b[2] + b[0] * a[2] + a[1] * b[1] + CQ, KO * (a[2] + b[2]) + OOQ * (a[0] + b[0]) + OOL * (a[1] + b[1]))


def pflL(Y):
    return ((Y - (Y & M80L)) >> 80) + KOB * OL


def pflQ(Y):
    return ((Y - (Y & M80Q)) >> 80) + KOB * OQ



def toP2(x):
    return (x[0], x[1], x[2], x[8], x[9], x[10], x[12])


def p3const(v):
    p = pconst(v)
    return (p[0], OOL, OOQ, OOQ, OOQ, OOQ, OOQ, OOQ, 0, 0, 0, 0, p[6])


def p3aff(c, l0, l1, l2, l3, l4):
    p = paff(c, l0, l1, l2, l3, l4)
    return (p[0], p[1], OOQ, OOQ, OOQ, OOQ, OOQ, OOQ, 0, p[4], 0, 0, p[6])


def p3add(a, b):
    c = nsub(a[0] + b[0], KO)
    L = nsub(a[1] + b[1], OOL)
    Q = nsub(a[2] + b[2], OOQ)
    Cs = [nsub(a[3 + u] + b[3 + u], OOQ) for u in range(5)]
    bL = a[9] + b[9]
    bQ = a[10] + b[10]
    bC = a[11] + b[11]
    ok2 = a[12] and b[12] and (kad(c, KO) < KBIG) and (bL < KBIG) and (bQ < KBIG)
    return (c, L, Q, Cs[0], Cs[1], Cs[2], Cs[3], Cs[4], a[8] + b[8], bL, bQ, bC, ok2 and (bC < KBIG))


def p3neg(a):
    return (nsub(2 * KO, a[0]), nsub(2 * OOL, a[1]), nsub(2 * OOQ, a[2])) + tuple(nsub(2 * OOQ, a[3 + u]) for u in range(5)) + \
        (a[8], a[9], a[10], a[11], a[12])


def p3sub(a, b):
    return p3add(a, p3neg(b))


def pca(h, a):
    s = 0
    for u in range(5):
        s += h[u] * qraw(h, a[3 + u])
    return kcd(s, KSC * KSC * KSC)


def p3mag(h, a):
    return kad(a[0], KO) + pla(h, toP2(a)) + pqa(h, toP2(a)) + pca(h, a) + a[8]


def pYC(ac, bc, aQ, bQ, x, y, ca, cb):
    return nsub(ac * cb + bc * ca + x * bQ + y * aQ + CCC, KO * (ca + cb + aQ + bQ) + OOQ * (ac + bc + x + y))


def p3mul(h, hs, qs, cs, a, b):
    ka, kb = kad(a[0], KO), kad(b[0], KO)
    c = nsub(a[0] * b[0] + CC, KO * (a[0] + b[0])) // KSC + KOB
    L = pflL(pYL(a, b))
    Q = pflQ(pYQ(a, b))
    Cs = [pflQ(pYC(a[0], b[0], a[2], b[2], kdig(a[1], W5[u]), kdig(b[1], W5[u]), a[3 + u], b[3 + u])) for u in range(5)]
    la, lb = pla(h, toP2(a)), pla(h, toP2(b))
    qa, qb = pqa(h, toP2(a)), pqa(h, toP2(b))
    ca, cb = pca(h, a), pca(h, b)
    X = ka * b[8] + kb * a[8] + (la + qa + ca + a[8]) * (lb + qb + cb + b[8])
    Yk = la * lb + la * qb + qa * lb
    e = kcd(nsub(X, Yk), KSC) + 1 + hs + qs + cs
    gL = ka * b[9] + kb * a[9]
    gQ = ka * b[10] + kb * a[10] + 2 * (a[9] * b[9])
    gC = ka * b[11] + kb * a[11] + a[9] * b[10] + b[9] * a[10]
    ok2 = a[12] and b[12] and (ka * kb < KBIG) and (gL < KBIG) and (gQ < KBIG)
    return (c, L, Q, Cs[0], Cs[1], Cs[2], Cs[3], Cs[4], e, gL // KSC + 1, gQ // KSC + 1, gC // KSC + 1, ok2 and (gC < KBIG))



def pc3add(z, w):
    return (p3add(z[0], w[0]), p3add(z[1], w[1]))


def pc3sub(z, w):
    return (p3sub(z[0], w[0]), p3sub(z[1], w[1]))


def pc3mul(h, hs, qs, cs, z, w):
    return (p3sub(p3mul(h, hs, qs, cs, z[0], w[0]), p3mul(h, hs, qs, cs, z[1], w[1])),
            p3add(p3mul(h, hs, qs, cs, z[0], w[1]), p3mul(h, hs, qs, cs, z[1], w[0])))


def pc3eval_nodes(nodes, roots, h, hs, qs, cs, env):
    memo = {}
    for r0 in roots:
        st = [(r0, False)]
        while st:
            j, done = st.pop()
            if j in memo:
                continue
            t = nodes[j]
            if t[0] == 'var':
                memo[j] = env(t[1])
                continue
            if t[0] == 'cst':
                memo[j] = (p3const(t[1]), p3const(t[2]))
                continue
            kids = t[1:]
            if not done:
                st.append((j, True))
                st.extend((c, False) for c in kids if c not in memo)
                continue
            if t[0] == 'add':
                v = pc3add(memo[kids[0]], memo[kids[1]])
            elif t[0] == 'sub':
                v = pc3sub(memo[kids[0]], memo[kids[1]])
            elif t[0] == 'mul':
                v = pc3mul(h, hs, qs, cs, memo[kids[0]], memo[kids[1]])
            elif t[0] == 'neg':
                a = memo[kids[0]]
                v = (p3neg(a[0]), p3neg(a[1]))
            elif t[0] == 'conj':
                a = memo[kids[0]]
                v = (a[0], p3neg(a[1]))
            else:
                raise ValueError(t[0])
            memo[j] = v
    return {r: memo[r] for r in roots}



def pk(W, P, i):
    return ((P >> (W * i)) % (1 << W)) - (1 << (W - 1))


def ycs(n, W, P, off, a, c):
    if a < n:
        return pk(W, P, off + n * a + c) if c < n else -pk(W, P, off + n * n + n * a + (c - n))
    return pk(W, P, off + n * n + n * (a - n) + c) if c < n else pk(W, P, off + n * (a - n) + (c - n))


def dofpcs(k, n, W, P):
    D = {'k': k, 'n': n}
    D['pc'] = [pk(W, P, t) for t in range(k)]
    D['h'] = [pk(W, P, k + t) for t in range(k)]
    D['cR'] = [pk(W, P, 2 * k + j) for j in range(n)]
    D['cI'] = [pk(W, P, 2 * k + n + j) for j in range(n)]
    D['rR'] = [pk(W, P, 2 * k + 2 * n + j) for j in range(n)]
    D['rI'] = [pk(W, P, 2 * k + 3 * n + j) for j in range(n)]
    D['V'] = [[pk(W, P, 2 * k + 4 * n + k * a + t) for t in range(k)] for a in range(2 * n)]
    off = 2 * k + 4 * n + k * (2 * n)
    D['Y'] = [[ycs(n, W, P, off, a, c) for c in range(2 * n)] for a in range(2 * n)]
    D['Y1'] = [[[ycs(n, W, P, off + 2 * n * n + 2 * n * n * t, a, c) for c in range(2 * n)] for a in range(2 * n)] for t in range(k)]
    return D


def ceil_div(a, b):
    return -((-a) // b)


def hsum(h):
    return sum(ceil_div(x, SC) + 1 for x in h)


def qsum(h):
    tot = 0
    for t in range(len(h)):
        for s in range(t + 1):
            tot += ceil_div(h[s] * h[t], SC * SC) + 1
    return tot


def csum(h):
    return ceil_div(sum(h) * qsum(h), SC)


def scalars(D):
    h = [toNat(x) for x in D['h']]
    return h, toNat(hsum(D['h'])), toNat(qsum(D['h'])), toNat(csum(D['h']))


def penvC3(D, t):
    k, n = D['k'], D['n']
    if t < k:
        l = [SC if s == t else 0 for s in range(5)]
        return (p3aff(D['pc'][t], *l), p3const(0))
    if t < k + n:
        j = t - k
        return (p3aff(D['cR'][j], *D['V'][j][:5]), p3aff(D['cI'][j], *D['V'][n + j][:5]))
    return (p3const(0), p3const(0))


def pYF3(D, rows, a):
    h, hs, qs, cs = scalars(D)
    n = D['n']
    acc = p3const(0)
    for c in range(2 * n):
        fr = rows[c][0] if c < n else rows[c - n][1]
        y = p3aff(D['Y'][a][c], *[D['Y1'][t][a][c] for t in range(5)])
        acc = p3add(acc, p3mul(h, hs, qs, cs, y, fr))
    return acc
