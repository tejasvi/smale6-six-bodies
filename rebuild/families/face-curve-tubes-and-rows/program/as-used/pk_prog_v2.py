# tubes pk_prog_v2.py (= v1 + the shift of the cluster variable X1 = vc(sig) + v'): the pair program of a SHEARED one-lift program, instruction by instruction as the Lean definitions compute it.
#   shr(rc, uc, vc, prog) = FCF.ShrV1.shr : prefix (registers 0 .. 3 = sig, a, b, v'; then rc(sig), uc(sig), vc(sig) by Horner), then every instruction of prog moved by the prefix length;
#     'v' 1 -> rc(sig) + a, 'v' 2 -> uc(sig) + b, 'v' 4 -> vc(sig) + v'.   coefficients (n, m, e) = (n + m i) / 2^e, low to high
#   dbl(prog)         = FCF.dbl (certificates, FCF/DblV1.lean): registers become pairs a + b v in C[v] / (v^2 - S1 v + S2)
#   outs(prog, out)   = the 11 outputs in the order of a2fc_k2auto_v1.py: row 0 (scalar), rows 1 .. 5 as pairs
# Tuples as in the exact twin (mixcore_twin_v4): ('v', i) ('c', kr, ki) ('a', a, b) ('s', a, b) ('m', a, b) ('n', a) ('k', a, kr, ki) ('p', a, m) ('d', kr, ki, e).
from fractions import Fraction as F


def horn(c, P):
    if not c:
        return P + [('c', 0, 0)], len(P)
    (n, m, e), t = c[0], c[1:]
    P, r = horn(t, P)
    L = len(P)
    return P + [('d', n, m, e), ('m', r, 0), ('a', L + 1, L)], L + 2


def shr(rc, uc, vc, prog):
    c3 = lambda c: [(int(x[0]), 0, int(x[1])) if len(x) == 2 else (int(x[0]), int(x[1]), int(x[2])) for x in c]  # noqa: E731
    P, iR = horn(c3(rc), [('v', 0), ('v', 1), ('v', 2), ('v', 4)])
    P, iU = horn(c3(uc), P)
    P, iV = horn(c3(vc), P)
    n0 = len(P)
    q = []
    for t in prog:
        o = t[0]
        if o == 'v':
            q.append({1: ('a', iR, 1), 2: ('a', iU, 2), 4: ('a', iV, 3)}.get(t[1], ('v', t[1])))
        elif o in ('c', 'd'):
            q.append(tuple(t))
        elif o in ('a', 's', 'm'):
            q.append((o, t[1] + n0, t[2] + n0))
        else:
            q.append((o, t[1] + n0) + tuple(t[2:]))
    return P + q, n0


def dAdd(P, x, y):
    n = len(P)
    if x[1] is None and y[1] is None:
        return P + [('a', x[0], y[0])], (n, None)
    if y[1] is None:
        return P + [('a', x[0], y[0])], (n, x[1])
    if x[1] is None:
        return P + [('a', x[0], y[0])], (n, y[1])
    return P + [('a', x[0], y[0]), ('a', x[1], y[1])], (n, n + 1)


def dSub(P, x, y):
    n = len(P)
    if x[1] is None and y[1] is None:
        return P + [('s', x[0], y[0])], (n, None)
    if y[1] is None:
        return P + [('s', x[0], y[0])], (n, x[1])
    if x[1] is None:
        return P + [('s', x[0], y[0]), ('n', y[1])], (n, n + 1)
    return P + [('s', x[0], y[0]), ('s', x[1], y[1])], (n, n + 1)


def dMul(P, x, y):
    n = len(P)
    if x[1] is None and y[1] is None:
        return P + [('m', x[0], y[0])], (n, None)
    if y[1] is None:
        return P + [('m', x[0], y[0]), ('m', x[1], y[0])], (n, n + 1)
    if x[1] is None:
        return P + [('m', x[0], y[0]), ('m', x[0], y[1])], (n, n + 1)
    a, b, c, d = x[0], x[1], y[0], y[1]
    return P + [('m', a, c), ('m', b, d), ('m', n + 1, 1), ('s', n, n + 2), ('m', a, d), ('m', b, c), ('a', n + 4, n + 5), ('m', n + 1, 0), ('a', n + 6, n + 7)], (n + 3, n + 8)


def dMap1(P, f, x):
    n = len(P)
    if x[1] is None:
        return P + [f(x[0])], (n, None)
    return P + [f(x[0]), f(x[1])], (n, n + 1)


def dPow(P, x, m):
    if x[1] is None:
        return P + [('p', x[0], m)], (len(P), None)
    r = (P, x)
    for _ in range(m - 1):
        r = dMul(r[0], r[1], x)
    return r


def dVar(P, i):
    n = len(P)
    if i < 3:
        return P + [('v', i)], (n, None)
    if i == 3:
        return P + [('v', 5)], (n, None)
    if i == 4:
        return P + [('c', 0, 0), ('c', 1, 0)], (n, n + 1)
    if i < 9:
        return P + [('v', 2 * i - 4), ('v', 2 * i - 3)], (n, n + 1)
    return P + [('c', 0, 0)], (n, None)


def dbl(prog):
    P, M = [('v', 3), ('v', 4)], []
    for t in prog:
        o = t[0]
        if o == 'v':
            P, r = dVar(P, t[1])
        elif o in ('c', 'd'):
            P, r = P + [tuple(t)], (len(P), None)
        elif o == 'a':
            P, r = dAdd(P, M[t[1]], M[t[2]])
        elif o == 's':
            P, r = dSub(P, M[t[1]], M[t[2]])
        elif o == 'm':
            P, r = dMul(P, M[t[1]], M[t[2]])
        elif o == 'n':
            P, r = dMap1(P, lambda i: ('n', i), M[t[1]])
        elif o == 'k':
            P, r = dMap1(P, lambda i: ('k', i, t[2], t[3]), M[t[1]])
        elif o == 'p':
            P, r = dPow(P, M[t[1]], t[2])
        else:
            raise ValueError(o)
        M.append(r)
    return P, M


def outs(M, out):
    o2 = []
    for o in out:
        a, b = M[o]
        o2 += [a] if b is None else [a, b]
    return o2


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ev(ins, env):
    """exact values (Gaussian rationals)"""
    V = []
    for t in ins:
        o = t[0]
        if o == 'v':
            r = env[t[1]]
        elif o == 'c':
            r = (F(t[1]), F(t[2]))
        elif o == 'd':
            r = (F(t[1], 2 ** t[3]), F(t[2], 2 ** t[3]))
        elif o == 'a':
            r = (V[t[1]][0] + V[t[2]][0], V[t[1]][1] + V[t[2]][1])
        elif o == 's':
            r = (V[t[1]][0] - V[t[2]][0], V[t[1]][1] - V[t[2]][1])
        elif o == 'm':
            r = cmul(V[t[1]], V[t[2]])
        elif o == 'n':
            r = (-V[t[1]][0], -V[t[1]][1])
        elif o == 'k':
            r = cmul(V[t[1]], (F(t[2]), F(t[3])))
        elif o == 'p':
            r = (F(1), F(0))
            for _ in range(t[2]):
                r = cmul(r, V[t[1]])
        else:
            raise ValueError(o)
        V.append(r)
    return V


def cost(ins, k=3, nu=11):
    """number of complex products of the check at the slope kit: values + slopes (only the unknowns a register depends on)"""
    dep, c = [], 0
    for t in ins:
        o = t[0]
        if o == 'v':
            d = frozenset([t[1] - k]) if t[1] >= k else frozenset()
        elif o in ('c', 'd'):
            d = frozenset()
        elif o in ('a', 's'):
            d = dep[t[1]] | dep[t[2]]
        elif o == 'm':
            d = dep[t[1]] | dep[t[2]]
            c += 1 + len(dep[t[1]]) + len(dep[t[2]])
        elif o in ('n', 'k'):
            d = dep[t[1]]
        else:
            d = dep[t[1]]
            c += t[2] - 1 + len(d)
        dep.append(d)
    return c


def polv(c, x):
    """value of a dyadic polynomial (n, m, e) at a float"""
    return sum(complex(t[0], t[1]) / 2.0 ** t[2] * x ** i for i, t in enumerate(c))


if __name__ == '__main__':
    import json
    import random
    import sys
    A = './certificates'
    ch, shf = sys.argv[1:3]
    J = json.load(open('%s/data/foldcore/prog/prog_mix1_fold1%s_K1_struct_v2.json' % (A, ch)))
    J2 = json.load(open('%s/data/foldcore/prog2/prog_mix1_fold1%s_K2auto_x1.json' % (A, ch)))
    sh = json.load(open(shf))
    rc, uc, vc = sh['rc'], sh['uc'], [(700000, -300000, 20), (12345, 777, 20), (-4321, 99, 18)]
    PS, n0 = shr(rc, uc, vc, [tuple(x) for x in J['ins']])
    PD, M = dbl(PS)
    OD = outs(M, [o + n0 for o in J['out']])
    PA = [tuple(x) for x in J2['ins']]
    print('sheared + shifted %d (prefix %d); dbl %d ins, products %d; outputs %d' % (len(PS), n0, len(PD), cost(PD), len(OD)))
    rnd = random.Random(11)
    q = lambda: F(rnd.randint(-9, 9), rnd.randint(1, 5))  # noqa: E731
    cq = lambda c, x: (sum(F(t[0], 2 ** t[-1]) * x ** i for i, t in enumerate(c)), sum(F(t[1] if len(t) > 2 else 0, 2 ** t[-1]) * x ** i for i, t in enumerate(c)))  # noqa: E731
    good = 0
    add = lambda a, b, s=1: (a[0] + s * b[0], a[1] + s * b[1])  # noqa: E731
    for _ in range(3):
        s, a, b = q(), q(), q()
        # random pair in the shifted frame: roots v1, v2 of v'^2 = S1 v' - S2 are not needed: compare the values at the true unknowns through the ring identity c0 + c1 v
        S1, S2, X0, *c = [(q(), q()) for _ in range(11)]
        v0 = cq(vc, s)
        W1 = add(S1, add(v0, v0))
        W2 = add(add(S2, cmul(v0, S1)), cmul(v0, v0))
        cc = []
        for j in range(4):
            cc += [add(c[2 * j], cmul(c[2 * j + 1], v0), -1), c[2 * j + 1]]
        V = ev(PD, [(s, F(0)), (a, F(0)), (b, F(0)), S1, S2, X0] + c)
        W = ev(PA, [(s, F(0)), add(cq(rc, s), (a, F(0))), add(cq(uc, s), (b, F(0))), W1, W2, X0] + cc)
        d = [V[o] for o in OD]
        e = [W[o] for o in J2['out']]
        ok = d[0] == e[0]
        for i in range(5):
            # c0' + c1' v' = c0 + c1 (v0 + v')  =>  c1' = c1, c0' = c0 + c1 v0
            ok = ok and d[2 * i + 2] == e[2 * i + 2] and d[2 * i + 1] == add(e[2 * i + 1], cmul(e[2 * i + 2], v0))
        good += ok
    print('dbl(shr) = k2auto in the shifted frame, all rows, exact, random points: %d of 3' % good)
