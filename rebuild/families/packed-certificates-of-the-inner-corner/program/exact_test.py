"""exact_test.py: the test of the Lean checker for a certificate (KDataT.kcheckT), computed with the same whole numbers.

A number T = (c, l, Q, e) stands for  c/S + sum l_t/S q_t + sum Q_st/S q_s q_t + rest,  |rest| <= e/S,  S = 2^80, for parameters |q_t| <= h_t/S.
Centre, linear and quadratic part are rounded down; every rounding, all cubic and quartic terms and all products with a rest go into e, rounded up.
Complex numbers are pairs of such numbers. A certificate D has the fields k, n, F (rows as trees), pc, h (parameters: middle and half width), cR, cI
(root at the middle), V (its first derivatives), rR, rI (radii), Y and Y1 (approximate inverse, depending linearly on the parameters).
Row a passes if  mag(YF_a) S + sum_b mag(M_ab) r_b < r_a S,  where YF = Y F(centre) and M = 1 - Y slopes(tube). parts() returns the two mags."""
SC = 2 ** 80


def cdiv(a, b):
    return -((-a) // b)


def pairs(k):
    return [(s, t) for s in range(k) for t in range(s, k)]


def tconst(x, k):
    return (x, [0] * k, {p: 0 for p in pairs(k)}, 0)


def linmag(T, h):
    return cdiv(sum(abs(lt) * ht for lt, ht in zip(T[1], h)), SC)


def quadmag(T, h):
    return cdiv(sum(abs(q) * h[s] * h[t] for (s, t), q in T[2].items()), SC * SC)


def mag(T, h):
    return abs(T[0]) + linmag(T, h) + quadmag(T, h) + T[3]


def tadd(a, b):
    return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], {p: a[2][p] + b[2][p] for p in a[2]}, a[3] + b[3])


def tneg(a):
    return (-a[0], [-x for x in a[1]], {p: -v for p, v in a[2].items()}, a[3])


def tsub(a, b):
    return tadd(a, tneg(b))


class Ctx:
    def __init__(self, k, h):
        self.k = k
        self.h = h
        self.P = pairs(k)
        self.hsum = sum(cdiv(ht, SC) + 1 for ht in h)                       # bound of sum_t |q_t| (scaled) + slack
        self.qsum = sum(cdiv(h[s] * h[t], SC * SC) + 1 for (s, t) in self.P)  # bound of sum |q_s q_t|


def tmul(a, b, X):
    k, h = X.k, X.h
    c = (a[0] * b[0]) // SC
    l = [(a[0] * b[1][t] + b[0] * a[1][t]) // SC for t in range(k)]
    Q = {}
    for (s, t) in X.P:
        ll = a[1][s] * b[1][t] + (a[1][t] * b[1][s] if s != t else 0)
        Q[(s, t)] = (a[0] * b[2][(s, t)] + b[0] * a[2][(s, t)] + ll) // SC
    la, lb = linmag(a, h), linmag(b, h)
    qa, qb = quadmag(a, h), quadmag(b, h)
    ea, eb = a[3], b[3]
    # all terms not captured exactly: |a.c| eb + |b.c| ea + (la + qa + ea)(lb + qb + eb) - la lb   (la lb is in Q exactly)
    rest = abs(a[0]) * eb + abs(b[0]) * ea + (la + qa + ea) * (lb + qb + eb) - la * lb
    e = cdiv(rest, SC) + 1 + X.hsum + X.qsum
    return (c, l, Q, e)


def cmul(z, w, X):
    return (tsub(tmul(z[0], w[0], X), tmul(z[1], w[1], X)), tadd(tmul(z[0], w[1], X), tmul(z[1], w[0], X)))


def ceval(e, env, X, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    k = X.k
    if t == 'cst':
        r = (tconst(e[1], k), tconst(e[2], k))
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tadd(a[0], b[0]), tadd(a[1], b[1]))
    elif t == 'sub':
        a = ceval(e[1], env, X, memo)
        b = ceval(e[2], env, X, memo)
        r = (tsub(a[0], b[0]), tsub(a[1], b[1]))
    elif t == 'mul':
        r = cmul(ceval(e[1], env, X, memo), ceval(e[2], env, X, memo), X)
    elif t == 'neg':
        a = ceval(e[1], env, X, memo)
        r = (tneg(a[0]), tneg(a[1]))
    elif t == 'conj':
        a = ceval(e[1], env, X, memo)
        r = (a[0], tneg(a[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)
    return r


def parts(D, slopes):
    k, n = D['k'], D['n']
    N = k + n
    X = Ctx(k, D['h'])
    P = X.P
    W = D.get('W')

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((D['pc'][t], lin, {p: 0 for p in P}, 0), tconst(0, k))

    def unk(j, withr):
        Qr = dict(W[j]) if W else {p: 0 for p in P}
        Qi = dict(W[n + j]) if W else {p: 0 for p in P}
        return ((D['cR'][j], list(D['V'][j][:k]), Qr, D['rR'][j] if withr else 0),
                (D['cI'][j], list(D['V'][n + j][:k]), Qi, D['rI'][j] if withr else 0))

    def envC(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, False)
        return (tconst(0, k), tconst(0, k))

    def envX(t):
        if t < k:
            return par(t)
        if t < N:
            return unk(t - k, True)
        return (tconst(0, k), tconst(0, k))

    def envS(t):
        return envX(t) if t < N else envX(t - N)
    memoC = {}
    Rc = [ceval(D['F'][i], envC, X, memoC) for i in range(n)]
    memoS = {}
    Sc = [[ceval(slopes[i][j], envS, X, memoS) for j in range(n)] for i in range(n)]

    def frv(a):
        return Rc[a][0] if a < n else Rc[a - n][1]

    def srv(a, b):
        if a < n:
            return Sc[a][b][0] if b < n else tneg(Sc[a][b - n][1])
        return Sc[a - n][b][1] if b < n else Sc[a - n][b - n][0]
    m2 = 2 * n
    S = [[srv(c, b) for b in range(m2)] for c in range(m2)]
    Fr = [frv(c) for c in range(m2)]

    def yt(a, c):
        return (D['Y'][a][c], [D['Y1'][t][a][c] for t in range(k)], {p: 0 for p in P}, 0)
    YFm, Mm = [], []
    for a in range(m2):
        acc = tconst(0, k)
        for c in range(m2):
            acc = tadd(acc, tmul(yt(a, c), Fr[c], X))
        YFm.append(mag(acc, X.h))
        row = []
        for b in range(m2):
            s = tconst(0, k)
            for c in range(m2):
                s = tadd(s, tmul(yt(a, c), S[c][b], X))
            m_ = tsub(tconst(SC if a == b else 0, k), s)
            row.append(mag(m_, X.h))
        Mm.append(row)
    return YFm, Mm
