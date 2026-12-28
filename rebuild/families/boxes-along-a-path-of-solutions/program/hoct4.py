"""The integer test of a box as Lean makes it."""
B = 1 << 512
B2 = 2 * B
ONE = 1 << 128
AMAX = 1 << 256
AMAX1 = AMAX + 1
KK = B * B + B * ONE
Boff = B * ONE
ONE2 = 1 << 256
BoffOne = Boff + ONE2

def nsub(a, b):
    return a - b if a >= b else 0

def flr(N):
    return N >> 128

def cel(N):
    return N + ONE - 1 >> 128

def cel2(N):
    return N + ONE2 - 1 >> 256

def absB(X):
    return X - B if B <= X else B - X

def absD(Z, O):
    return Z - O if O <= Z else O - Z

def nmax(x, y):
    return y if x <= y else x

def bprod(X, Y):
    return nsub(X * Y + KK, B * (X + Y))

def padd(X, Y):
    return nsub(X + Y, B)

def psub(X, Y):
    return nsub(X + B, Y)

def pneg(X):
    return nsub(B2, X)

def psm(m, X):
    return nsub(m * X + B, m * B)

def zw(f, xs, ys):
    return [f(x, y) for x, y in zip(xs, ys)]

def headN(d, l):
    return l[0] if l else d

def sufN(l):
    out = [0]
    for x in reversed(l):
        out.insert(0, x + out[0])
    return out

def dotN(us, vs):
    return sum((u * v for u, v in zip(us, vs)))

def maxAbsL(cs):
    m = 0
    for c in reversed(cs):
        m = nmax(absB(c), m)
    return m
CNT = {'mulU': 0, 'skip': 0}

def ctZero(k):
    return ([B] * (k + 1), 0, 0)

def ctPoison(k):
    return ([B] * (k + 1), 0, AMAX1)

def ctIsZ(x):
    return x[2] == 0 and x[1] == 0

def okC(x):
    return x[2] <= AMAX

def ctAdd(x, y):
    return (zw(padd, x[0], y[0]), x[1] + y[1], x[2] + y[2])

def ctSub(x, y):
    return (zw(psub, x[0], y[0]), x[1] + y[1], x[2] + y[2])

def ctNeg(x):
    return ([pneg(c) for c in x[0]], x[1], x[2])

def ctSm(m, x):
    return ([psm(m, c) for c in x[0]], m * x[1], m * x[2])

def hpL(k, h):
    out = []
    p = ONE
    for _ in range(k + 1):
        out.append(p)
        p = cel(p * h)
    return out

def magL(hp, cs):
    return [cel(absB(c) * p) for c, p in zip(cs, hp)]

def accS(c, Bs, acc):
    res = []
    for i, b in enumerate(Bs):
        if i >= len(acc):
            return res
        res.append(nsub(acc[i] + bprod(c, b), Boff))
    return res + acc[len(Bs):]

def mulLow(Bs, As, acc):
    out = []
    for c in As:
        acc1 = accS(c, Bs, acc)
        if not acc1:
            return out
        out.append(acc1[0])
        acc = acc1[1:]
    return out + acc

def hiT(us, vs):
    return dotN(us, list(reversed(sufN(vs)[1:])))

def ctMulU(k, hp, x, y, ux, uy):
    CNT['mulU'] += 1
    cs = [flr(z) for z in mulLow(y[0], x[0], [Boff] * (k + 1))]
    T = cel(hiT(ux, uy))
    rr = cel(sum(ux) * y[1] + sum(uy) * x[1] + x[1] * y[1])
    if x[2] <= AMAX and y[2] <= AMAX:
        return (cs, cel(sum(hp)) + T + rr, maxAbsL(cs))
    return ctPoison(k)

def ctMulZ(k, hp, x, y, ux):
    if ctIsZ(y):
        CNT['skip'] += 1
        return ctZero(k)
    return ctMulU(k, hp, x, y, ux, magL(hp, y[0]))

def ctMag(hp, x):
    return sum(magL(hp, x[0])) + x[1]

def zerosC(n, k):
    return [ctZero(k)] * n

def poisonH(n, m, q):
    return (ctPoison(m), ctPoison(q), [ctPoison(q)] * n)

def cstH(n, m, q, X):
    return (([X] + [B] * m, 0, absB(X)), ([X] + [B] * q, 0, absB(X)), zerosC(n, q))

def mulH(m, q, hpm, hpq, a, b):
    ua = magL(hpq, a[1][0])
    ub = magL(hpq, b[1][0])
    return (ctMulU(m, hpm, a[0], b[0], magL(hpm, a[0][0]), magL(hpm, b[0][0])), ctMulU(q, hpq, a[1], b[1], ua, ub), [ctAdd(ctMulZ(q, hpq, a[1], sb, ua), ctMulZ(q, hpq, b[1], sa, ub)) for sb, sa in zip(b[2], a[2])])

def runH(n, m, q, hpm, hpq, ins, ops):
    env = []
    PH = poisonH(n, m, q)

    def g(k):
        return env[k] if 0 <= k < len(env) else PH
    for op in ops:
        t = op[0]
        if t == 'var':
            st = ins[op[1]] if op[1] < len(ins) else PH
        elif t == 'cst':
            st = cstH(n, m, q, B + op[1])
        elif t == 'add':
            a, b = (g(op[1]), g(op[2]))
            st = (ctAdd(a[0], b[0]), ctAdd(a[1], b[1]), [ctAdd(x, y) for x, y in zip(a[2], b[2])])
        elif t == 'sub':
            a, b = (g(op[1]), g(op[2]))
            st = (ctSub(a[0], b[0]), ctSub(a[1], b[1]), [ctSub(x, y) for x, y in zip(a[2], b[2])])
        elif t == 'mul':
            st = mulH(m, q, hpm, hpq, g(op[1]), g(op[2]))
        elif t == 'neg':
            a = g(op[1])
            st = (ctNeg(a[0]), ctNeg(a[1]), [ctNeg(x) for x in a[2]])
        elif t == 'smul':
            k = op[1]
            a = g(op[2])
            st = (ctSm(k, a[0]), ctSm(k, a[1]), [ctSm(k, x) for x in a[2]])
        env.insert(0, st)
    return env

def unitC(n, q, l):
    return [([B + ONE] + [B] * q, 0, ONE) if j == l else ctZero(q) for j in range(n)]

def xH(n, m, q, hpm, l, Pl, rl):
    return ((list(Pl), 0, maxAbsL(Pl)), (list(Pl[:q + 1]), rl + sum(magL(hpm, Pl)[q + 1:]), maxAbsL(Pl[:q + 1])), unitC(n, q, l))

def cH(n, m, q, cc):
    a = nmax(absB(cc), ONE)
    return (([cc, B + ONE] + [B] * (m - 1), 0, a), ([cc, B + ONE] + [B] * (q - 1), 0, a), zerosC(n, q))

def mkInsH(n, m, q, hpm, P, r, cc):
    return [xH(n, m, q, hpm, l, P[l], r[l] if l < len(r) else 0) for l in range(len(P))] + [cH(n, m, q, cc)]

def maStep(hp, y, s, st):
    if ctIsZ(s):
        return st
    uy = magL(hp, y)
    return (mulLow(s[0], y, st[0]), st[1] + hiT(uy, magL(hp, s[0])), st[2] + sum(uy) * s[1])

def maF(hp, ss, st, ys):
    for j, y in enumerate(ys):
        st = maStep(hp, y, ss[j] if j < len(ss) else ctPoison(0), st)
    return st

def mBound(hp, dl, st):
    acc = st[0]
    return absD(headN(Boff, acc), BoffOne if dl else Boff) + sum((cel(absD(z, Boff) * p) for z, p in zip(acc[1:], hp[1:]))) + st[1] + st[2]

def kRad(n, m, q, ops, outs, P, r, cc, h, Ys, want_env=False):
    hpm, hpq = (hpL(m, h), hpL(q, h))
    env = runH(n, m, q, hpm, hpq, mkInsH(n, m, q, hpm, P, r, cc), ops)
    PH = poisonH(n, m, q)
    Fs = [env[k] if 0 <= k < len(env) else PH for k in outs]
    gs = [ctMag(hpm, s[0]) for s in Fs]
    cols = [[row[l] if l < len(row) else ctPoison(0) for row in [s[2] for s in Fs]] for l in range(n)]
    K = []
    for i, ys in enumerate(Ys):
        yg = sum((sum(magL(hpq, y)) * (gs[j] if j < len(gs) else 0) for j, y in enumerate(ys)))
        acc = 0
        for l, col in enumerate(cols):
            st = maF(hpq, col, ([Boff] * (q + 1), 0, 0), ys)
            acc += cel2(mBound(hpq, i == l, st) * (r[l] if l < len(r) else 0))
        K.append(cel(yg) + acc)
    okh = all((okC(s[0]) and all((okC(x) for x in s[2])) for s in Fs))
    return (K, okh, env) if want_env else (K, okh)

def chkHO(n, m, q, ops, outs, P, r, cc, h, Ys):
    lens = len(outs) == n and len(P) == n and (len(r) == n) and (len(Ys) == n) and all((len(p) == m + 1 for p in P)) and (1 <= q <= m) and all((len(ys) == n and all((len(y) == q + 1 for y in ys)) for ys in Ys))
    K, okh = kRad(n, m, q, ops, outs, P, r, cc, h, Ys)
    return (lens and okh and (len(K) == len(r)) and all((k < ri for k, ri in zip(K, r))), K)
