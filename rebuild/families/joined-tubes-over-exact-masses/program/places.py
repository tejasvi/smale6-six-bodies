"""Exact numbers of the files of joined tubes.

A tube is a polynomial map: ten unknowns as polynomials in three mass parameters u0, u1, u2 and one inner variable, all
coefficients packed into long integers.  At one exact rational mass X the files need the coefficients of that map as whole
numbers at the scale 2^100: this is `at_mass`.  A disc is one certified solution of the ten equations at the exact mass X:
its centre at the scale 2^120, ten radii and an approximate inverse of the matrix of derivatives: this is `disc`.
Only whole numbers are used, so every machine gives the same digits."""
import ast, re
from fractions import Fraction as Fr
from math import isqrt, lcm

S = 64                 # scale of the parameter polynomials of a tube
P100 = 1 << 100
SC = 1 << 120


# ---- how numbers are written ----
def num(x): return '(%d)' % x if x < 0 else str(x)
def lst(l): return '[' + ', '.join(num(x) for x in l) + ']'
def pairs(l): return '[' + ', '.join('(%d, %d)' % tuple(a) for a in l) + ']'
def rdiv(a, b): return (2 * a + b) // (2 * b)


def masses(p):
    """the three masses of the place p = (M, e, m1): m1, m1 / (1 - e - M)^2, m1 / M^2"""
    M, e, m = p; return [m, m / (1 - e - M) ** 2, m / M ** 2]


# ---- a tube over one mass ----
def field(text, name):
    m = re.search(r'def %s : .*? := (.*?)\n\n' % name, text, re.S)
    if not m: raise KeyError(name)
    return ast.literal_eval(m.group(1).strip())


class Tube:
    """wd = width of a packed coefficient, ts = exponents (e0, e1, e2) of the packed polynomials in their order,
    pcs = the three masses as polynomials of the parameters, par and cen = the packed polynomials of the ten unknowns"""
    def __init__(s, text):
        s.wd = field(text, 'wd'); s.ts = field(text, 'ts6'); s.pcs = field(text, 'pcs'); s.par = field(text, 'parSt'); s.cen = field(text, 'cenSt')


def poly(cs, u): return sum((Fr(c) * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t, c in cs), Fr(0))


def parameters(T, X):
    """the exact parameters u of the mass X: one mass is linear in u0 alone, the two others are f(u0) + linear in u1, u2"""
    sc = Fr(2) ** S
    al = [b for b in range(3) if all(t in ((0, 0, 0), (1, 0, 0)) for t, _ in T.pcs[b]) and any(t == (1, 0, 0) and c for t, c in T.pcs[b])]
    for b in al:
        c = dict(T.pcs[b]); u0 = (X[b] * sc - c.get((0, 0, 0), 0)) / c[(1, 0, 0)]
        o = [i for i in range(3) if i != b]; M = []; r = []; good = True
        for i in o:
            c = dict(T.pcs[i])
            if any(t[1] + t[2] > 0 and t not in ((0, 1, 0), (0, 0, 1)) for t in c): good = False
            r.append(X[i] * sc - sum((Fr(v) * u0 ** t[0] for t, v in c.items() if t[1] + t[2] == 0), Fr(0)))
            M.append([Fr(c.get((0, 1, 0), 0)), Fr(c.get((0, 0, 1), 0))])
        det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
        if not good or det == 0: continue
        u = [u0, (r[0] * M[1][1] - M[0][1] * r[1]) / det, (M[0][0] * r[1] - r[0] * M[1][0]) / det]
        if all(poly(T.pcs[i], u) == X[i] * sc for i in range(3)): return u
    raise ValueError('parameter polynomials of an unknown shape')


def at_mass(T, X):
    """the text of the record of the tube at the mass X"""
    u = parameters(T, X); d = lcm(*[v.denominator for v in u]); k = [int(v * d) for v in u]
    dg = max(max(sum(t) for t in T.ts), max(sum(t) for cs in T.pcs for t, _ in cs))
    P = [[x ** e for e in range(dg + 1)] for x in k]; Dp = [d ** e for e in range(dg + 1)]
    ms = [P[0][t[0]] * P[1][t[1]] * P[2][t[2]] * Dp[dg - sum(t)] for t in T.ts]; D = 2 ** S * d ** dg
    wd, mask = T.wd, (1 << T.wd) - 1

    def ev(c):
        r = 0
        for m in ms:
            f = c & mask; c >>= wd
            if f: r += (-(f // 2) if f % 2 else f // 2) * m
        return r

    def cf(p): return tuple(rdiv(ev(x) * P100, D) for x in p)

    def g(st, i): return st[i] if len(st) > i else (0, 0)
    b0 = [cf(g(T.par[j], 0)) for j in range(10)]; b1 = [cf(g(T.par[j], 1)) for j in range(10)]
    cen = [[cf(p) for p in T.cen[l]] for l in range(9)]
    return '%s, %s, %s, %d, %d, %s,\n  %s,\n  %s,\n  [%s]' % (num(k[0]), num(k[1]), num(k[2]), d, dg, lst(ms), pairs(b0), pairs(b1), ',\n   '.join(pairs(c) for c in cen))


# ---- one certified solution at an exact mass: Newton's method with whole numbers at the scale 2^W ----
W = 420
ONE = 1 << W
PAIRS = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 7), (1, 3, 8), (2, 3, 9)]
def cm(a, b): return ((a[0] * b[0] - a[1] * b[1]) >> W, (a[0] * b[1] + a[1] * b[0]) >> W)
def ca(*l): return (sum(a[0] for a in l), sum(a[1] for a in l))
def cs(a, b): return (a[0] - b[0], a[1] - b[1])
def ck(a, k): return (a[0] * k, a[1] * k)
def cinv(a): n = a[0] * a[0] + a[1] * a[1]; return ((a[0] << (2 * W)) // n, (-a[1] << (2 * W)) // n)


def rows(m, u):
    m0, m1, m2 = m; T0 = ca(cm(m0, cm(u[1], u[4])), cm(m1, cm(u[2], u[5])), cm(m2, cm(u[3], u[6])))

    def pr(a, b, p):
        q = ca((ONE, 0), cm(u[a], u[b])); return cs(cm(cm(u[p], cm(u[p], u[p])), cm(q, q)), (ONE, 0))
    return [ca(u[0], cm(m0, u[1]), cm(m1, u[2]), cm(m2, u[3]))] + [pr(*x) for x in PAIRS] + [
        cs(ca(cm(u[0], u[4]), cm(m1, cm(u[2], u[7])), cm(m2, cm(u[3], u[8]))), T0),
        cs(ca(cm(u[0], u[5]), cm(m0, cm(u[1], u[7])), cm(m2, cm(u[3], u[9]))), T0),
        cs(ca(cm(u[0], u[6]), cm(m0, cm(u[1], u[8])), cm(m1, cm(u[2], u[9]))), T0)]


def jac(m, u):
    m0, m1, m2 = m; Z = (0, 0); one = (ONE, 0); J = [[Z] * 10 for _ in range(10)]
    J[0][0] = one; J[0][1] = m0; J[0][2] = m1; J[0][3] = m2
    for k, (a, b, p) in enumerate(PAIRS, start=1):
        Q = ca(one, cm(u[a], u[b])); R = u[p]; R3 = cm(R, cm(R, R))
        J[k][p] = ck(cm(cm(R, R), cm(Q, Q)), 3); J[k][a] = ck(cm(R3, cm(Q, u[b])), 2); J[k][b] = ck(cm(R3, cm(Q, u[a])), 2)
    dT = [Z] * 10
    dT[1] = cm(m0, u[4]); dT[4] = cm(m0, u[1]); dT[2] = cm(m1, u[5]); dT[5] = cm(m1, u[2]); dT[3] = cm(m2, u[6]); dT[6] = cm(m2, u[3])

    def row(terms):
        g = [Z] * 10
        for c, a, b in terms: g[a] = ca(g[a], cm(c, u[b])); g[b] = ca(g[b], cm(c, u[a]))
        return [cs(g[j], dT[j]) for j in range(10)]
    J[7] = row([(one, 0, 4), (m1, 2, 7), (m2, 3, 8)]); J[8] = row([(one, 0, 5), (m0, 1, 7), (m2, 3, 9)]); J[9] = row([(one, 0, 6), (m0, 1, 8), (m1, 2, 9)])
    return J


def solve(J, B):
    """J * Y = B by elimination with the largest pivot (rows of pairs, scale 2^W)"""
    n = len(J); A = [list(J[i]) + list(B[i]) for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: A[i][c][0] ** 2 + A[i][c][1] ** 2); A[c], A[p] = A[p], A[c]; v = cinv(A[c][c]); A[c] = [cm(x, v) for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != (0, 0): f = A[i][c]; A[i] = [cs(x, cm(f, y)) for x, y in zip(A[i], A[c])]
    return [r[n:] for r in A]


def dyadic(x):
    v = Fr(x) * SC
    return (int(v), 0) if v.denominator == 1 else (round(v), 1)


def near(x): return (x + (1 << (W - 121))) >> (W - 120)   # scale 2^W to the nearest whole number at the scale 2^120


def disc(X, start, k):
    """the text of the disc: start = twenty numbers (real parts, imaginary parts of the ten unknowns) times 2^40, k = the radii are 2^-k of the unknowns"""
    m = [((x.numerator << W) // x.denominator, 0) for x in X]; u = [(start[j] << (W - 40), start[10 + j] << (W - 40)) for j in range(10)]
    for _ in range(40):
        du = [r[0] for r in solve(jac(m, u), [[f] for f in rows(m, u)])]; u = [cs(a, b) for a, b in zip(u, du)]
        if max(max(abs(d[0]), abs(d[1])) for d in du) < 1 << (W - 340): break
    else: raise ValueError('no solution near the start')
    E = [[(ONE, 0) if i == j else (0, 0) for j in range(10)] for i in range(10)]; Y = solve(jac(m, u), E)
    mc, me = zip(*[dyadic(x) for x in X])
    r = [max(1 << 24, (isqrt(z[0] ** 2 + z[1] ** 2) >> (W - 120)) >> k) for z in u]
    return '%s, %s, %s, %s, %s, [%s], [%s]' % (lst(mc), lst(me), lst([near(z[0]) for z in u]), lst([near(z[1]) for z in u]), lst(r),
                                               ', '.join(lst([near(z[0]) for z in q]) for q in Y), ', '.join(lst([near(z[1]) for z in q]) for q in Y))


# ---- a rough start of a disc: "k b x1 y1 x2 y2 x3 y3" : radii 2^-k, b = which cube roots, the unknowns 1, 2, 3 as x + i y ----
def rough(X, b, d):
    """twenty numbers times 2^40 from the unknowns 1, 2, 3: the first one by the linear equation, the six others as cube roots"""
    u = [-sum(float(x) * z for x, z in zip(X, d))] + list(d); w = complex(-.5, 3 ** .5 / 2)
    for (i, j, _), c in zip(PAIRS, b): u.append((1 / (1 + u[i] * u[j]) ** 2) ** (1 / 3) * w ** int(c))
    return [round(z.real * 2 ** 40) for z in u] + [round(z.imag * 2 ** 40) for z in u]


def disc_from(X, line):
    f = line.split(); d = [complex(float(f[2 + 2 * j]), float(f[3 + 2 * j])) for j in range(3)]
    return disc(X, rough(X, f[1], d), int(f[0]))
