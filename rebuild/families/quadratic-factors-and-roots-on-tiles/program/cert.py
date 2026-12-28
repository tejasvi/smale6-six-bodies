"""cert.py: one certificate over a box in three real numbers, in exact integers: approximate solution and inverse as polynomials (core.newton), radii, and the same test as the Lean definition MixTMS.checkE; then the rectangles that are read off.
Two programs of equations are used. PAIR (Lean: CollQ.RowsQV1): the quartic divided by y^2 - q1 y - q0, u = m + d y; the two unknowns are q0, q1 and the two rows are the remainder. ROOT (Lean: DblQS.RowsR1V1): the quartic itself at u = m + d y, unknown y.
Parameters: rho2, rho3, s of the box, and m = (mr, mi), d as fixed numbers. All numbers are integers in units of 2^-64; the polynomials have degree 5 (solution), 2 (inverse), 9 (test of the solution), 5 (test of the slopes)."""
from math import isqrt
import tm as T, core as C
try:
    import fastint; fastint.install(T)
except ImportError: pass
ONE = 1 << 64; OFF = 1 << 100; CD, YD, GR, GM = 5, 2, 9, 5; KITS = [T.mk_kit(g, 64, 160) for g in range(10)]
def program(s): return [tuple(x if i == 0 else int(x) for i, x in enumerate(w.split())) for w in s.split(',')]
PAIR = program('v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,p 2 3,k 8 0 1,c 1 0,a 10 9,s 10 9,m 0 12,k 4 0 1,a 3 14,p 13 2,m 11 13,k 17 2 0,p 11 2,m 0 16,p 1 3,p 12 2,m 21 22,a 19 20,a 24 23,m 0 18,m 0 19,k 15 2 0,m 7 5,a 28 29,p 15 2,m 29 15,p 5 2,m 6 33,a 31 32,s 35 34,m 25 30,m 18 36,p 30 2,m 18 39,m 16 36,m 41 30,k 42 2 0,p 30 3,m 16 44,a 26 37,s 46 38,a 47 40,s 48 43,a 49 45,m 25 36,m 38 30,p 36 2,m 16 53,m 41 39,s 27 51,s 56 52,a 57 54,s 58 55,m 5 50,m 15 50,a 59 61'), [62, 60]
ROOT = program('v 0,v 1,v 2,v 3,v 4,v 5,v 6,p 2 3,k 7 0 1,c 1 0,a 9 8,s 9 8,m 0 11,k 4 0 1,a 3 13,m 5 6,a 14 15,p 12 2,m 10 12,k 18 2 0,p 10 2,m 0 17,p 1 3,p 11 2,m 22 23,a 20 21,a 25 24,m 0 19,m 0 20,m 17 16,a 29 19,m 30 16,a 31 26,m 32 16,a 33 27,m 34 16,a 35 28'), [36]


def mag(K, z): return T.mag1(K, z[0]), T.mag1(K, z[1])
def images(prog, out, pc, h, X, Y, n):
    """bounds for |Y f(X)|, first the real, then the imaginary parts; X, Y are given in the degree GR"""
    K = KITS[GR]; O = C.rops(K); V = C.tvalues(O, C.parEnv(K, pc, h) + X, prog); F = [V[o] for o in out]; m = [mag(K, C.yfT(O, Y, F, n, a)) for a in range(n)]
    return [x[0] for x in m] + [x[1] for x in m]
def slopes(prog, out, pc, h, X, Y, r, n):
    """bounds for the entries of 1 - Y f'(X + r), as a real matrix of twice the size, and the surroundings of X; X, Y in the degree GM"""
    K = KITS[GM]; O = C.rops(K); env = C.parEnv(K, pc, h) + [T.caddErr(x, r[j], r[n + j]) for j, x in enumerate(X)]; st = C.tslopes(O, 6, n, env, prog); S = [st[o][1] for o in out]
    M = [[mag(K, C.mT(O, Y, S, n, a, b)) for b in range(n)] for a in range(n)]
    return [[M[a % n][b % n][(a < n) != (b < n)] for b in range(2 * n)] for a in range(2 * n)], env
def test(A, B, r):
    L = [(a * ONE + sum(b * x for b, x in zip(row, r)), y * ONE) for a, row, y in zip(A, B, r)]
    return all(y > 0 for y in r) and all(a < b for a, b in L), max(a / b for a, b in L)


def certificate(rows, pc, h, x0, y0):
    """centre and half widths of the box and of m, d; start x0 and start inverse y0 -> polynomials X, Y, radii, largest quotient of the test, surroundings of X"""
    prog, out = rows; n = len(out); X, Y = C.newton(KITS, 6, n, CD, YD, pc, h, x0, y0, prog, out)
    XS = [T.csan(KITS[CD], x) for x in X]; YS = [[T.csan(KITS[YD], y) for y in w] for w in Y]; to = lambda k, g, Z: [T.ccast(KITS[k], KITS[g], z) for z in Z]
    A = images(prog, out, pc, h, to(CD, GR, XS), [to(YD, GR, w) for w in YS], n); XM, YM = to(CD, GM, XS), [to(YD, GM, w) for w in YS]
    r = [max(1, 3 * a) for a in A]; B, _ = slopes(prog, out, pc, h, XM, YM, r, n); ok, q = test(A, B, r); rounds = 0
    while not ok:
        if q >= 8 and not rounds or rounds == 8: raise ArithmeticError('no radii')
        r = [max(1, 5 * (a + sum(b * x for b, x in zip(row, r)) // ONE + 1) // 4) for a, row in zip(A, B)]; B, _ = slopes(prog, out, pc, h, XM, YM, r, n); ok, q = test(A, B, r); rounds += 1
    XR = C.xR(KITS[GR], KITS[CD], X); YR = C.yR(KITS[GR], KITS[YD], Y); A = images(prog, out, pc, h, XR, YR, n)
    B, env = slopes(prog, out, pc, h, to(GR, GM, XR), [to(GR, GM, w) for w in YR], r, n); ok, q = test(A, B, r)
    if not ok: raise ArithmeticError('the test fails')
    return X, Y, r[:n], r[n:], q, env


def middle(K, x): return (T.tonat(x.v + T.oin(K)) % 2 ** K.L.w) - 2 ** (K.L.w - 1)
def hull(z):
    """middle and half widths of a rectangle around all values of the polynomial z"""
    K = KITS[GM]; a, b = middle(K, z[0]), middle(K, z[1]); r, s = mag(K, T.csub(K, z, (T.pconst(K, a), T.pconst(K, b)))); return a, b, r, s
def up(a, b): return -(-a // b)
def root_up(n): r = isqrt(n); return r if r * r >= n else r + 1
def rectangle(low_r, high_r, low_i, high_i): return [OFF + low_r // (2 * ONE), OFF + up(high_r, 2 * ONE), OFF + low_i // (2 * ONE), OFF + up(high_i, 2 * ONE)]
def pair_rectangle(H, mr, mi, d):
    """the rectangle around both roots m + d y of y^2 = q0 + q1 y, and the eight numbers that DblQS.QSide2V1.rootRect2B compares: with w = y - q1/2 and w^2 = q0 + q1^2/4 = v, 2 (Re w)^2 = |v| + Re v, 2 (Im w)^2 = |v| - Re v"""
    (a0, b0, r0, s0), (a1, b1, r1, s1) = H; p, q = abs(a1) + r1, abs(b1) + s1; high = up(4 * (a0 + r0) * ONE + p ** 2, 4 * ONE); low = (4 * (a0 - r0) * ONE - q ** 2) // (4 * ONE); im = up(2 * (abs(b0) + s0) * ONE + p * q, 2 * ONE)
    v = root_up(max(high ** 2, low ** 2) + im ** 2); wr = root_up(up((v + high) * ONE, 2)); wi = root_up(up((v - low) * ONE, 2)); f = lambda m, a: 2 * m * ONE + d * a
    return rectangle(f(mr, a1 - r1 - 2 * wr), f(mr, a1 + r1 + 2 * wr), f(mi, b1 - s1 - 2 * wi), f(mi, b1 + s1 + 2 * wi)), (p, q, high, low, im, v, wr, wi)
def root_rectangle(H, mr, mi, d):
    a, b, r, s = H; f = lambda m, x: 2 * m * ONE + 2 * d * x; return rectangle(f(mr, a - r), f(mr, a + r), f(mi, b - s), f(mi, b + s))
