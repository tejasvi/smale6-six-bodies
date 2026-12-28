"""zeros.py: the seven equations of a central configuration of four bodies, their derivative, and Newton's method, in single
double-precision operations of a fixed order. So every machine gives the same digits. Complex numbers are pairs (real, imaginary)."""
import math

SC = 1 << 80


def mul(a, b): return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]
def add(a, b): return a[0] + b[0], a[1] + b[1]
def sub(a, b): return a[0] - b[0], a[1] - b[1]
def neg(a): return -a[0], -a[1]
def rl(r, a): return r * a[0], r * a[1]
def ti(a): return -a[1], a[0]                       # i a


def centre(z, x2, x3):
    """values of the seven equations and the matrix of their derivatives at one point"""
    W2, W3, v02, v12, v03, v13, v23 = z; X2, X3 = (x2, 0.0), (x3, 0.0); o = (0.0, 0.0)
    I2, M2, I3, M3 = (0.0 - x2, 1.0), (-0.0 - x2, -1.0), (0.0 - x3, 1.0), (-0.0 - x3, -1.0); x23 = x2 - x3; X23 = (x23, 0.0)
    L02 = mul(I2, sub((0.0, 1.0), W2)); L12 = mul(M2, sub((-0.0, -1.0), W2)); L03 = mul(I3, sub((0.0, 1.0), W3)); L13 = mul(M3, sub((-0.0, -1.0), W3)); L23 = mul(X23, sub(W2, W3))
    q02, q12, q03, q13, q23 = mul(v02, v02), mul(v12, v12), mul(v03, v03), mul(v13, v13), mul(v23, v23)
    a, b, c, d, e = mul(q02, v02), mul(q12, v12), mul(q03, v03), mul(q13, v13), mul(q23, v23)
    A = add(sub(sub(W2, W3), X2), X3); B = sub(mul(X3, W2), mul(X2, W3)); iB = mul((0.0, 1.0), B); d0 = mul((0.5, 0.0), sub(A, iB)); d1 = mul((0.5, 0.0), add(A, iB)); N = sub(mul(d1, a), mul(d0, b))
    S = sub(sub(add(a, d), e), (1.0, 0.0)); g = sub(mul(a, d), e); f = (4.0, 0.0)
    F = [add(mul(q02, L02), f), add(mul(q12, L12), f), add(mul(q03, L03), f), add(mul(q13, L13), f), add(mul(q23, L23), f),
         sub(mul(d1, sub(a, c)), mul(d0, sub(b, d))), sub(mul(iB, g), mul(N, S))]
    h = lambda p: (0.5 * p[0], 0.5 * p[1]); e02, e03 = h((1.0, -x3)), h((-1.0, x2)); e12, e13 = h((1.0, x3)), h((-1.0, -x2)); k2, k3 = (0.0, x3), (0.0, -x2)
    n2 = sub(mul(e12, a), mul(e02, b)); n3 = sub(mul(e13, a), mul(e03, b)); three = (3.0, 0.0); two = (2.0, 0.0); J = [[o] * 7 for _ in range(7)]
    J[0][0] = mul(neg(q02), I2); J[0][2] = mul(mul(two, v02), L02); J[1][0] = mul(neg(q12), M2); J[1][3] = mul(mul(two, v12), L12)
    J[2][1] = mul(neg(q03), I3); J[2][4] = mul(mul(two, v03), L03); J[3][1] = mul(neg(q13), M3); J[3][5] = mul(mul(two, v13), L13)
    t = mul(q23, X23); J[4][0] = t; J[4][1] = neg(t); J[4][6] = mul(mul(two, v23), L23)
    J[5][0] = sub(mul(e12, sub(a, c)), mul(e02, sub(b, d))); J[5][1] = sub(mul(e13, sub(a, c)), mul(e03, sub(b, d)))
    J[5][2] = mul(mul(d1, three), q02); J[5][3] = mul(mul(neg(d0), three), q12); J[5][4] = mul(mul(neg(d1), three), q03); J[5][5] = mul(mul(d0, three), q13)
    J[6][0] = sub(mul(k2, g), mul(n2, S)); J[6][1] = sub(mul(k3, g), mul(n3, S)); J[6][2] = mul(mul(sub(sub(mul(iB, d), mul(d1, S)), N), three), q02)
    J[6][3] = mul(mul(mul(d0, S), three), q12); J[6][5] = mul(mul(sub(mul(iB, a), N), three), q13); J[6][6] = mul(mul(sub(N, iB), three), q23)
    return F, J


def newton(z, x2, x3, steps=5):
    """`steps` steps of Newton's method from the start value z (elimination with the largest pivot)"""
    for _ in range(steps):
        F, J = centre(z, x2, x3)
        A = [J[r] + [F[r]] for r in range(7)]
        for c in range(7):
            best, p = -1.0, c
            for r in range(c, 7):
                a, b = A[r][c]; q = a * a + b * b
                if q > best or q != q: best, p = q, r
                if q != q: break
            A[c], A[p] = A[p], A[c]
            pr, pi = A[c][c]; m = pr * pr + pi * pi
            if m == 0: m = 1.0
            row = [((a * pr + b * pi) / m, (b * pr - a * pi) / m) for a, b in A[c]]; A[c] = row
            for r in range(7):
                if r != c:
                    fr, fi = A[r][c]; A[r] = [(a - (fr * u - fi * v), b - (fr * v + fi * u)) for (a, b), (u, v) in zip(A[r], row)]
        z = [(a - A[k][7][0], b - A[k][7][1]) for k, (a, b) in enumerate(z)]
    return z


def start(q, b0, b1):
    """the polynomial q (7 x 10 terms) of the leaf over the box b0 at the centre of the box b1; a box is (centre, half width, centre, half width)"""
    u = (b1[0] - b0[0]) / b0[1]; v = (b1[2] - b0[2]) / b0[3]; near = 1.0 if max(abs(u), abs(v)) <= 4.0 else 0.0; out = []
    for t in q:
        p = []
        for k in (0, 1):
            lin = t[0][k] + (t[1][k] * u + t[2][k] * v); s2 = t[3][k] * (u * u) + t[4][k] * (u * v) + t[5][k] * (v * v)
            s3 = t[6][k] * (u * u * u) + t[7][k] * (u * u * v) + t[8][k] * (u * v * v) + t[9][k] * (v * v * v); p.append(lin + near * (s2 + s3))
        out.append(tuple(p))
    return out


# A zero that has no neighbour in the file: the first five equations give v = +- sqrt(-4 / ((c - x)(c' - W))) out of W2 and W3, so rough
# values of W2 and W3 and five signs are enough to start Newton's method. FINE: binary places kept of the rough values.
FINE = {2: 16, 3: 24, 4: 34}


def root(a, b):                      # square root of a + ib
    r = math.sqrt(a * a + b * b); t = math.sqrt((r + abs(a)) * 0.5); t0 = 1.0 if t == 0 else t; h = b / (2.0 * t0)
    return (t, h) if a >= 0 else (abs(h), -t if b < 0 else t)


def by_signs(W, signs, x2, x3):      # W: four reals W2, W3; signs: five bits -> start values of the seven unknowns
    W2, W3 = (W[0], W[1]), (W[2], W[3]); I, mI, X2, X3 = (0.0, 1.0), (0.0, -1.0), (x2, 0.0), (x3, 0.0); z = [W2, W3]
    for k, q in enumerate((mul(sub(I, X2), sub(I, W2)), mul(sub(mI, X2), sub(mI, W2)), mul(sub(I, X3), sub(I, W3)), mul(sub(mI, X3), sub(mI, W3)), mul(sub(X2, X3), sub(W2, W3)))):
        m = q[0] * q[0] + q[1] * q[1]; m = 1.0 if m == 0 else m; a, b = root(-4.0 * q[0] / m, 4.0 * q[1] / m); e = -1.0 if (signs >> k) & 1 else 1.0; z.append((e * a, e * b))
    return z


def i80(x):                          # a double -> the whole number nearest to x 2^80, as the makers' program rounds
    if x == 0.0 or x != x or x in (math.inf, -math.inf): return 0
    n, d = x.as_integer_ratio(); n <<= 80; return n // d if n % d == 0 else (2 * n + d) // (2 * d)


SMALL = 1 << 44                      # a part of the zero below 2^-36 is written as it stands


def unit(p): return max(0, abs(p).bit_length() - 54)


def zero_ints(p, d):                 # found zero (14 whole numbers) and corrections -> the zero of the text
    return [q if abs(a) < SMALL else a + (q << unit(a)) for a, q in zip(p, d)]


def two(k):                          # whole number = odd part, power of two
    if k == 0: return 0, 0
    s = (k & -k).bit_length() - 1; return k >> s, s


class In:                            # streams of whole numbers, seven bits a byte
    def __init__(s, b): s.b = b; s.p = {k: 0 for k in b}
    def u(s, k):
        b, p = s.b[k], s.p[k]; v = sh = 0
        while True:
            c = b[p]; p += 1; v |= (c & 127) << sh; sh += 7
            if c < 128: s.p[k] = p; return v
    def i(s, k): v = s.u(k); return v >> 1 if not v & 1 else -((v + 1) >> 1)


BL = 16


def before(i): return -1 if i == 0 else (i - 1 if i % BL else i - BL)      # the leaf from which Newton's method starts


def order(n):                        # every leaf after the one before it
    return [i for t in range(0, n, BL) for i in range(t, min(n, t + BL))]
