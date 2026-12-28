"""Exact arithmetic with quadratic polynomials in two box variables a, b (|a|, |b| <= 1), the twin of the checker's type CTm2.

A quantity is a tuple of 14 whole numbers at 2^-60: six complex coefficients (1, a, b, a^2, ab, b^2) as real and imaginary parts, then an error for the real and one for the imaginary part.
Products are rounded down and the rounding goes into the errors, exactly as the Lean checker does it."""
S = 1 << 60; M1 = S - 1
ZERO = (0,) * 14; ONE = (S,) + (0,) * 13
def up(n): return (n + M1) // S
def quad(c0, c1, c2, c3, c4, c5): return (c0[0], c0[1], c1[0], c1[1], c2[0], c2[1], c3[0], c3[1], c4[0], c4[1], c5[0], c5[1], 0, 0)
def par1(c, h): return (c, 0, h) + (0,) * 11
def par2(c, h): return (c, 0, 0, 0, h) + (0,) * 9
def add(x, y): return tuple([a + b for a, b in zip(x, y)])
def sub(x, y): return tuple([a - b for a, b in zip(x[:12], y)]) + (x[12] + y[12], x[13] + y[13])
def number(n): return (n * S,) + (0,) * 13
def neg(x): return tuple([-a for a in x[:12]]) + (x[12], x[13])
def times(k, x): return tuple([k * a for a in x[:12]]) + (abs(k) * x[12], abs(k) * x[13])


def mul1(c, h, x):
    """(c + h a) x for a real parameter"""
    r0, i0, r1, i1, r2, i2, r3, i3, r4, i4, r5, i5, er, ei = x; g = abs(h); f = abs(c) + g
    return (c * r0 // S, c * i0 // S, (c * r1 + h * r0) // S, (c * i1 + h * i0) // S, c * r2 // S, c * i2 // S, (c * r3 + h * r1) // S, (c * i3 + h * i1) // S, (c * r4 + h * r2) // S, (c * i4 + h * i2) // S, c * r5 // S, c * i5 // S,
            6 + up(g * (abs(r3) + abs(r4) + abs(r5)) + f * abs(er)), 6 + up(g * (abs(i3) + abs(i4) + abs(i5)) + f * abs(ei)))


def mul2(c, h, x):
    """(c + h b) x for a real parameter"""
    r0, i0, r1, i1, r2, i2, r3, i3, r4, i4, r5, i5, er, ei = x; g = abs(h); f = abs(c) + g
    return (c * r0 // S, c * i0 // S, c * r1 // S, c * i1 // S, (c * r2 + h * r0) // S, (c * i2 + h * i0) // S, c * r3 // S, c * i3 // S, (c * r4 + h * r1) // S, (c * i4 + h * i1) // S, (c * r5 + h * r2) // S, (c * i5 + h * i2) // S,
            6 + up(g * (abs(r3) + abs(r4) + abs(r5)) + f * abs(er)), 6 + up(g * (abs(i3) + abs(i4) + abs(i5)) + f * abs(ei)))


def mul(x, y):
    a0, A0, a1, A1, a2, A2, a3, A3, a4, A4, a5, A5, ea, EA = x; b0, B0, b1, B1, b2, B2, b3, B3, b4, B4, b5, B5, eb, EB = y
    hr = (abs(a1 * b3 - A1 * B3 + a3 * b1 - A3 * B1) + abs(a1 * b4 - A1 * B4 + a2 * b3 - A2 * B3 + a3 * b2 - A3 * B2 + a4 * b1 - A4 * B1) + abs(a1 * b5 - A1 * B5 + a2 * b4 - A2 * B4 + a4 * b2 - A4 * B2 + a5 * b1 - A5 * B1)
          + abs(a2 * b5 - A2 * B5 + a5 * b2 - A5 * B2) + abs(a3 * b3 - A3 * B3) + abs(a3 * b4 - A3 * B4 + a4 * b3 - A4 * B3) + abs(a3 * b5 - A3 * B5 + a4 * b4 - A4 * B4 + a5 * b3 - A5 * B3) + abs(a4 * b5 - A4 * B5 + a5 * b4 - A5 * B4) + abs(a5 * b5 - A5 * B5))
    hi = (abs(a1 * B3 + A1 * b3 + a3 * B1 + A3 * b1) + abs(a1 * B4 + A1 * b4 + a2 * B3 + A2 * b3 + a3 * B2 + A3 * b2 + a4 * B1 + A4 * b1) + abs(a1 * B5 + A1 * b5 + a2 * B4 + A2 * b4 + a4 * B2 + A4 * b2 + a5 * B1 + A5 * b1)
          + abs(a2 * B5 + A2 * b5 + a5 * B2 + A5 * b2) + abs(a3 * B3 + A3 * b3) + abs(a3 * B4 + A3 * b4 + a4 * B3 + A4 * b3) + abs(a3 * B5 + A3 * b5 + a4 * B4 + A4 * b4 + a5 * B3 + A5 * b3) + abs(a4 * B5 + A4 * b5 + a5 * B4 + A5 * b4) + abs(a5 * B5 + A5 * b5))
    p = abs(a0) + abs(a1) + abs(a2) + abs(a3) + abs(a4) + abs(a5); P = abs(A0) + abs(A1) + abs(A2) + abs(A3) + abs(A4) + abs(A5); q = abs(b0) + abs(b1) + abs(b2) + abs(b3) + abs(b4) + abs(b5); Q = abs(B0) + abs(B1) + abs(B2) + abs(B3) + abs(B4) + abs(B5)
    return ((a0 * b0 - A0 * B0) // S, (a0 * B0 + A0 * b0) // S, (a0 * b1 - A0 * B1 + a1 * b0 - A1 * B0) // S, (a0 * B1 + A0 * b1 + a1 * B0 + A1 * b0) // S, (a0 * b2 - A0 * B2 + a2 * b0 - A2 * B0) // S, (a0 * B2 + A0 * b2 + a2 * B0 + A2 * b0) // S,
            (a0 * b3 - A0 * B3 + a1 * b1 - A1 * B1 + a3 * b0 - A3 * B0) // S, (a0 * B3 + A0 * b3 + a1 * B1 + A1 * b1 + a3 * B0 + A3 * b0) // S,
            (a0 * b4 - A0 * B4 + a1 * b2 - A1 * B2 + a2 * b1 - A2 * B1 + a4 * b0 - A4 * B0) // S, (a0 * B4 + A0 * b4 + a1 * B2 + A1 * b2 + a2 * B1 + A2 * b1 + a4 * B0 + A4 * b0) // S,
            (a0 * b5 - A0 * B5 + a2 * b2 - A2 * B2 + a5 * b0 - A5 * B0) // S, (a0 * B5 + A0 * b5 + a2 * B2 + A2 * b2 + a5 * B0 + A5 * b0) // S,
            6 + up(hr + p * eb + P * EB + ea * q + EA * Q + ea * eb + EA * EB), 6 + up(hi + p * EB + P * eb + ea * Q + EA * q + ea * EB + EA * eb))


def sqr(x): return mul(x, x)
def cube(x): return mul(mul(x, x), x)
def pow5(x): y = mul(x, x); return mul(y, mul(y, x))


def by_number(c, x):
    """a complex number times a polynomial"""
    r, i = c; o = []
    for k in range(0, 12, 2): a, b = x[k], x[k + 1]; o += [(r * a - i * b) // S, (r * b + i * a) // S]
    return tuple(o) + (6 + up(abs(r) * abs(x[12]) + abs(i) * abs(x[13])), 6 + up(abs(r) * abs(x[13]) + abs(i) * abs(x[12])))


def by_linear(p, q, s, x):
    """(p + q a + s b) x with complex numbers p, q, s"""
    a0, A0 = p; a1, A1 = q; a2, A2 = s; b0, B0, b1, B1, b2, B2, b3, B3, b4, B4, b5, B5, eb, EB = x; n = abs(a0) + abs(a1) + abs(a2); m = abs(A0) + abs(A1) + abs(A2); eb, EB = abs(eb), abs(EB)
    hr = abs(a1 * b3 - A1 * B3) + abs(a1 * b4 - A1 * B4 + a2 * b3 - A2 * B3) + abs(a1 * b5 - A1 * B5 + a2 * b4 - A2 * B4) + abs(a2 * b5 - A2 * B5); hi = abs(a1 * B3 + A1 * b3) + abs(a1 * B4 + A1 * b4 + a2 * B3 + A2 * b3) + abs(a1 * B5 + A1 * b5 + a2 * B4 + A2 * b4) + abs(a2 * B5 + A2 * b5)
    return ((a0 * b0 - A0 * B0) // S, (a0 * B0 + A0 * b0) // S, (a0 * b1 - A0 * B1 + a1 * b0 - A1 * B0) // S, (a0 * B1 + A0 * b1 + a1 * B0 + A1 * b0) // S, (a0 * b2 - A0 * B2 + a2 * b0 - A2 * B0) // S, (a0 * B2 + A0 * b2 + a2 * B0 + A2 * b0) // S,
            (a0 * b3 - A0 * B3 + a1 * b1 - A1 * B1) // S, (a0 * B3 + A0 * b3 + a1 * B1 + A1 * b1) // S, (a0 * b4 - A0 * B4 + a1 * b2 - A1 * B2 + a2 * b1 - A2 * B1) // S, (a0 * B4 + A0 * b4 + a1 * B2 + A1 * b2 + a2 * B1 + A2 * b1) // S,
            (a0 * b5 - A0 * B5 + a2 * b2 - A2 * B2) // S, (a0 * B5 + A0 * b5 + a2 * B2 + A2 * b2) // S, 6 + up(hr + n * eb + m * EB), 6 + up(hi + n * EB + m * eb))


def row_lin(p, q, s, v):
    """one row of a matrix with linear entries times a vector"""
    o = ZERO
    for a, b, c, x in zip(p, q, s, v):
        if x != ZERO: o = add(o, by_linear(a, b, c, x))
    return o


def row_const(p, v):
    """one row of a constant matrix times a vector, rounded once"""
    o = [0] * 12; e = E = 0
    for (r, i), x in zip(p, v):
        for k in range(0, 12, 2): a, b = x[k], x[k + 1]; o[k] += r * a - i * b; o[k + 1] += r * b + i * a
        e += abs(r) * abs(x[12]) + abs(i) * abs(x[13]); E += abs(r) * abs(x[13]) + abs(i) * abs(x[12])
    return tuple([a // S for a in o]) + (6 + up(e), 6 + up(E))


def size(x): return sum([abs(v) for v in x])


def bound(x):
    """a bound of |x| over the box: largest real part plus largest imaginary part"""
    n = 0
    for k in (0, 1):
        c, a, b, d, m, f = x[k], x[2 + k], x[4 + k], x[6 + k], x[8 + k], x[10 + k]; w = abs(a) + abs(b) + abs(m) + x[12 + k]; n += max(abs(c + min(d, 0) + min(f, 0) - w), abs(c + max(d, 0) + max(f, 0) + w))
    return n
