# The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it.
"""leaves.py: what is computed of a leaf, and how its numbers stand in the text.

A leaf is 455 whole numbers k standing for k / 2^80:  4 for its box | 7 x 21 for the polynomial of its zero (ten complex coefficients and an
error bound, here always 0) | 7 x 7 x 3 complex numbers for the inverse of the derivative | two radii | seven scales | a kind.
Kept of a leaf: the step from the box before, the last digits of the zero (Newton's method started from the leaf before gives the others), the two
radii, the kind, the scales where they are not simply the absolute values of the zero, and, for zeros that are their own mirror image, some
bits of the rounding noise in parts that would be 0 without rounding. All other numbers are computed (core.py)."""
import math
import numpy as np
import core


def one80(x):                        # the same for one number
    x = math.ldexp(x, 80)
    if abs(x) >= 9007199254740992.0 or x == int(x): return int(x)
    n, d = x.as_integer_ratio(); return (2 * n + d) // (2 * d)


def i80(a):                          # list of floats -> whole numbers k = round(x 2^80), as the plain program rounds
    out = []
    for x in np.ldexp(a, 80).tolist():
        if abs(x) >= 9007199254740992.0 or x == int(x): out.append(int(x))
        else:
            n, d = x.as_integer_ratio(); out.append((2 * n + d) // (2 * d))
    return out


def newton(z, x2, x3, steps=5):      # plain real arithmetic only, the same on every processor
    B = len(x2)
    for _ in range(steps):
        F, J = core.f7_j7([core.C(z[0][:, k], z[1][:, k]) for k in range(7)], x2, x3)
        Ar = np.zeros((B, 7, 8)); Ai = np.zeros((B, 7, 8))
        for (r, c), v in J.items(): Ar[:, r, c] = v.r; Ai[:, r, c] = v.i
        for r in range(7): Ar[:, r, 7] = F[r].r; Ai[:, r, 7] = F[r].i
        ix = np.arange(B)
        for c in range(7):           # elimination, largest pivot
            p = c + np.argmax(Ar[:, c:, c] ** 2 + Ai[:, c:, c] ** 2, axis=1)
            for A in (Ar, Ai): t = A[ix, p].copy(); A[ix, p] = A[:, c]; A[:, c] = t
            pr, pi = Ar[:, c, c], Ai[:, c, c]; m = pr * pr + pi * pi; m = np.where(m == 0, 1.0, m)
            qr = (Ar[:, c] * pr[:, None] + Ai[:, c] * pi[:, None]) / m[:, None]; qi = (Ai[:, c] * pr[:, None] - Ar[:, c] * pi[:, None]) / m[:, None]; Ar[:, c] = qr; Ai[:, c] = qi
            for r in range(7):
                if r != c:
                    fr, fi = Ar[:, r, c].copy()[:, None], Ai[:, r, c].copy()[:, None]; Ar[:, r] = Ar[:, r] - (fr * qr - fi * qi); Ai[:, r] = Ai[:, r] - (fr * qi + fi * qr)
        z = (z[0] - Ar[:, :, 7], z[1] - Ai[:, :, 7])
    return z


def start(zc, b0, b1):               # polynomial of the leaf before at the centre of this one
    u = (b1[:, 0] - b0[:, 0]) / b0[:, 1]; v = (b1[:, 2] - b0[:, 2]) / b0[:, 3]; near = (np.maximum(np.abs(u), np.abs(v)) <= 4.0).astype(float)[:, None]; u = u[:, None]; v = v[:, None]; out = []
    for q in (zc.real, zc.imag):
        lin = q[:, :, 0] + (q[:, :, 1] * u + q[:, :, 2] * v); s2 = q[:, :, 3] * (u * u) + q[:, :, 4] * (u * v) + q[:, :, 5] * (v * v)
        s3 = q[:, :, 6] * (u * u * u) + q[:, :, 7] * (u * u * v) + q[:, :, 8] * (u * v * v) + q[:, :, 9] * (v * v * v); out.append(lin + near * (s2 + s3))
    return out


SMALL = 1 << 44                      # a part of the zero below 2^-36 is written as it stands


def unit(p): return max(0, abs(p).bit_length() - 54)


def zero_ints(p, d):                 # found zero (14 whole numbers) and corrections -> the zero of the text
    return [q if abs(a) < SMALL else a + (q << unit(a)) for a, q in zip(p, d)]


def rest(zc, Y):                     # the computed numbers 4 .. 444 of every leaf
    B = len(zc); a = np.zeros((B, 7, 21)); a[:, :, 0:20:2] = zc.real; a[:, :, 1:21:2] = zc.imag
    y = np.empty((B, 7, 7, 3, 2))
    for q in range(3): y[:, :, :, q, 0] = Y[q].real; y[:, :, :, q, 1] = Y[q].imag
    return np.concatenate([a.reshape(B, 147), y.reshape(B, 294)], axis=1)


def length(a, b):                    # of (a, b), as the C library finds it on a processor with fused multiply-add
    x, y = abs(a), abs(b)
    if x < y: x, y = y, x
    if y <= x * 2.0 ** -54: return x + y
    t = y + y; d = x - y
    return math.sqrt(math.fma(t, x, d * d)) if t >= x else math.sqrt(math.fma(x, x, y * y))


def scales(z): return [max(1, k) for k in i80(np.array([max(length(float(z[2 * k]), float(z[2 * k + 1])), 0.1) for k in range(7)]))]


# A zero that has no neighbour in the file: the first five equations give v = +- sqrt(-4 / ((c - x)(c' - W))) out of W2 and W3, so rough values of
# W2 and W3 and five signs are enough to start Newton's method. FINE: binary places kept of the rough values.
FINE = {2: 16, 3: 24, 4: 34}


def root(a, b):                      # square root of a + ib, in plain real arithmetic
    r = np.sqrt(a * a + b * b); t = np.sqrt((r + np.abs(a)) * 0.5); t0 = np.where(t == 0, 1.0, t); h = b / (2.0 * t0); g = np.where(b < 0, -1.0, 1.0)
    return np.where(a >= 0, t, np.abs(h)), np.where(a >= 0, h, g * t)


def by_signs(W, sg, x2, x3):         # W: (B, 4) reals W2, W3; sg: (B,) five bits -> start values for the seven unknowns
    C = core.C; o = np.ones_like(x2); W2, W3 = C(W[:, 0], W[:, 1]), C(W[:, 2], W[:, 3]); I, mI = C(0 * o, o), C(0 * o, -o); X2, X3 = core.rl(x2), core.rl(x3); zr = np.empty((len(W), 7)); zi = np.empty((len(W), 7)); zr[:, 0], zi[:, 0], zr[:, 1], zi[:, 1] = W2.r, W2.i, W3.r, W3.i
    for k, q in enumerate(((I - X2) * (I - W2), (mI - X2) * (mI - W2), (I - X3) * (I - W3), (mI - X3) * (mI - W3), (X2 - X3) * (W2 - W3))):
        m = q.r * q.r + q.i * q.i; m = np.where(m == 0, 1.0, m); a, b = root(-4.0 * q.r / m, 4.0 * q.i / m); e = np.where((sg >> k) & 1, -1.0, 1.0); zr[:, 2 + k] = e * a; zi[:, 2 + k] = e * b
    return zr, zi
