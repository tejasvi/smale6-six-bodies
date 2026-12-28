# NOTICE.  This file was written for these texts, but the order of its operations is that of routines of LAPACK (https://github.com/Reference-LAPACK/lapack), so that the last digits are theirs.
# Changed: written in another language, for small matrices, without the guards against overflow.  The notice of LAPACK:
#
# Copyright (c) 1992-2023 The University of Tennessee and The University
#                         of Tennessee Research Foundation.  All rights
#                         reserved.
# Copyright (c) 2000-2023 The University of California Berkeley. All
#                         rights reserved.
# Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
#                         reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
# - Redistributions of source code must retain the above copyright
#   notice, this list of conditions and the following disclaimer.
#
# - Redistributions in binary form must reproduce the above copyright
#   notice, this list of conditions and the following disclaimer listed
#   in this license in the documentation and/or other materials
#   provided with the distribution.
#
# - Neither the name of the copyright holders nor the names of its
#   contributors may be used to endorse or promote products derived from
#   this software without specific prior written permission.
#
# The copyright holders provide no reassurances that the source code
# provided does not infringe any patent, copyright, or any other
# intellectual property rights of third parties.  The copyright holders
# disclaim any liability to any recipient for claims brought against
# recipient by any third party for infringement of that parties
# intellectual property rights.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
# leaf_numbers.py: the packed number of a sheet leaf, out of the square of the leaf and the constants of the base point
#
# On a small square of the t-plane (centre c, half side w, all in units of 2^-48) the equation F(t, r) = 0 has 16 solutions r. A leaf says:
# each of them stays in a small disc around z + z'(t - c). The packed number holds for the 16 solutions, in the order in which the search had
# them: z (24 binary places), the slope z' (16 binary places), the radius (16 leading binary digits, rounded up) and the kind of the test.
#   z, z'      from the eigenvalues of the companion matrix, single QR steps in the order of the usual library routine (order16)
#   radius     from the expansion of F along the line: the terms that nearly cancel in whole numbers, the others in machine numbers (radii)
#   kind       0 = the disc lies outside |r| = sqrt 2, follows from the radius; the others stand in the table
# Only + - * / and square roots of machine numbers and whole numbers are used, one step at a time: the same digits on every computer.
from math import isqrt, sqrt, ldexp

ONE = 1 << 48


# ---------------------------------------------------------------- pairs (Re, Im), and pairs of them (value, derivative in t)
def times(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def plus(a, b): return (a[0] + b[0], a[1] + b[1])
def minus(a, b): return (a[0] - b[0], a[1] - b[1])
def scale(s, a): return (s * a[0], s * a[1])


def dplus(a, b): return plus(a[0], b[0]), plus(a[1], b[1])
def dminus(a, b): return minus(a[0], b[0]), minus(a[1], b[1])
def dscale(s, a): return scale(s, a[0]), scale(s, a[1])


# ---------------------------------------------------------------- the 16 solutions in the order of the QR algorithm
def size1(a): return abs(a[0]) + abs(a[1])
def length(a): return sqrt(a[0] * a[0] + a[1] * a[1])


def over(a, b):
    if abs(b[1]) < abs(b[0]):
        e = b[1] / b[0]; f = b[0] + b[1] * e
        return ((a[0] + a[1] * e) / f, (a[1] - a[0] * e) / f)
    e = b[0] / b[1]; f = b[1] + b[0] * e
    return ((a[1] + a[0] * e) / f, (-a[0] + a[1] * e) / f)


def root(a):
    x, y = a
    if x == 0.0 and y == 0.0:
        return (0.0, 0.0)
    s = sqrt((abs(x) + length(a)) * 0.5); d = abs(y) / (2.0 * s)
    return (s, d if y >= 0 else -d) if x >= 0 else (d, s if y >= 0 else -s)


def order16(f):
    """eigenvalues of the companion matrix of f (highest coefficient first row), balanced, by single shifted QR steps"""
    n = 16; lead = f[16][0]
    H = [[(0.0, 0.0)] * n for _ in range(n)]
    for j in range(n):
        q = over(f[15 - j][0], lead); H[0][j] = (-q[0], -q[1])
    for i in range(1, n):
        H[i][i - 1] = (1.0, 0.0)
    # balancing with powers of two
    again = True
    while again:
        again = False
        for i in range(n):
            c = r = 0.0
            for k in range(n):
                x, y = H[k][i]; c += x * x + y * y; x, y = H[i][k]; r += x * x + y * y
            c = sqrt(c); r = sqrt(r)
            if c == 0.0 or r == 0.0:
                continue
            g = r / 2.0; e = 1.0; s = c + r
            while c < g:
                e *= 2.0; c *= 2.0; r /= 2.0; g /= 2.0
            g = c / 2.0
            while g >= r:
                e /= 2.0; c /= 2.0; g /= 2.0; r *= 2.0
            if c + r >= 0.95 * s:
                continue
            again = True; g = 1.0 / e
            H[i] = [(x[0] * g, x[1] * g) for x in H[i]]
            for k in range(n):
                x = H[k][i]; H[k][i] = (x[0] * e, x[1] * e)
    ulp = 2.0 ** -52; tiny = 2.0 ** -1022 * (n / ulp)
    w = [None] * n; i = n - 1; since = 0
    while i >= 0:
        l = 0
        for its in range(481):
            k = i
            while k > l:
                x = abs(H[k][k - 1][0]) + abs(H[k][k - 1][1])
                if x <= tiny:
                    break
                t = size1(H[k - 1][k - 1]) + size1(H[k][k])
                if t == 0.0:
                    if k >= 2: t += abs(H[k - 1][k - 2][0])
                    if k + 1 < n: t += abs(H[k + 1][k][0])
                if abs(H[k][k - 1][0]) <= ulp * t:
                    y = size1(H[k - 1][k]); ab = max(x, y); ba = min(x, y)
                    x = size1(H[k][k]); y = size1(minus(H[k - 1][k - 1], H[k][k])); aa = max(x, y); bb = min(x, y); s = aa + ab
                    if ba * (ab / s) <= max(tiny, ulp * (bb * (aa / s))):
                        break
                k -= 1
            l = k
            if l > 0: H[l][l - 1] = (0.0, 0.0)
            if l >= i:
                break
            since += 1
            if since % 20 == 0:
                T = (0.75 * abs(H[i][i - 1][0]) + H[i][i][0], H[i][i][1])
            elif since % 10 == 0:
                T = (0.75 * abs(H[l + 1][l][0]) + H[l][l][0], H[l][l][1])
            else:
                T = H[i][i]; U = times(root(H[i - 1][i]), root(H[i][i - 1])); s = size1(U)
                if s != 0.0:
                    X = scale(0.5, minus(H[i - 1][i - 1], T)); sx = size1(X); s = max(s, sx)
                    a = (X[0] / s, X[1] / s); b = (U[0] / s, U[1] / s); Y = scale(s, root(plus(times(a, a), times(b, b))))
                    if sx > 0.0 and (X[0] / sx) * Y[0] + (X[1] / sx) * Y[1] < 0.0:
                        Y = (-Y[0], -Y[1])
                    T = minus(T, times(U, over(U, plus(X, Y))))
            m = i - 1
            while True:
                h11 = H[m][m]; x = minus(h11, T); h21 = H[m + 1][m][0]; s = size1(x) + abs(h21); x = (x[0] / s, x[1] / s); h21 = h21 / s
                if m == l:
                    break
                if abs(H[m][m - 1][0]) * abs(h21) <= ulp * (size1(x) * (size1(h11) + size1(H[m + 1][m + 1]))):
                    break
                m -= 1
            v1 = x; v2 = (h21, 0.0)
            for k in range(m, i):
                if k > m:
                    v1 = H[k][k - 1]; v2 = H[k + 1][k - 1]
                xn = length(v2)
                if xn == 0.0 and v1[1] == 0.0:
                    t1r = t1i = 0.0; b = v1
                else:
                    b = sqrt(v1[0] * v1[0] + v1[1] * v1[1] + xn * xn)
                    if v1[0] >= 0.0: b = -b
                    t1r = (b - v1[0]) / b; t1i = -v1[1] / b
                    v2 = times(v2, over((1.0, 0.0), (v1[0] - b, v1[1]))); b = (b, 0.0)
                if k > m:
                    H[k][k - 1] = b; H[k + 1][k - 1] = (0.0, 0.0)
                vr, vi = v2; t2 = t1r * vr - t1i * vi
                A = H[k]; B = H[k + 1]
                for j in range(k, i + 1):
                    ar, ai = A[j]; br, bi = B[j]
                    sr = t1r * ar + t1i * ai + t2 * br; si = t1r * ai - t1i * ar + t2 * bi
                    A[j] = (ar - sr, ai - si); B[j] = (br - (sr * vr - si * vi), bi - (sr * vi + si * vr))
                for j in range(l, min(k + 2, i) + 1):
                    R = H[j]; ar, ai = R[k]; br, bi = R[k + 1]
                    sr = t1r * ar - t1i * ai + t2 * br; si = t1r * ai + t1i * ar + t2 * bi
                    R[k] = (ar - sr, ai - si); R[k + 1] = (br - (sr * vr + si * vi), bi - (si * vr - sr * vi))
                if k == m and m > l:
                    a = (1.0 - t1r, -t1i); s = length(a); a = (a[0] / s, a[1] / s); z = (a[0], -a[1])
                    H[m + 1][m] = times(H[m + 1][m], z)
                    if m + 2 <= i: H[m + 2][m + 1] = times(H[m + 2][m + 1], a)
                    for j in range(m, i + 1):
                        if j != m + 1:
                            for q in range(j + 1, i + 1): H[j][q] = times(a, H[j][q])
                            for q in range(l, j): H[q][j] = times(z, H[q][j])
            a = H[i][i - 1]
            if a[1] != 0.0:
                s = length(a); H[i][i - 1] = (s, 0.0); a = (a[0] / s, a[1] / s)
                for q in range(l, i): H[q][i] = times(a, H[q][i])
        w[i] = H[i][i]; since = 0; i = l - 1
    return w


def grid(x, places):
    """x rounded to so many binary places, in units of 2^-48, as the search did it: first to 48 places, half to even, then halves up"""
    q = 48 - places
    return round(ldexp(x, 48)) + (1 << q - 1) >> q << q


def coefficients(M, c):
    """17 pairs (coefficient of r^j, its derivative in t) of F(t, r) at t = c, out of the coefficients of t^i r^j as the search had them"""
    x, y = c; out = []
    for column in M:                                       # column j: from t^16 down to t^0
        pr = pi = qr = qi = 0.0
        for a, b in column:
            qr, qi = qr * x - qi * y + pr, qr * y + qi * x + pi
            pr, pi = pr * x - pi * y + a, pr * y + pi * x + b
        out.append(((pr, pi), (qr, qi)))
    return out


def lines(M, cx, cy):
    """the 16 pairs (z, z') as whole numbers in units of 2^-48"""
    f = coefficients(M, (ldexp(float(cx), -48), ldexp(float(cy), -48))); out = []
    for z in order16(f):
        F = (0.0, 0.0); Fr = (0.0, 0.0); Ft = (0.0, 0.0)
        for a, b in reversed(f):
            Fr = plus(times(Fr, z), F); F = plus(times(F, z), a); Ft = plus(times(Ft, z), b)
        s = over(Ft, Fr)
        out.append((grid(z[0], 24), grid(z[1], 24), grid(-s[0], 16), grid(-s[1], 16)))
    return out


# ---------------------------------------------------------------- the radii: F along the line t = c + d, r = z + z' d
# F(c + d, z + z' d) is a polynomial in d. Its first two coefficients nearly vanish: they are taken from whole numbers with 256 binary places.
# The others do not cancel: machine numbers are enough for the 16 leading digits of a radius.
def gmul(a, b):
    x = a[0] * b[0]; y = a[1] * b[1]
    return (x - y, (a[0] + a[1]) * (b[0] + b[1]) - x - y)


def fixed_coefficients(K, cx, cy):
    """as coefficients(), out of the constants al be ga de k1p k2p k1m k2m k3 in units of 2^-48, exact but for the last of 256 binary places
    F = t^3 (al Tm D1 - be Tp D0)(r^4 + 4)^3 + Tp Tm (de D0 r^3 (r^2 - 2i)^3 - ga D1 r^3 (r^2 + 2i)^3), Tp, Tm = (t^2 -+ 2i)^3,
    D1 = k1p r^2 (t^4 - 4) - k2p t^2 (r^4 - 4) + k3 t^2 r^2, D0 the same with k1m, k2m"""
    U = 1 << 256; W = lambda a: (a[0] << 208, a[1] << 208)
    al, be, ga, de, k1p, k2p, k1m, k2m, k3 = [W(a) for a in K]
    def mu(a, b): x, y = gmul(a, b); return x >> 256, y >> 256
    def du(a, b): return mu(a[0], b[0]), plus(mu(a[0], b[1]), mu(a[1], b[0]))
    def dk(k, a): return mu(k, a[0]), mu(k, a[1])
    def sh(a, x, y): return (a[0][0] + x, a[0][1] + y), a[1]
    t = (W((cx, cy)), (U, 0)); t2 = du(t, t); t3 = du(t2, t); q = sh(du(t2, t2), -4 * U, 0)
    a = sh(t2, 0, -2 * U); Tp = du(du(a, a), a); a = sh(t2, 0, 2 * U); Tm = du(du(a, a), a); k3t = dk(k3, t2)
    a4 = dscale(-1, dk(k2p, t2)); a2 = dplus(dk(k1p, q), k3t); b4 = dscale(-1, dk(k2m, t2)); b2 = dplus(dk(k1m, q), k3t)
    A = dk(al, Tm); B = dk(be, Tp); u4 = du(t3, dminus(du(A, a4), du(B, b4))); u2 = du(t3, dminus(du(A, a2), du(B, b2)))
    TT = du(Tp, Tm); D = [dk(de, du(TT, x)) for x in (b2, b4)]; G = [dk(ga, du(TT, x)) for x in (a2, a4)]
    D.insert(0, dscale(-4, D[1])); G.insert(0, dscale(-4, G[1]))
    zero = ((0, 0), (0, 0)); f = [zero] * 17
    f[16] = u4; f[14] = u2; f[12] = dscale(8, u4); f[10] = dscale(12, u2); f[6] = dscale(48, u2); f[4] = dscale(-128, u4); f[2] = dscale(64, u2); f[0] = dscale(-256, u4)
    # r^3 (r^2 - 2i)^3 = r^9 - 6i r^7 - 12 r^5 + 8i r^3 and its conjugate
    I = lambda y, a: ((-y * a[0][1], y * a[0][0]), (-y * a[1][1], y * a[1][0])); odd = [zero] * 6
    for i in range(3):
        s = dplus(D[i], G[i]); m = dminus(D[i], G[i])
        odd[i] = dplus(odd[i], I(8, s)); odd[i + 1] = dminus(odd[i + 1], dscale(12, m)); odd[i + 2] = dminus(odd[i + 2], I(6, s)); odd[i + 3] = dplus(odd[i + 3], m)
    for i in range(6): f[3 + 2 * i] = odd[i]
    return f


def first_two(f, z, slope):
    """F and its derivative along the line, as machine numbers"""
    zr, zi = z; pr = pi = qr = qi = hr = hi = 0
    for (ar, ai), (br, bi) in reversed(f):
        qr, qi = (qr * zr - qi * zi >> 48) + pr, (qr * zi + qi * zr >> 48) + pi
        pr, pi = (pr * zr - pi * zi >> 48) + ar, (pr * zi + pi * zr >> 48) + ai
        hr, hi = (hr * zr - hi * zi >> 48) + br, (hr * zi + hi * zr >> 48) + bi
    U = 1 << 256; sr, si = slope
    return abs(pr) / U, abs(pi) / U, (abs(hr + (qr * sr - qi * si >> 48)) + abs(hi + (qr * si + qi * sr >> 48))) / U


def pmul(a, b):
    """product of two polynomials"""
    if len(a) < len(b): a, b = b, a
    out = [0j] * (len(a) + len(b) - 1)
    for j, y in enumerate(b):
        k = j
        for x in a:
            out[k] += x * y; k += 1
    return out


def padd(a, b):
    if len(a) < len(b): a, b = b, a
    return [x + y for x, y in zip(a, b)] + a[len(b):]


def square_around(z, s):
    """(z + s d)^2 + 2, - 2, + 2i, - 2i as polynomials in d, each coefficient rounded once; z, s in units of 2^-48"""
    q = 1 << 96; a, b = gmul(z, z); u, v = gmul(z, s); l = complex(2 * u / q, 2 * v / q); u, v = gmul(s, s); h = complex(u / q, v / q); t = 2 * q
    return [complex(a / q, b / q), l, h], [complex((a + t) / q, b / q), l, h], [complex((a - t) / q, b / q), l, h], [complex(a / q, (b + t) / q), l, h], [complex(a / q, (b - t) / q), l, h]


def leaf_polynomials(K, cx, cy):
    """the factors of F that depend on t only, as polynomials in d"""
    al, be, ga, de, k1p, k2p, k1m, k2m, k3 = [complex(a[0] / ONE, a[1] / ONE) for a in K]
    t2, u, v, b, a = square_around((cx, cy), (ONE, 0)); q = pmul(u, v); t3 = pmul(t2, [complex(cx / ONE, cy / ONE), 1.0])
    Tp = pmul(pmul(a, a), a); Tm = pmul(pmul(b, b), b); TT = pmul(Tp, Tm)
    k = lambda c, p: [c * x for x in p]
    g1 = padd(k(k1p, q), k(k3, t2)); g0 = padd(k(k1m, q), k(k3, t2)); A = pmul(t3, k(al, Tm)); B = pmul(t3, k(be, Tp)); N = pmul(TT, t2)
    return padd(pmul(A, g1), k(-1.0, pmul(B, g0))), pmul(padd(k(-k2p, A), k(k2m, B)), t2), k(de, pmul(TT, g0)), k(-de * k2m, N), k(ga, pmul(TT, g1)), k(-ga * k2p, N)


def others(P, z, slope):
    """|Re| + |Im| of the coefficients of d^m along the line"""
    P1, P2, Q1, Q2, Q3, Q4 = P; r2, u, v, b, a = square_around(z, slope); w = pmul(u, v); r3 = pmul(r2, [complex(z[0] / ONE, z[1] / ONE), complex(slope[0] / ONE, slope[1] / ONE)])
    A = pmul(pmul(a, a), a); B = pmul(pmul(b, b), b)
    F = pmul(padd(pmul(P1, r2), pmul(P2, w)), pmul(A, B)); G = pmul(padd(pmul(Q1, r2), pmul(Q2, w)), pmul(r3, A)); H = pmul(padd(pmul(Q3, r2), pmul(Q4, w)), pmul(r3, B))
    return [abs(x.real) + abs(x.imag) for x in (f + g - h for f, g, h in zip(F, G, H))]


def rounding_errors(N, c1, RT):
    """the part of the bound that comes from the errors of the constants, in units of 2^-48, rounded up at each product; N: (size, error)"""
    al, be, ga, de, k1p, k2p, k1m, k2m, k3 = N; m = ONE - 1

    def mul(a, b): return (a[0] * b[0] + m >> 48, a[0] * b[1] + a[1] * b[0] + m >> 48)

    def add(a, b): return (a[0] + b[0], a[1] + b[1])
    t = (c1 + RT, 0); t2 = mul(t, t); t3 = mul(t2, t); a = (t2[0] + 2 * ONE, 0); T = mul(mul(a, a), a); a = mul(t2, t2); q = (a[0] + 4 * ONE, 0)
    at = mul(al, t3); bt = mul(be, t3)

    def node(z1, s1):
        r = (z1 + (s1 * RT + m >> 48), 0); r2 = mul(r, r); r3 = mul(r2, r); a = (r2[0] + 2 * ONE, 0); R = mul(mul(a, a), a); a = mul(r2, r2); s = (a[0] + 4 * ONE, 0)
        A = mul(r2, q); B = mul(t2, s); C = mul(mul(t2, r2), k3); TR = mul(T, R)
        D1 = add(add(mul(A, k1p), mul(B, k2p)), C); D0 = add(add(mul(A, k1m), mul(B, k2m)), C)
        X1 = mul(TR, add(mul(at, R), mul(mul(ga, r3), T))); X2 = mul(TR, add(mul(mul(de, r3), T), mul(bt, R)))
        return add(mul(D1, X1), mul(D0, X2))[1]
    return node


FAR = 1 << 68                                                                              # the seventeenth point, r = 2^20


def radii(K, N, cx, cy, RT, L):
    """the 16 radii in units of 2^-48, before they are rounded up to 16 binary digits"""
    c1 = abs(cx) + abs(cy); y = RT / ONE; sup = []; f = fixed_coefficients(K, cx, cy); P = leaf_polynomials(K, cx, cy); E = rounding_errors(N, c1, RT)
    for x0, x1, s0, s1 in L:
        a, b, d = first_two(f, (x0, x1), (s0, s1)); acc = 0.0
        for g in reversed(others(P, (x0, x1), (s0, s1))[2:]): acc = g + y * acc
        sup.append(a + b + y * (d + y * acc) + E(abs(x0) + abs(x1), abs(s0) + abs(s1)) / ONE)
    a, b, d = first_two(f, (FAR, 0), (0, 0)); acc = 0.0
    for g in reversed(others(P, (FAR, 0), (0, 0))[2:]): acc = g + y * acc
    low = max(a, b) - y * (d + y * acc) - E(FAR, 0) / ONE
    p = [(x0, x1, s0, s1) for x0, x1, s0, s1 in L] + [(FAR, 0, 0, 0)]
    gap = [[0.0] * 17 for _ in range(17)]
    for i in range(17):
        a = p[i]; row = gap[i]
        for j in range(i):
            b = p[j]; dx = a[0] - b[0]; dy = a[1] - b[1]
            row[j] = gap[j][i] = (isqrt(dx * dx + dy * dy) - (abs(a[2] - b[2]) + abs(a[3] - b[3])) * RT / ONE) / ONE
    u = []
    for i in range(16):
        q = sup[i]; row = gap[i]
        for m in range(17):
            if m != i: q /= row[m]
        u.append(q)
    for x0, x1, s0, s1 in L:
        low /= (abs(FAR - x0) + abs(x1)) / ONE + (abs(s0) + abs(s1)) * RT / ONE / ONE
    low /= 1048576.0 + 1.4143
    out = []
    for j in range(16):
        row = gap[j]; e = 0.0
        for k in range(16):
            if k != j: e += 2.0 * u[k] / row[k]
        out.append(int(u[j] / (low - e) * 1.05 * ONE) + 1)
    return out


def up16(r):
    s = r.bit_length() - 16
    return r if s <= 0 else (r + (1 << s) - 1) >> s << s


def outside(x0, x1, s0, s1, RT, rho):
    """kind 0: 1.4143 < |z| - |z'| T - radius"""
    return 14143 * ONE * ONE < 10000 * (isqrt(x0 * x0 + x1 * x1) * ONE - (abs(s0) + abs(s1)) * RT - rho * ONE)


def field(x):
    if x == 0: return 0, 14
    a = abs(x); t = min((a & -a).bit_length() - 1, 63); m = a >> t; n = m.bit_length()
    return n | t << 7 | (8192 if x < 0 else 0) | m << 14, 14 + n


def packed(nodes):
    """nodes: 16 rows (z re, z im, z' re, z' im, radius, kind)"""
    n = 0
    for j in range(15, -1, -1):
        x0, x1, s0, s1, rho, kind = nodes[j]
        for v in (8 * j + kind, rho, s1, s0, x1, x0):
            a, b = field(v); n = a | n << b
    return n


def unpacked(n):
    out = []
    for j in range(16):
        v = []
        for _ in range(6):
            b = n & 127; t = n >> 7 & 63; s = n >> 13 & 1; n >>= 14; m = (n & (1 << b) - 1) << t; n >>= b; v.append(-m if s else m)
        if v[5] >> 3 != j: raise ValueError('order')
        out.append(tuple(v[:5]) + (v[5] & 7,))
    if n: raise ValueError('rest')
    return out


def side(w):
    """T: whole number just above w sqrt 2"""
    return isqrt(2 * w * w) + 2
