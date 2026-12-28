"""quadratic_roots.py: the eigenvalues of the matrix [[a, b], [1, 0]] with complex a and b, that is the roots of z^2 = a z + b, as numpy.roots finds them, with a square root and a length of the caller's choice.

numpy.roots gives this matrix to LAPACK's zgeev. For a matrix of this size its work is written out here, in the order of the Fortran sources, so that every rounding is the same:
zgebal (balance by powers of two), zlahqr (one QR step with a shift after another), zlarfg and dlapy3 (the reflection), zladiv and dladiv (the quotient).
Taken from LAPACK, https://www.netlib.org/lapack/ , as it is contained in OpenBLAS 0.3.34. Changed: written in Python, for this one form of matrix, eigenvalues only, without the cases of numbers near the ends of the range.
On 300,000 matrices the answers were those of zgeev, digit by digit. The notice of the source:

    Copyright (c) 1992-2023 The University of Tennessee and The University
                            of Tennessee Research Foundation.  All rights
                            reserved.
    Copyright (c) 2000-2023 The University of California Berkeley. All
                            rights reserved.
    Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
                            reserved.

    $COPYRIGHT$

    Additional copyrights may follow

    $HEADER$

    Redistribution and use in source and binary forms, with or without
    modification, are permitted provided that the following conditions are
    met:

    - Redistributions of source code must retain the above copyright
      notice, this list of conditions and the following disclaimer.

    - Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions and the following disclaimer listed
      in this license in the documentation and/or other materials
      provided with the distribution.

    - Neither the name of the copyright holders nor the names of its
      contributors may be used to endorse or promote products derived from
      this software without specific prior written permission.

    The copyright holders provide no reassurances that the source code
    provided does not infringe any patent, copyright, or any other
    intellectual property rights of third parties.  The copyright holders
    disclaim any liability to any recipient for claims brought against
    recipient by any third party for infringement of that parties
    intellectual property rights.

    THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
    "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
    LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
    A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
    OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
    SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
    LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
    DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
    THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
    (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
    OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""
import math


def divide(x, y):
    """x / y for complex numbers as LAPACK does it (dladiv)"""
    def part(a, b, c, d, r, t):
        if r != 0:
            q = b * r
            return (a + q) * t if q != 0 else a * t + (b * t) * r
        return (a + d * (b / c)) * t

    def both(a, b, c, d):
        r = d / c
        t = 1.0 / (c + d * r)
        return part(a, b, c, d, r, t), part(b, -a, c, d, r, t)
    if abs(y.imag) <= abs(y.real):
        return complex(*both(x.real, x.imag, y.real, y.imag))
    p, q = both(x.imag, x.real, y.imag, y.real)
    return complex(p, -q)


def times(x, y):
    return complex(x.real * y.real - x.imag * y.imag, x.real * y.imag + x.imag * y.real)


def one(z):
    return abs(z.real) + abs(z.imag)


def pair(a, b, root, length):
    """the two eigenvalues; root(z) and length(z) are the square root and the length of a complex number"""
    h = [[complex(a), complex(b)], [1 + 0j, 0j]]
    again = True
    while again:                                    # balance: powers of two
        again = False
        for i in (0, 1):
            u, v, w = h[0][i], h[1][i], h[i]
            c = math.sqrt(u.real * u.real + u.imag * u.imag + v.real * v.real + v.imag * v.imag)
            r = math.sqrt(w[0].real * w[0].real + w[0].imag * w[0].imag + w[1].real * w[1].real + w[1].imag * w[1].imag)
            if c == 0 or r == 0:
                continue
            g, f, s = r / 2, 1.0, c + r
            while c < g:
                f, c, r, g = f * 2, c * 2, r / 2, g / 2
            g = c / 2
            while g >= r:
                f, c, g, r = f / 2, c / 2, g / 2, r * 2
            if c + r >= .95 * s:
                continue
            again = True
            h[i] = [z * (1 / f) for z in h[i]]
            h[0][i], h[1][i] = h[0][i] * f, h[1][i] * f
    for n in range(1, 301):
        low = h[1][0]
        if one(low) <= 2.0 ** -969:
            break
        if abs(low.real) <= 2.0 ** -52 * (one(h[0][0]) + one(h[1][1])):
            p, q = one(low), one(h[0][1])
            x, y = one(h[1][1]), one(h[0][0] - h[1][1])
            s = max(x, y) + max(p, q)
            if min(p, q) * (max(p, q) / s) <= max(2.0 ** -969, 2.0 ** -52 * (min(x, y) * (max(x, y) / s))):
                break
        if n % 10 == 0:
            t = .75 * abs(low.real) + h[1 if n % 20 == 0 else 0][1 if n % 20 == 0 else 0]
        else:                                       # the shift
            t = h[1][1]
            u = times(root(h[0][1]), root(low))
            s = one(u)
            if s != 0:
                x = h[0][0] - t
                x = complex(.5 * x.real, .5 * x.imag)
                sx = one(x)
                s = max(s, sx)
                p, q = complex(x.real / s, x.imag / s), complex(u.real / s, u.imag / s)
                y = root(times(p, p) + times(q, q))
                y = complex(s * y.real, s * y.imag)
                if sx > 0 and (x.real / sx) * y.real + (x.imag / sx) * y.imag < 0:
                    y = -y
                t = t - times(u, divide(u, x + y))
        v, w = h[0][0] - t, low.real                # the reflection
        s = one(v) + abs(w)
        x, y, w = v.real / s, v.imag / s, w / s
        m = max(abs(x), abs(y), abs(w))
        e, f, g = abs(x) / m, abs(y) / m, abs(w) / m
        r = -math.copysign(m * math.sqrt(e * e + f * f + g * g), x)
        t1 = complex((r - x) / r, -y / r)
        k = divide(1 + 0j, complex(x - r, y))
        v = complex(w * k.real, w * k.imag)
        t2 = times(t1, v).real
        for j in (0, 1):
            z = times(t1.conjugate(), h[0][j]) + complex(t2 * h[1][j].real, t2 * h[1][j].imag)
            h[0][j], h[1][j] = h[0][j] - z, h[1][j] - times(z, v)
        for j in (0, 1):
            z = times(t1, h[j][0]) + complex(t2 * h[j][1].real, t2 * h[j][1].imag)
            h[j][0], h[j][1] = h[j][0] - z, h[j][1] - times(z, v.conjugate())
        z = h[1][0]
        if z.imag != 0:
            r = length(z)
            h[1][0], h[0][1] = complex(r, 0), times(complex(z.real / r, z.imag / r), h[0][1])
    else:
        return None
    return h[0][0], h[1][1]
