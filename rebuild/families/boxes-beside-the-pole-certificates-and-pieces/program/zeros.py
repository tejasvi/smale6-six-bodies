# NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
# (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
# Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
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
"""Zeros of the charts, followed from their start values.

A chart has seven equations in seven unknowns z_0 .. z_6 and three parameters p = (w^k, q^3, t); the equations stand in
data/charts.json as trees of sums, differences, products and constants (constants in units of 2^-80).  A box of the
parameters is written with six fractions: w0 w1 q0 q1 t0 t1.

The last binary digits of a zero go into the certificates.  So every step in double precision is written here in the order in which
the numerical library took it that made the files first (numbers.c has the linear systems): then they are the same on every machine.
"""
import json
from fractions import Fraction

from numbers_c import size, solve

UNIT = float(2 ** 80)


class Charts:
    def __init__(self, path):
        with open(path) as f:
            self.charts = json.load(f)
        self.functions = {}

    def rows(self, chart):
        return self.charts[chart]['rows']

    def power(self, chart):
        return int(self.charts[chart]['power'])

    def function(self, chart):
        """the seven rows as one Python function of p_0, p_1, p_2, z_0 .. z_6; equal parts are computed once"""
        if chart not in self.functions:
            constants, lines, names = [], [], {}

            def name(tree):
                key = json.dumps(tree)
                if key not in names:
                    op, r = tree[0], 'v%d' % len(names)
                    if op == 'var':
                        r = 'x%d' % tree[1]
                    elif op == 'cst':
                        constants.append('%s = complex(%r, %r)' % (r, tree[1] / UNIT, tree[2] / UNIT))
                    else:
                        a = [name(x) for x in tree[1:]]
                        r = 'v%d' % len(names)
                        lines.append('    %s = %s' % (r, '-' + a[0] if op == 'neg' else {'add': ' + ', 'sub': ' - ', 'mul': ' * '}[op].join(a)))
                    names[key] = r
                return names[key]
            out = [name(r) for r in self.rows(chart)]
            space = {}
            exec('\n'.join(constants + ['def f(%s):' % ', '.join('x%d' % i for i in range(10))] + lines + ['    return (%s)' % ', '.join(out)]), space)
            self.functions[chart] = space['f']
        return self.functions[chart]


def box(text):
    return tuple(Fraction(x) for x in text.split())


def middle_and_half(cell, k):
    """middle and half width of the box in the parameters p, the half width a little larger than the exact one"""
    w0, w1, q0, q1, t0, t1 = cell
    low, high = [w0 ** k, q0 ** 3, t0], [w1 ** k, q1 ** 3, t1]
    p = [float((a + b) / 2) for a, b in zip(low, high)]
    h = [float((b - a) / 2) * (1 + 2.0 ** -20) + 2.0 ** -50 for a, b in zip(low, high)]
    return p, h


def over(z, x):
    """z / x for a real x: the product with 1 / x"""
    r = 1.0 / x
    return complex(z.real * r, z.imag * r)


def quotient(a, b):
    """a / b by the larger part of b"""
    if abs(b.real) >= abs(b.imag):
        q = b.imag / b.real
        r = 1.0 / (b.real + b.imag * q)
        return complex((a.real + a.imag * q) * r, (a.imag - a.real * q) * r)
    q = b.real / b.imag
    r = 1.0 / (b.imag + b.real * q)
    return complex((a.real * q + a.imag) * r, (a.imag * q - a.real) * r)


def finite(z):
    return all(x - x == 0 for v in z for x in (v.real, v.imag))


class Zeros:
    def __init__(self, charts, starts):
        """charts: Charts; starts: {'cell': box of the start values, 'zeros': {chart: {number: seven pairs re, im}}}"""
        self.charts, self.starts, self.memory = charts, starts, {}

    def point(self, chart, cell):
        return middle_and_half(cell, self.charts.power(chart))[0]

    def newton(self, form, chart, z, p, steps=12):
        """Newton's method with difference quotients; form: order of the steps in the linear systems"""
        f, change = self.charts.function(chart), float('inf')
        for _ in range(steps):
            columns = []
            for j in range(7):
                h = 1e-7 * max(1.0, size(z[j]))
                a, b = list(z), list(z)
                a[j] += h
                b[j] -= h
                columns.append([over(u - v, 2 * h) for u, v in zip(f(*p, *a), f(*p, *b))])
            s = solve([columns[j][i] for i in range(7) for j in range(7)], [-v for v in f(*p, *z)], form)
            z = [u + v for u, v in zip(z, s)]
            if not finite(z):
                return z, False
            change = max(size(u) / max(size(v), 1e-300) for u, v in zip(s, z))
            if change < 1e-13:
                break
        return z, change < 1e-9

    def steps(self, form, chart, z, pa, pb, n):
        """from pa to pb in n equal steps"""
        z, good = self.newton(form, chart, z, pa)
        for k in range(1, n + 1):
            z, g = self.newton(form, chart, z, [a + (b - a) * k / n for a, b in zip(pa, pb)])
            good = good and g
        return z, good

    def track(self, form, chart, z, pa, pb, h=0.1, tol=0.05):
        """from pa to pb with a step length that follows the change of the zero, with linear prediction"""
        z, good = self.newton(form, chart, z, pa)
        if not good:
            return z, False
        s, dz = 0.0, None
        while s < 1:
            h = min(h, 1 - s)
            g = [u + complex(v.real * h, v.imag * h) for u, v in zip(z, dz)] if dz else z
            y, o = self.newton(form, chart, g, [a + (b - a) * (s + h) for a, b in zip(pa, pb)], 8)
            far = lambda x: max(size(u - v) / (size(u) + size(v) + 1e-3) for u, v in zip(y, x)) if o else 9.0
            if o and far(z) < tol and far(g) < 0.4 * tol:
                dz = [over(u - v, h) for u, v in zip(y, z)]
                z = y
                s += h
                h *= 1.6
            else:
                h /= 2
                if h < 2e-5:
                    return z, False
        return z, True

    def start(self, form, way, old, chart, number, cell):
        """the zero `number` at the middle of a cell.  way: 'round' = down to t = .865, across, up; 'straight'; 'steps' = 40 equal steps"""
        key = (form, way, old, chart, number, cell)
        if key not in self.memory:
            if len(self.memory) > 2000:
                self.memory.clear()
            z = [complex(*x) for x in self.starts['zeros'][old][str(number)]]
            a, b = self.point(old, box(self.starts['cell'])), self.point(old, cell)
            if way == 'steps':
                z, good = self.steps(form, old, z, a, b, 40)
            else:
                low = min(0.865, b[2], a[2])
                points, good = [a, [a[0], a[1], low], [b[0], b[1], low], b] if way == 'round' else [a, b], True
                for u, v in zip(points, points[1:]):
                    if good:
                        z, good = self.track(form, old, z, u, v)
            if good and chart != old:
                if (old, chart) != ('PFe', 'PFeB2'):
                    raise ValueError('no way from chart %s to chart %s' % (old, chart))
                z = z[:5] + [quotient(z[5], z[3]), quotient(z[6], z[3])]         # the same solution in the unknowns of the other chart
                z, good = self.newton(form, chart, z, self.point(chart, cell))
            if not good:
                raise ArithmeticError('the zero %s %d was lost on the way to %s' % (chart, number, ' '.join(map(str, cell))))
            self.memory[key] = z
        return self.memory[key]

    def follow(self, form, way, old, chart, number, cell, boxes):
        """the zero at the middle of the last one of `boxes`, each of which is a part of the one before"""
        z, at = self.start(form, way, old, chart, number, cell), self.point(chart, cell)
        for b in boxes:
            p = self.point(chart, b)
            z, good = self.steps(form, chart, z, at, p, 6) if way == 'steps' else self.track(form, chart, z, at, p, 0.34)
            if not good:
                raise ArithmeticError('the zero %s %d was lost inside the cell' % (chart, number))
            at = p
        return z
