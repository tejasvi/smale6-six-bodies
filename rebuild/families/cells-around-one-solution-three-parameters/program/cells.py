#!/usr/bin/env python3
# cells.py: the numbers of one cell: from the box of the three parameters and a start point to the polynomial centre
# (degree 6) and the polynomial approximate inverse (degree 4) that stand in the Lean text.  Double precision; the
# result depends on the last digits of the linear algebra library, see README.md.
import importlib.util
import os
import numpy as np

N = 10                          # unknowns of a chart
DEGREE_C, DEGREE_Y = 6, 4       # degrees of the centre and of the inverse
SCALE = 2.0 ** 64               # numbers are written as whole multiples of 2^-64


# ------------------------------------------------------------------ a chart as a list of steps + - *

class Steps:
    """the equations of a chart written once as a list of additions, subtractions and multiplications"""
    def __init__(self):
        self.ins, self.known = [], {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def constant(self, key):
        if key not in self.known:
            self.known[key] = self.emit(key)
        return self.known[key]


def dyadic(c):
    """(a, b, e) with c = (a + i b) / 2^e"""
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Value:
    __slots__ = ('p', 'i')

    def __init__(self, p, i):
        self.p, self.i = p, i

    def index(self, o):
        if isinstance(o, Value):
            return o.i
        a, b, e = dyadic(o)
        return self.p.constant(('cst', a, b) if e == 0 else ('cstD', a, b, e))

    def __add__(self, o):
        if not isinstance(o, Value) and o == 0:
            return self
        return Value(self.p, self.p.emit(('add', self.i, self.index(o))))

    def __radd__(self, o):
        if not isinstance(o, Value) and o == 0:
            return self
        return Value(self.p, self.p.emit(('add', self.index(o), self.i)))

    def __sub__(self, o):
        if not isinstance(o, Value) and o == 0:
            return self
        return Value(self.p, self.p.emit(('sub', self.i, self.index(o))))

    def __rsub__(self, o):
        return Value(self.p, self.p.emit(('sub', self.index(o), self.i)))

    def __mul__(self, o):
        if not isinstance(o, Value):
            if o == 1:
                return self
            a, b, e = dyadic(o)
            if e == 0:
                return Value(self.p, self.p.emit(('kmul', self.i, a, b)))
            return Value(self.p, self.p.emit(('mul', self.p.constant(('cstD', a, b, e)), self.i)))
        return Value(self.p, self.p.emit(('mul', self.i, o.i)))
    __rmul__ = __mul__

    def __neg__(self):
        return Value(self.p, self.p.emit(('neg', self.i)))

    def __pos__(self):
        return self

    def __pow__(self, n):
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


def run(ins, env, nu, batch):
    """values and derivatives (after the first nu inputs) of every step, for a batch of points"""
    regs, grads = [], []
    zero = np.zeros((batch, nu), dtype=complex)
    for t in ins:
        op = t[0]
        if op == 'var':
            v = np.broadcast_to(np.asarray(env[t[1]], dtype=complex), (batch,))
            if t[1] < nu:
                g = np.zeros((batch, nu), dtype=complex)
                g[:, t[1]] = 1.0
            else:
                g = zero
        elif op == 'cst':
            v, g = np.full(batch, complex(t[1], t[2])), zero
        elif op == 'cstD':
            v, g = np.full(batch, complex(t[1], t[2]) / 2.0 ** t[3]), zero
        elif op == 'add':
            v, g = regs[t[1]] + regs[t[2]], grads[t[1]] + grads[t[2]]
        elif op == 'sub':
            v, g = regs[t[1]] - regs[t[2]], grads[t[1]] - grads[t[2]]
        elif op == 'mul':
            a, b = regs[t[1]], regs[t[2]]
            v = a * b
            g = grads[t[1]] * b[:, None] + a[:, None] * grads[t[2]]
        elif op == 'neg':
            v, g = -regs[t[1]], -grads[t[1]]
        else:
            c = complex(t[2], t[3])
            v, g = c * regs[t[1]], c * grads[t[1]]
        regs.append(v)
        grads.append(g)
    return regs, grads


class Chart:
    """the ten equations of a chart in ten complex unknowns x and three real parameters p"""
    def __init__(self, name):
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'charts', name + '.py')
        spec = importlib.util.spec_from_file_location('chart_' + name, path)
        chart = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(chart)
        p = Steps()
        inputs = [Value(p, p.emit(('var', a))) for a in range(N + 3)]
        self.out = [r.i for r in chart.rows(inputs[:N], inputs[N:])]
        self.ins = p.ins

    def values(self, x, p):
        regs, grads = run(self.ins, [x[:, j] for j in range(N)] + [p[:, b].astype(complex) for b in range(3)], N, x.shape[0])
        return np.stack([regs[o] for o in self.out], 1), np.stack([grads[o] for o in self.out], 1)

    def newton(self, x, p, steps=25):
        x = x.copy()
        for _ in range(steps):
            f, jac = self.values(x, p)
            dx = np.linalg.solve(jac, f[..., None])[..., 0]
            x = x - dx
            if np.all(np.max(np.abs(dx), 1) <= 1e-14 * np.maximum(1.0, np.max(np.abs(x), 1))):
                break
            if not np.all(np.isfinite(x)):
                break
        return x, self.values(x, p)[1]


# ------------------------------------------------------------------ the fit over 9 x 9 x 9 points of the box

def fit_order(d):
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def text_order(d):
    return [(g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1)]


MC, MY = fit_order(DEGREE_C), fit_order(DEGREE_Y)
PC, PY = [MC.index(m) for m in text_order(DEGREE_C)], [MY.index(m) for m in text_order(DEGREE_Y)]
_g = np.cos(np.pi * (np.arange(DEGREE_C + 3) + 0.5) / (DEGREE_C + 3))
NODES = np.array([[a, b, c] for a in _g for b in _g for c in _g])
AC = np.array([[u[0] ** m[0] * u[1] ** m[1] * u[2] ** m[2] for m in MC] for u in NODES])
AY = np.array([[u[0] ** m[0] * u[1] ** m[1] * u[2] ** m[2] for m in MY] for u in NODES])


def whole(v):
    """whole multiples of 2^-64 (as doubles, exact)"""
    return np.rint(v * SCALE) + 0.0


def cell(chart, lo, hi, start):
    """box lo..hi (exact fractions), start: ten complex numbers near the zero at the middle of the box.
    Result: centre (10, 2, 84) and inverse (10, 10, 2, 35), real and imaginary parts, in the order of the text"""
    mid = np.array([float((a + b) / 2) for a, b in zip(lo, hi)])
    half = np.array([float((b - a) / 2) for a, b in zip(lo, hi)])
    z = np.tile(np.array(start, complex), (NODES.shape[0], 1))
    for t in (0.25, 0.5, 0.75, 1.0):
        z, jac = chart.newton(z, mid + half * (t * NODES))
    inv = np.linalg.inv(jac)
    c = np.linalg.lstsq(AC, z, rcond=None)[0][PC]
    y = np.linalg.lstsq(AY, inv.reshape(NODES.shape[0], N * N), rcond=None)[0][PY]
    cen = np.stack([whole(c.real).T, whole(c.imag).T], 1)
    y = np.stack([whole(y.real).T.reshape(N, N, -1), whole(y.imag).T.reshape(N, N, -1)], 2)
    return cen, y
