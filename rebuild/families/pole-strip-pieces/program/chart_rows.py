"""Rows of a chart as a straight-line program; dyadic coefficients of a float polynomial."""
import importlib.util
import json
import os
import sys
import time
import numpy as np
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import row_exact as X
import twin_groups as XT
import twin_numbers as MT
SDATA = 64
T0 = time.time()

def log(*a):
    print('%7.1f' % (time.time() - T0), *a, flush=True)

def dyr(v, S=SDATA):
    return int(round(v * 2 ** S))

class Prog:

    def __init__(self):
        self.ins = []
        self.cache = {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def var(self, i):
        return self.emit(('var', i))

    def cst(self, kr, ki=0):
        key = ('cst', kr, ki)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def add(self, a, b):
        return self.emit(('add', a, b))

    def sub(self, a, b):
        return self.emit(('sub', a, b))

    def mul(self, a, b):
        return self.emit(('mul', a, b))

    def neg(self, a):
        return self.emit(('neg', a))

    def kmul(self, a, kr, ki=0):
        return self.emit(('kmul', a, kr, ki))

    def cstD(self, kr, ki, e):
        key = ('cstD', kr, ki, e)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def scale2(self, a, e):
        if e == 0:
            return a
        if e > 0:
            return self.kmul(a, 2 ** e, 0)
        return self.mul(self.cstD(1, 0, -e), a)

def dyadic_of(c):
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return (nr * (2 ** e // dr), ni * (2 ** e // di), e)

class Reg:
    __slots__ = ('P', 'i')

    def __init__(self, P, i):
        self.P = P
        self.i = i

    def _c(self, o):
        if isinstance(o, Reg):
            return o.i
        kr, ki, e = dyadic_of(o)
        return self.P.cst(kr, ki) if e == 0 else self.P.cstD(kr, ki, e)

    def __add__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self.i, self._c(o)))

    def __radd__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self._c(o), self.i))

    def __sub__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.sub(self.i, self._c(o)))

    def __rsub__(self, o):
        return Reg(self.P, self.P.sub(self._c(o), self.i))

    def __mul__(self, o):
        if not isinstance(o, Reg):
            if o == 1:
                return self
            kr, ki, e = dyadic_of(o)
            if e == 0:
                return Reg(self.P, self.P.kmul(self.i, kr, ki))
            return Reg(self.P, self.P.mul(self.P.cstD(kr, ki, e), self.i))
        return Reg(self.P, self.P.mul(self.i, o.i))
    __rmul__ = __mul__

    def __neg__(self):
        return Reg(self.P, self.P.neg(self.i))

    def __pos__(self):
        return self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r

def rmap(nin, base, inp, r):
    return inp(r) if r < nin else base + (r - nin)

def relocIns(nin, base, inp, t):
    op = t[0]
    rm = lambda r: rmap(nin, base, inp, r)
    if op in ('var', 'cst', 'cstD'):
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, rm(t[1]), rm(t[2]))
    if op == 'neg':
        return ('neg', rm(t[1]))
    if op == 'kmul':
        return ('kmul', rm(t[1]), t[2], t[3])
    if op == 'pow':
        return ('pow', rm(t[1]), t[2])
    raise ValueError(t)

def varsP(n):
    return [('var', i) for i in range(n)]

def opsBelow(n, t):
    op = t[0]
    if op == 'var':
        return False
    if op in ('cst', 'cstD'):
        return True
    if op in ('add', 'sub', 'mul'):
        return t[1] < n and t[2] < n
    return t[1] < n

def wfB(nin, body):
    return all((opsBelow(nin + k, t) for k, t in enumerate(body)))

def chart_body(RM, N):
    P = Prog()
    x = [Reg(P, P.var(a)) for a in range(N)]
    p = [Reg(P, P.var(N + b)) for b in range(3)]
    rows = RM.rows(x, p)
    assert len(rows) == N
    outB = []
    for i, r_ in enumerate(rows):
        if not isinstance(r_, Reg):
            raise ValueError('row %d is a constant' % i)
        outB.append(r_.i)
    body = P.ins[N + 3:]
    assert P.ins[:N + 3] == [('var', a) for a in range(N + 3)]
    assert wfB(N + 3, body), 'chart body not well formed'
    assert all((o < N + 3 + len(body) for o in outB))
    return (body, outB)

def monos3(D):
    return X.monos(D)

def dy_poly(coef):
    re = {}
    im = {}
    ex = {}
    for t, c in coef.items():
        cr, ci = (dyr(c.real), dyr(c.imag))
        if cr:
            re[t] = cr
        if ci:
            im[t] = ci
        ex[t] = complex(cr, ci) / 2.0 ** SDATA
    return (re, im, ex)

def load_rows(path):
    spec = importlib.util.spec_from_file_location('pk2_rows_module', path)
    RM = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RM)
    return RM
