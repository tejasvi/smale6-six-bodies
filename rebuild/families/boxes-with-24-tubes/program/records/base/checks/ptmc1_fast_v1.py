#!/usr/bin/env python3
"""ptmc1_fast_v1: the exact mirror of the kernel tests with its packed products done in products.c.

    install()

replaces, in place, in the base module ptmc1_base_v1 the functions mul, l1N, mkOk1, mk, evalP and in ptmc1_rb_v1 the functions rowCheckF and tubeOuts by versions that
give the same whole numbers. A packed polynomial of order 8 in three letters is a number of 0.4 million bits with 165 coefficients in 2,313 places; the kernel multiplies such numbers,
products.c multiplies the coefficients. Where a coefficient is out of its range (100 bits) or a guard fails, the step is done by the base module itself."""
import ctypes
import importlib
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
from steps import library  # noqa: E402

_B = _RB = None
ORIG = {}


class Far(Exception):
    """a number that products.c does not take"""


class CM(tuple):
    """a complex model (re, im, L, e) that keeps its unpacked form beside it"""


class _C:
    def __init__(self, ly):
        self.size, self.n = ly.s // 8, ly.s // 8 * ly.NKpos
        self.usable = ly.n == 3 and ly.s % 8 == 0 and ly.d <= 10 and ly.s <= 248
        self.lib = library()
        self.model = self.lib.size_of_model()
        self.zero = ly.BIASKF.to_bytes(self.n, 'little') if self.usable else b''
        self.buf = [ctypes.create_string_buffer(self.n) for _ in range(2)] + [ctypes.create_string_buffer(64)]


def _consts(ly):
    c = ly.__dict__.get('_fc')
    if c is None:
        c = ly.__dict__['_fc'] = _C(ly)
    return c


def _biased(ly, c, P):
    if P == 0:
        return c.zero
    v = P + ly.BIASKF
    if v < 0 or v >> ly.TOPK or not c.usable:
        raise Far
    return v.to_bytes(c.n, 'little')


def _model(ly, c, a):
    m = getattr(a, 'model', None)
    if m is None:
        m = ctypes.create_string_buffer(c.model)
        if c.lib.unpack(ly.d, c.size, _biased(ly, c, a[0]), _biased(ly, c, a[1]), m):
            raise Far
        if type(a) is CM:
            a.model = m
    return m


def mul(ly, a, b):
    if (a[2] + 1) * (b[2] + 1) >= ly.HALF:
        return ORIG['B', 'mul'](ly, a, b)
    c = _consts(ly)
    re, im, sums = c.buf
    try:
        if c.lib.product(ly.d, c.size, ly.SC, _model(ly, c, a), _model(ly, c, b), re, im, sums):
            raise Far
    except Far:
        return ORIG['B', 'mul'](ly, a, b)
    T, nk2 = a[3] * (b[2] + b[3]) + b[3] * a[2], ly.NK + ly.NK
    s = sums.raw
    return CM((int.from_bytes(re.raw, 'little') - ly.BIASK, int.from_bytes(im.raw, 'little') - ly.BIASK, _B.cdivN(int.from_bytes(s[:32], 'little'), ly.SC) + nk2,
               _B.cdivN(int.from_bytes(s[32:], 'little') + T, ly.SC) + nk2)), True


def _norm(ly, P):
    """the sum of the absolute coefficients; then every coefficient is small and stands at a kept place"""
    c = _consts(ly)
    s = c.buf[2]
    if c.lib.norm(ly.d, c.size, _biased(ly, c, P), s):
        raise Far
    return int.from_bytes(s.raw[:16], 'little')


def l1N(ly, P):
    try:
        return _norm(ly, P)
    except Far:
        return ORIG['B', 'l1N'](ly, P)


def mkOk1(ly, P):
    try:
        _norm(ly, P)
        return True
    except Far:
        return ORIG['B', 'mkOk1'](ly, P)


def mk(ly, re_, im_):
    try:
        return CM((re_, im_, _norm(ly, re_) + _norm(ly, im_), 0)), True
    except Far:
        return ORIG['B', 'mk'](ly, re_, im_)


def evalP(ly, prog, fins, pins, seeds):
    """as in the base module; the results keep their unpacked forms, because most of them are factors several times"""
    B, res, ok = _B, [], True
    fins, pins = [CM(x) if type(x) is not CM else x for x in fins], [CM(x) if type(x) is not CM else x for x in pins]
    zero = CM(B.ZERO)

    def getB(x):
        i = len(res) - 1 - (x - 1 if x >= 1 else 0)
        return res[i] if 0 <= i < len(res) else zero
    for nd in prog:
        t = nd[0]
        if t == 'mul':
            m, g = mul(ly, getB(nd[1]), getB(nd[2]))
            ok = ok and g
        elif t == 'add':
            m = B.add(getB(nd[1]), getB(nd[2]))
        elif t == 'sub':
            m = B.sub(getB(nd[1]), getB(nd[2]))
        elif t == 'neg':
            m = B.neg(getB(nd[1]))
        elif t == 'smul':
            m = B.smul(nd[1], getB(nd[2]))
        elif t == 'cst':
            m = B.cst(nd[1], nd[2])
        elif t == 'fv':
            m = fins[nd[1]] if nd[1] < len(fins) else zero
        elif t == 'pv':
            m = pins[nd[1]] if nd[1] < len(pins) else zero
        elif t == 'bv':
            m = B.bvar(ly, nd[1])
        elif t == 'rcp':
            m, g = B.rcp(ly, getB(nd[1]), seeds[nd[2]] if nd[2] < len(seeds) else zero)
            ok = ok and g
        elif t == 'norm':
            m, g = B.norm(ly, getB(nd[1]))
            ok = ok and g
        else:
            raise ValueError(nd)
        res.append(m if type(m) is CM else CM(m))
    return res, ok


def _hi_of_row(ly, x0, row, v):
    """(sum of the absolute coefficients of x0 + sum of row[k] v[k], with the errors), divided by 2^SC, and the guard"""
    c, s, e = _consts(ly), x0[2], x0[3]
    for p, q in zip(row, v):
        s += p[2] * q[2]
        e += p[3] * (q[2] + q[3]) + q[3] * p[2]
    if s < ly.HALF and abs(x0[0]) < 1 << 126 and x0[1] == 0:
        try:
            n = min(len(row), len(v))
            P = ctypes.c_void_p * n
            a, b, t = [_model(ly, c, x) for x in row[:n]], [_model(ly, c, x) for x in v[:n]], c.buf[2]
            if not c.lib.row(ly.d, n, x0[0].to_bytes(16, 'little', signed=True), P(*[ctypes.addressof(x) for x in a]), P(*[ctypes.addressof(x) for x in b]), t):
                return _B.cdivN(int.from_bytes(t.raw[:32], 'little') + e, ly.SC), True
        except Far:
            pass
    return ORIG['RB', 'xhi'](ly, _RB.dotX(x0, row, v))


def rowCheckF(ly, Fc, Jt, rad, Yi, i, diag=None):
    rh, g0 = _hi_of_row(ly, (0, 0, 0, 0), Yi, Fc)
    bs, gb = 0, True
    for j in range(len(rad)):
        bj, g = _hi_of_row(ly, _RB.xdel(ly, i, j), Yi, [row[j] if j < len(row) else _B.ZERO for row in Jt])
        bs += bj * rad[j]
        gb = gb and g
    radi = rad[i] if i < len(rad) else 0
    ok = g0 and gb and (rh * ly.ONE + bs < radi * ly.ONE)
    if diag is not None:
        diag.append(('rowF', i, rh, bs, radi * ly.ONE, g0, gb))
    return ok


def tubeOuts(ly, Pg, O, cenD, rad, ps, seedD):
    outs, g = ORIG['RB', 'tubeOuts'](ly, Pg, O, cenD, rad, ps, seedD)
    return [tuple(x) for x in outs], g


def install(B=None, RB=None):
    """patch the base module B and the rb module RB in place (defaults: ptmc1_base_v1, ptmc1_rb_v1)"""
    global _B, _RB
    _B, _RB = B or importlib.import_module('ptmc1_base_v1'), RB or importlib.import_module('ptmc1_rb_v1')
    for mod, m, new in (('B', _B, dict(mul=mul, l1N=l1N, mkOk1=mkOk1, mk=mk, evalP=evalP)), ('RB', _RB, dict(rowCheckF=rowCheckF, tubeOuts=tubeOuts, xhi=_RB.xhi))):
        for nm, f in new.items():
            ORIG.setdefault((mod, nm), getattr(m, nm))
            setattr(m, nm, f)
    return _B, _RB
