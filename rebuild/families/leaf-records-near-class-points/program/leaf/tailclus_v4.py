import os
import sys
import json
import time
import argparse
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/d3lean/ptm')
sys.path.insert(0, S_ + '/b1b2/pin')
import ptm_ref_v1 as R
from ptm_pp_gen_v1 import System, newton
import pzclus_v1_pin as PZ
mp.mp.dps = 40
W3 = mp.mpc(-0.5, mp.sqrt(3) / 2)
C0 = [0, 0]

def masses(s, h):
    a = s * s
    return (a, (1 - a) * (1 + h) / 2, (1 - a) * (1 - h) / 2)

def zeta_of(s, h, T):
    m1, m2, m3 = masses(s, h)
    rho = (T - 1j) / (T + 1j)
    return (m2 ** 3 + m3 ** 3 * rho ** 2) / (3 * m1 * m2 ** 2)

def B2_point(s):
    a = s * s
    h = a * (1 - 3 * a) / ((1 - a) * (2 - 3 * a))
    m1, m2, m3 = masses(s, h)
    r2 = -((m1 + W3 * m2) / m3) ** 3
    th = mp.arg(r2) / 2
    for k in (0, 1):
        rho = mp.exp(1j * (th + k * mp.pi))
        T = 1j * (1 + rho) / (1 - rho)
        if abs(mp.im(T)) < 1e-30 and 0 < mp.re(T) <= 1:
            return (h, mp.re(T))
    raise ValueError('no B2')

def solve_hT(s, zt, h0, T0):
    f = lambda h, T: [mp.re(zeta_of(s, h, T) - zt), mp.im(zeta_of(s, h, T) - zt)]
    h, T = mp.findroot(f, (h0, T0))
    return (h, T)

def dyad(v, bits=30):
    return Fr(int(mp.nint(v * 2 ** bits)), 2 ** bits)

class TailBox:

    def __init__(self, sc, rs, hc, rh, Tc, rT):
        self.sc, self.rs, self.hc, self.rh, self.Tc, self.rT = (sc, rs, hc, rh, Tc, rT)

    def pins(self, ly):
        ONE = ly.ONE
        out = []
        for i, (c, r) in enumerate(((self.sc, self.rs), (self.hc, self.rh), (self.Tc, self.rT))):
            cc, rr = (c * ONE, r * ONE)
            assert cc.denominator == 1 and rr.denominator == 1, 'pins must be dyadic'
            co = {(0, 0, 0): int(cc)}
            if rr:
                e = [0, 0, 0]
                e[i] = 1
                co[tuple(e)] = int(rr)
            out.append(R.cm_mk(ly, ly.pack(co), 0)[0])
        return out

    def fpins(self, Z0, Z1, Z2):
        return [np.asarray(float(self.sc) + float(self.rs) * Z0, dtype=complex), np.asarray(float(self.hc) + float(self.rh) * Z1, dtype=complex), np.asarray(float(self.Tc) + float(self.rT) * Z2, dtype=complex)]

def c0_node(Bd):
    return Bd.cst(C0[0] * (Bd.ONE >> 20), C0[1] * (Bd.ONE >> 20))

def base_nodes(Bd):
    s, h, T = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    half = Bd.cst(Bd.ONE // 2, 0)
    one = Bd.one()
    m1 = Bd.mul(s, s)
    om = Bd.sub(one, m1)
    m2 = Bd.mul(Bd.mul(om, Bd.add(one, h)), half)
    m3 = Bd.mul(Bd.mul(om, Bd.sub(one, h)), half)
    Tp = Bd.add(T, Bd.cst(0, Bd.ONE))
    Tm = Bd.sub(T, Bd.cst(0, Bd.ONE))
    return (m1, m2, m3, Tp, Tm)

def group_rows(Bd):
    m1, m2, m3, Tp, Tm = base_nodes(Bd)
    S, P, a3, b3 = (Bd.fv(j) for j in range(4))
    Rg = PZ.Ring(Bd, S, P)
    u2 = Rg.add(Rg.sc(c0_node(Bd)), Rg.gen())
    u3 = PZ.RB(a3, b3)
    sc = Rg.sc
    eqA = Rg.add(Rg.add(sc(Bd.mul(m1, Tp)), Rg.mul(sc(Bd.mul(m2, Tp)), u2)), Rg.mul(sc(Bd.mul(m3, Tm)), u3))
    U2 = Rg.mul(u2, u2)
    U3 = Rg.mul(u3, u3)
    eqB = Rg.add(Rg.add(Rg.mul(sc(m1), Rg.mul(U2, U3)), Rg.mul(sc(m2), U3)), Rg.mul(sc(m3), U2))
    nz = lambda x: PZ.nz(Bd, x)
    return [nz(eqA.a), nz(eqA.b), nz(eqB.a), nz(eqB.b)]

def hform_ring(Rg, q, X):
    one = Rg.sc(Rg.Bd.one())
    mul, add, sub = (Rg.mul, Rg.add, Rg.sub)
    sq = lambda e: mul(e, e)
    cube = lambda e: mul(sq(e), e)
    m1, m2, m3 = (Rg.sc(q['m1']), Rg.sc(q['m2']), Rg.sc(q['m3']))
    a_, b_ = (sq(q['u2']), sq(q['u3']))
    x, y, h12, h13, h23 = X
    x2, y2 = (sq(x), sq(y))
    G = add(mul(b_, add(mul(m1, a_), mul(m2, cube(x)))), mul(mul(m3, cube(y)), a_))
    F2 = sub(mul(mul(sq(h12), sub(a_, one)), sub(x2, a_)), a_)
    F3 = sub(mul(mul(sq(h13), sub(b_, one)), sub(y2, b_)), b_)
    F4 = sub(mul(mul(sq(h23), sub(b_, a_)), sub(mul(a_, y2), mul(b_, x2))), mul(a_, b_))
    a2, b2 = (sq(a_), sq(b_))
    F5 = sub(sub(mul(mul(cube(h12), x), sub(a2, x2)), mul(mul(cube(h13), y), sub(b2, y2))), mul(mul(mul(cube(h23), x), y), sub(mul(a2, y2), mul(b2, x2))))
    return [G, F2, F3, F4, F5]

def far_rows_scaled(rexp, cexp):

    def fn(Bd):
        m1, m2, m3, Tp, Tm = base_nodes(Bd)
        S, P, a3, b3 = (Bd.pv(k) for k in range(3, 7))
        Rg = PZ.Ring(Bd, S, P)
        q = dict(m1=m1, m2=m2, m3=m3, u2=Rg.add(Rg.sc(c0_node(Bd)), Rg.gen()), u3=PZ.RB(a3, b3))

        def sc(node, e):
            if e == 0:
                return node
            if e > 0:
                return Bd.smul(1 << e, node)
            return Bd.mul(Bd.cst(Bd.ONE >> -e, 0), node)
        fz = [sc(Bd.fv(j), cexp[j]) for j in range(10)]
        X = [PZ.RB(fz[2 * k], fz[2 * k + 1]) for k in range(5)]
        out = []
        for e in hform_ring(Rg, q, X):
            out += [PZ.nz(Bd, e.a), PZ.nz(Bd, e.b)]
        return [sc(o, rexp[i]) for i, o in enumerate(out)]
    return fn
far_rows = far_rows_scaled([0] * 10, [0] * 10)

def equilibrate(J, iters=8):
    import math
    A = np.abs(np.asarray(J, dtype=complex))
    n = A.shape[0]
    r = np.zeros(n)
    c = np.zeros(n)
    for _ in range(iters):
        B = A * np.exp2(r)[:, None] * np.exp2(c)[None, :]
        r -= np.log2(np.maximum(B.max(axis=1), 1e-300))
        B = A * np.exp2(r)[:, None] * np.exp2(c)[None, :]
        c -= np.log2(np.maximum(B.max(axis=0), 1e-300))
    ri = [int(round(v)) for v in r]
    ci = [int(round(v)) for v in c]
    B = A * np.exp2(ri)[:, None] * np.exp2(ci)[None, :]
    return (ri, ci, float(np.linalg.cond(B)))

def fib_scalar_rows(Bd):
    m1, m2, m3, Tp, Tm = base_nodes(Bd)
    Rg = PZ.Ring(Bd, None, None)
    q = dict(m1=m1, m2=m2, m3=m3, u2=PZ.RB(Bd.pv(3)), u3=PZ.RB(Bd.pv(4)))
    X = [PZ.RB(Bd.fv(k)) for k in range(5)]
    return [e.a for e in PZ.far_rows_ring(Rg, q, X)]
