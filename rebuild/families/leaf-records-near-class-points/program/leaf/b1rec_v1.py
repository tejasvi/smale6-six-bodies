import os
import sys
import json
import time
import argparse
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
sys.path.insert(0, S_ + '/d3np_escape')
sys.path.insert(0, S_ + '/d3lean/d3bulk/kq')
sys.path.insert(1, S_ + '/d3lean/ptm')
import tailclus_v4 as TC
import tailclus_b1_nest_v2 as NV
import esc_np_v1 as E
import ptm_liftk_lean_v1 as LK
import ptm_diff_v1 as DF
from ptm_dsl_v1 import B as Builder
from tailclus_v4 import R, System, newton, PZ
K = 4
NU = 8

def chart_prog(ch, ONE):
    Bd = Builder(ONE, NU)
    t, u2, u3 = (Bd.fv(0), Bd.fv(1), Bd.fv(2))
    Z = [Bd.fv(j) for j in range(3, 8)]
    s, h, T = (Bd.pv(0), Bd.pv(1), Bd.pv(2))
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    one = Bd.one()
    half = Bd.cst(ONE // 2, 0)
    m1 = mul(s, s)
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, h)), half)
    m3 = mul(mul(om, sub(one, h)), half)
    Tp = add(T, Bd.cst(0, ONE))
    Tm = sub(T, Bd.cst(0, ONE))
    t2 = mul(t, t)
    t3 = mul(t2, t)
    a = add(one, t2)
    U2u = mul(u2, u2)
    b = mul(u3, u3)
    R0 = sub(a, U2u)
    eqA = add(add(mul(m1, Tp), mul(mul(m2, Tp), u2)), mul(mul(m3, Tm), u3))
    eqB = add(add(mul(mul(m1, U2u), b), mul(m2, b)), mul(m3, U2u))
    sq = lambda e: mul(e, e)
    cube = lambda e: mul(sq(e), e)
    a2, b2 = (sq(a), sq(b))
    if ch == 'Bp':
        S, rho, G12, G13, G23 = Z
        d6 = sq(t3)
        d9 = mul(d6, t3)
        S2, S3 = (sq(S), cube(S))
        r2, r3 = (sq(rho), cube(rho))
        R1 = add(mul(mul(m2, b), sub(one, mul(d9, S3))), mul(mul(m3, a), sub(r3, mul(d9, S3))))
        R2 = sub(mul(sq(G12), sub(one, mul(mul(a, d6), S2))), a)
        R3 = sub(mul(mul(sq(G13), sub(b, one)), sub(r2, mul(mul(b, d6), S2))), mul(b, r2))
        R4 = sub(mul(mul(sq(G23), sub(b, a)), sub(mul(a, r2), b)), mul(a, b))
        R5 = sub(sub(mul(mul(mul(S, r2), cube(G12)), sub(mul(mul(a2, d6), S2), one)), mul(mul(mul(t3, S), cube(G13)), sub(mul(mul(b2, d6), S2), r2))), mul(mul(cube(G23), r3), sub(mul(a2, r2), b2)))
        tS = mul(t3, S)
        named = dict(xN=one, xD=tS, py=rho, yD=tS, n12=G12, d12=t, n13=G13, d13=one, n23=mul(G23, rho), d23=tS)
    else:
        X, Y, H12, H13, H23 = Z
        X2, Y2 = (sq(X), sq(Y))
        XY = mul(X, Y)
        if ch == 'D':
            R1 = add(mul(mul(m2, b), sub(cube(X), one)), mul(mul(m3, a), sub(cube(Y), one)))
            R2 = sub(mul(sq(H12), sub(X2, a)), a)
            R3 = sub(mul(mul(sq(H13), sub(b, one)), sub(Y2, b)), mul(b, t2))
            R4 = sub(mul(mul(sq(H23), sub(b, a)), sub(mul(a, Y2), mul(b, X2))), mul(a, b))
            R5 = sub(sub(mul(mul(cube(H12), X), sub(a2, X2)), mul(mul(cube(H13), Y), sub(b2, Y2))), mul(t3, mul(mul(cube(H23), XY), sub(mul(a2, Y2), mul(b2, X2)))))
            named = dict(xN=X, xD=one, py=Y, yD=one, n12=mul(H12, X), d12=t, n13=mul(H13, Y), d13=t, n23=mul(H23, XY), d23=one)
        elif ch == 'E':
            R1 = add(mul(mul(m2, b), sub(cube(X), one)), mul(mul(m3, a), sub(cube(Y), one)))
            R2 = sub(mul(sq(H12), sub(X2, a)), a)
            R3 = sub(mul(mul(sq(H13), sub(b, one)), sub(Y2, b)), b)
            R4 = sub(mul(mul(sq(H23), sub(b, a)), sub(mul(a, Y2), mul(b, X2))), mul(mul(a, b), t2))
            R5 = sub(sub(mul(mul(cube(H12), X), sub(a2, X2)), mul(t3, mul(mul(cube(H13), Y), sub(b2, Y2)))), mul(mul(cube(H23), XY), sub(mul(a2, Y2), mul(b2, X2))))
            named = dict(xN=X, xD=one, py=Y, yD=one, n12=mul(H12, X), d12=t, n13=mul(H13, Y), d13=one, n23=mul(H23, XY), d23=t)
        elif ch == 'Z':
            d6 = sq(t3)
            d9 = mul(d6, t3)
            R1 = add(mul(mul(m2, b), sub(mul(d9, cube(X)), one)), mul(mul(m3, a), sub(cube(Y), one)))
            R2 = sub(mul(sq(H12), sub(mul(d6, X2), a)), a)
            R3 = sub(mul(mul(sq(H13), sub(b, one)), sub(Y2, b)), b)
            R4 = sub(mul(mul(sq(H23), sub(b, a)), sub(mul(a, Y2), mul(mul(b, d6), X2))), mul(a, b))
            R5 = sub(sub(mul(mul(cube(H12), X), sub(a2, mul(d6, X2))), mul(mul(cube(H13), Y), sub(b2, Y2))), mul(t3, mul(mul(cube(H23), XY), sub(mul(a2, Y2), mul(mul(b2, d6), X2)))))
            named = dict(xN=mul(t3, X), xD=one, py=Y, yD=one, n12=mul(mul(H12, X), t2), d12=one, n13=mul(H13, Y), d13=one, n23=mul(mul(H23, XY), t3), d23=one)
        else:
            raise ValueError(ch)
    rows = [R0, eqA, eqB, R1, R2, R3, R4, R5]
    outs = rows + [named[k_] for k_ in ('py', 'n12', 'd12', 'n13', 'd13', 'n23', 'd23', 'xN', 'xD', 'yD')]
    prog, pos = Bd.emit(outs)
    cs = dict(n=NU, sep=0, prog=prog, rows=[pos[r] for r in rows])
    for k_ in ('py', 'n12', 'd12', 'n13', 'd13', 'n23', 'd23', 'xN', 'xD', 'yD'):
        cs[k_] = pos[named[k_]]
    cs['units'] = []
    return cs

def np_eval(prog, fins, pins, ONE):
    vals = []
    for t in prog:
        op = t[0]
        if op == 'fv':
            v = fins[t[1]]
        elif op == 'pv':
            v = pins[t[1]]
        elif op == 'cst':
            v = complex(t[1], t[2]) / ONE
        elif op == 'add':
            v = vals[-t[1]] + vals[-t[2]]
        elif op == 'sub':
            v = vals[-t[1]] - vals[-t[2]]
        elif op == 'neg':
            v = -vals[-t[1]]
        elif op == 'mul':
            v = vals[-t[1]] * vals[-t[2]]
        elif op == 'smul':
            v = t[1] * vals[-t[2]]
        elif op == 'norm':
            v = vals[-t[1]]
        else:
            raise ValueError(op)
        vals.append(v)
    return vals

class LiftSys4:

    def __init__(self, cs, ONE):
        assert LK.chart_wf(cs)
        self.ONE = ONE
        self.Fprog, self.Fo, self.ents = LK.lift_chart(K, cs, ONE)
        self.n = K * NU
        out, ents = DF.diffp(ONE, self.n, self.Fprog)
        self.Jprog = out
        self.Jo = DF.jac_out(ents, self.Fo, self.n)

    def Fnum(self, z, pv):
        v = np_eval(self.Fprog, z, pv, self.ONE)
        return [v[o] for o in self.Fo]

    def Jnum(self, z, pv):
        v = np_eval(self.Jprog, z, pv, self.ONE)
        zero = 0 * z[0]
        return [[v[o] if o is not None else zero for o in row] for row in self.Jo]

def convert(zc, gc):
    S, P, a3, b3 = gc
    C0 = 1.0
    d0, d1 = (C0 * C0 - 1 - P, 2 * C0 + S)
    c2 = 2 * d0 + S * d1
    c0 = d0 * d0 + S * d0 * d1 + P * d1 * d1
    w = [-c0, 0j, c2, 0j]
    w += [C0 - d0 / d1, 0j, 1 / d1, 0j]
    w += [a3 - b3 * d0 / d1, 0j, b3 / d1, 0j]
    for k in range(5):
        al0, be0, al1, be1 = zc[4 * k:4 * k + 4]
        w += [al0 - be0 * d0 / d1, al1 - be1 * d0 / d1, be0 / d1, be1 / d1]
    return w
