import os
import sys
import time
import argparse
import numpy as np
import mpmath as mp
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
sys.path.insert(0, S_ + '/d3np_escape')
import tailclus_v4 as TC
import esc_np_v1 as E
from tailclus_v4 import R, System, newton, PZ

class R2:

    def __init__(self, Rg, D):
        self.Rg, self.D = (Rg, D)

    def sc(self, x):
        return (x, None)

    def add(self, x, y):
        return (self._add(x[0], y[0]), self._add(x[1], y[1]))

    def sub(self, x, y):
        return (self._sub(x[0], y[0]), self._sub(x[1], y[1]))

    def _add(self, p, q):
        if p is None:
            return q
        if q is None:
            return p
        return self.Rg.add(p, q)

    def _sub(self, p, q):
        if q is None:
            return p
        if p is None:
            return self.Rg.neg(q)
        return self.Rg.sub(p, q)

    def _mul(self, p, q):
        if p is None or q is None:
            return None
        return self.Rg.mul(p, q)

    def mul(self, x, y):
        a0, a1 = x
        b0, b1 = y
        c0 = self._add(self._mul(a0, b0), self._mul(self._mul(a1, b1), self.D))
        c1 = self._add(self._mul(a0, b1), self._mul(a1, b0))
        return (c0, c1)

def chart_rows_R2(ch, K, q, X, Rg):
    one = Rg.sc(Rg.Bd.one())
    a_ = K.sc(Rg.mul(q['u2'], q['u2']))
    b_ = K.sc(Rg.mul(q['u3'], q['u3']))
    m2, m3 = (K.sc(Rg.sc(q['m2'])), K.sc(Rg.sc(q['m3'])))
    o = K.sc(one)
    eta = (None, one)
    dl2 = K.sc(K.D)
    dl3 = (None, K.D)
    mul, add, sub = (K.mul, K.add, K.sub)
    sq = lambda e: mul(e, e)
    cube = lambda e: mul(sq(e), e)
    Xx, Yy, H12, H13, H23 = X
    X2, Y2 = (sq(Xx), sq(Yy))
    a2, b2 = (sq(a_), sq(b_))
    R1 = add(mul(mul(m2, b_), sub(cube(Xx), o)), mul(mul(m3, a_), sub(cube(Yy), o)))
    if ch == 'D':
        R2_ = sub(mul(sq(H12), sub(X2, a_)), a_)
        R3 = sub(mul(mul(sq(H13), sub(b_, o)), sub(Y2, b_)), mul(b_, dl2))
        R4 = sub(mul(mul(sq(H23), sub(b_, a_)), sub(mul(a_, Y2), mul(b_, X2))), mul(a_, b_))
        R5 = sub(sub(mul(mul(cube(H12), Xx), sub(a2, X2)), mul(mul(cube(H13), Yy), sub(b2, Y2))), mul(dl3, mul(mul(mul(cube(H23), Xx), Yy), sub(mul(a2, Y2), mul(b2, X2)))))
    elif ch == 'E':
        R2_ = sub(mul(sq(H12), sub(X2, a_)), a_)
        R3 = sub(mul(mul(sq(H13), sub(b_, o)), sub(Y2, b_)), b_)
        R4 = sub(mul(mul(sq(H23), sub(b_, a_)), sub(mul(a_, Y2), mul(b_, X2))), mul(mul(a_, b_), dl2))
        R5 = sub(sub(mul(mul(cube(H12), Xx), sub(a2, X2)), mul(dl3, mul(mul(cube(H13), Yy), sub(b2, Y2)))), mul(mul(mul(cube(H23), Xx), Yy), sub(mul(a2, Y2), mul(b2, X2))))
    elif ch == 'Z':
        d6 = sq(dl2)
        d9 = mul(d6, dl3)
        R1 = add(mul(mul(m2, b_), sub(mul(d9, cube(Xx)), o)), mul(mul(m3, a_), sub(cube(Yy), o)))
        R2_ = sub(mul(sq(H12), sub(mul(d6, X2), a_)), a_)
        R3 = sub(mul(mul(sq(H13), sub(b_, o)), sub(Y2, b_)), b_)
        R4 = sub(mul(mul(sq(H23), sub(b_, a_)), sub(mul(a_, Y2), mul(mul(b_, d6), X2))), mul(a_, b_))
        R5 = sub(sub(mul(mul(cube(H12), Xx), sub(a2, mul(d6, X2))), mul(mul(cube(H13), Yy), sub(b2, Y2))), mul(dl3, mul(mul(mul(cube(H23), Xx), Yy), sub(mul(a2, Y2), mul(mul(b2, d6), X2)))))
    elif ch == 'Bp':
        Ss, rho, G12, G13, G23 = X
        d6 = sq(dl2)
        d9 = mul(d6, dl3)
        S2, S3 = (sq(Ss), cube(Ss))
        r2, r3 = (sq(rho), cube(rho))
        R1 = add(mul(mul(m2, b_), sub(o, mul(d9, S3))), mul(mul(m3, a_), sub(r3, mul(d9, S3))))
        R2_ = sub(mul(sq(G12), sub(o, mul(mul(a_, d6), S2))), a_)
        R3 = sub(mul(mul(sq(G13), sub(b_, o)), sub(r2, mul(mul(b_, d6), S2))), mul(b_, r2))
        R4 = sub(mul(mul(sq(G23), sub(b_, a_)), sub(mul(a_, r2), b_)), mul(a_, b_))
        R5 = sub(sub(mul(mul(mul(Ss, r2), cube(G12)), sub(mul(mul(a2, d6), S2), o)), mul(mul(mul(dl3, Ss), cube(G13)), sub(mul(mul(b2, d6), S2), r2))), mul(mul(cube(G23), r3), sub(mul(a2, r2), b2)))
    else:
        raise ValueError(ch)
    return [R1, R2_, R3, R4, R5]

def nest_rows_fn(ch, rexp=None, cexp=None):
    rexp = rexp or [0] * 20
    cexp = cexp or [0] * 20

    def fn(Bd):
        m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
        S, P, a3, b3 = (Bd.pv(k) for k in range(3, 7))
        Rg = PZ.Ring(Bd, S, P)
        u2 = Rg.add(Rg.sc(TC.c0_node(Bd)), Rg.gen())
        one = Rg.sc(Bd.one())
        D = Rg.sub(Rg.mul(u2, u2), one)
        K = R2(Rg, D)
        q = dict(m1=m1, m2=m2, m3=m3, u2=u2, u3=PZ.RB(a3, b3))

        def sc(node, e):
            if e == 0:
                return node
            if e > 0:
                return Bd.smul(1 << e, node)
            return Bd.mul(Bd.cst(Bd.ONE >> -e, 0), node)
        fz = [sc(Bd.fv(j), cexp[j]) for j in range(20)]
        X = [(PZ.RB(fz[4 * k], fz[4 * k + 1]), PZ.RB(fz[4 * k + 2], fz[4 * k + 3])) for k in range(5)]
        out = []
        for e in chart_rows_R2(ch, K, q, X, Rg):
            for part in e:
                if part is None:
                    out += [Bd.cst(0, 0), Bd.cst(0, 0)]
                else:
                    out += [PZ.nz(Bd, part.a), PZ.nz(Bd, part.b)]
        return [sc(o, rexp[i]) for i, o in enumerate(out)]
    return fn
PARTNER = {'D': (4,), 'E': (3,), 'Z': (0, 2), 'Bp': (0, 2)}

def pair_reps(ch, m):
    reps = E.class_reps(ch, m)
    used, out = (set(), [])
    close = lambda A, B: max((abs(x - y) for x, y in zip(A, B))) < 1e-08
    for i, L in enumerate(reps):
        if i in used:
            continue
        L2 = [-z if k in PARTNER[ch] else z for k, z in enumerate(L)]
        L3 = [L2[0], L2[1], -L2[2], -L2[3], -L2[4]]
        for j, M in enumerate(reps):
            if j != i and j not in used and (close(M, L2) or close(M, L3)):
                used.add(j)
                break
        else:
            raise AssertionError('chart %s rep %d has no delta partner' % (ch, i))
        used.add(i)
        out.append(L)
    return out
