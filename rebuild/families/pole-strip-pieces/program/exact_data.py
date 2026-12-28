"""Exact data of one piece: discs, reciprocals, outputs with their radii."""
import sys, os, json, math, cmath, time
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import numpy as np
from fractions import Fraction as Q
import pair_kernel_box as HKX
import twin_groups as XT, twin_numbers as MT
from kit_numbers import monos
from inner_program import build
from rows_of_class import rwf
import float_run as EV
from float_polys import Alg, M
DX = 4
S = 64
KR = MT.mk_kit(6, S, 192)
IR = XT.MixI(KR)
OR = XT.XOpsG(IR, DX)
WD = 96
TS = monos(6)
ONE = 1 << S
rd = lambda v: int(round(float(v) * 2 ** 40)) << 24

def stream(c):
    return [tuple((sum(((abs(v) << 1 | (v < 0)) << WD * i for i, v in enumerate((rd(x) for x in part)))) for part in (row.real, row.imag))) for row in c]

def xmod(cr, ci, rho):
    return XT.XG([IR.cstD(cr, ci, S), IR.cstD(rho, 0, S)], 0)

def exact(ins, env, fl, stop=None):
    r, D = ([], [])
    for i, t in enumerate(ins[:stop]):
        o = t[0]
        if o == 'var':
            v = env[t[1]]
        elif o == 'cst':
            v = OR.cst(t[1], t[2])
        elif o == 'kmul':
            v = OR.kmul(r[t[1]], t[2], t[3])
        elif o == 'neg':
            v = OR.neg(r[t[1]])
        elif o == 'inv':
            st = stream(fl[i].c)
            C = XT.gdataX(KR, WD, TS, st)
            e = int(XT.gmagN(IR, XT.gsub(IR, XT.gcst(IR, 1, 0), XT.gmul(IR, DX, r[t[1]], C))))
            assert e < ONE, ('residual', i, e / ONE)
            g = int(XT.gmagN(IR, C))
            w = -(-g * e // (ONE - e))
            v = XT.gwiden(C, w)
            D.append((st, e, w))
        else:
            a, b = (r[t[1]], r[t[2]])
            v = OR.add(a, b) if o == 'add' else OR.sub(a, b) if o == 'sub' else OR.mul(a, b)
        r.append(v)
    return (r, D)

def outs(r, L):
    o = []
    for n, i in L:
        x = r[i]
        a, b = (int(MT.c0(KR, x.cs[0][0])), int(MT.c0(KR, x.cs[0][1]))) if x.cs else (0, 0)
        o.append((n, i, a, b, int(XT.gmagN(IR, XT.gsub(IR, x, XT.gcstD(IR, a, b, S))))))
    return o

def pcs(c, d=4):
    return [(t, rd(v)) for t, v in zip(TS, c.real) if sum(t) <= d and rd(v)]
