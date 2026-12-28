"""Straight-line programs with one reciprocal, whose inverse is certified by a residual (used by the hulls of the large and the pole chart)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixcheckE_twin_v1 as E
import mixfact_twin_v1 as F
import m9mixr_twin_v1 as R


def base_step(O, env, regs, ins):
    """one row instruction (MixHoTM.Eval.tvstep), as mixcore_twin_v4.tvalues"""
    t = ins[0]
    if t == 'v':
        return C.getD(env, ins[1], O.zero)
    if t == 'c':
        return O.cst(ins[1], ins[2])
    if t == 'a':
        return O.add(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 's':
        return O.sub(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 'm':
        return O.mul(C.tget(O, regs, ins[1]), C.tget(O, regs, ins[2]))
    if t == 'n':
        return O.neg(C.tget(O, regs, ins[1]))
    if t == 'k':
        return O.kmul(C.tget(O, regs, ins[1]), ins[2], ins[3])
    if t == 'p':
        A = C.tget(O, regs, ins[1])
        return O.mul(C.tpowL(O, A, C.nsub(ins[2], 2)), A)
    if t == 'd':
        return O.cstD(ins[1], ins[2], ins[3])
    raise ValueError(t)


def kvalues(K, env, kprog):
    O = C.rops(K)
    regs, flag = [], True
    for ins in kprog:
        t = ins[0]
        if t == 'i':
            a = C.tget(O, regs, ins[1])
            regs.append(R.crecip(K, a))
            flag = flag and R.recipOK(K, a)
        elif t == 'j':
            regs.append(E.cnj(C.tget(O, regs, ins[1])))
        elif t == 'r':
            a = C.tget(O, regs, ins[1])
            regs.append(R.csqrt(K, a))
            flag = flag and R.sqrtOK(K, a)
        else:
            regs.append(base_step(O, env, regs, ins))
    return regs, flag


def kprog_hull_data(K, env, kprog, outs):
    O = C.rops(K)
    regs, flag = kvalues(K, env, kprog)
    return [(o,) + tuple(F.hull_data(K, C.tget(O, regs, o))) for o in outs], flag


def kprogHullB(K, env, kprog, HD):
    O = C.rops(K)
    regs, flag = kvalues(K, env, kprog)
    return flag and all(F.hullB(K, C.tget(O, regs, d[0]), tuple(d[1:])) for d in HD)
