#!/usr/bin/env python3
""
import os
import sys

sys.path.insert(0, '/pair-lift-kit/src/s17/mixk/py')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402
import mixkins_twin_v1 as KT  # noqa: E402


PLAINP_PROG = [('v', 3), ('v', 5), ('c', 1, 0), ('v', 6), ('a', 2, 3), ('m', 0, 1), ('m', 5, 4), ('v', 4), ('v', 2), ('p', 8, 3),
               ('k', 9, 0, 1), ('a', 2, 10), ('s', 2, 10), ('v', 0), ('m', 13, 1), ('m', 14, 12), ('a', 11, 15), ('v', 7),
               ('a', 2, 17), ('m', 7, 16), ('m', 19, 18), ('n', 20), ('v', 1), ('m', 12, 22), ('i', 23), ('m', 21, 24),
               ('v', 8), ('r', 26), ('i', 27), ('v', 9), ('i', 29), ('m', 28, 30), ('v', 10), ('i', 32), ('m', 28, 33)]
PLAINP_OUT = [6, 25, 28, 31, 34]
POLEND_PROG = [('c', -1, 0), ('v', 5), ('p', 1, 2), ('a', 0, 2), ('c', 1, 0), ('v', 2), ('p', 5, 3), ('k', 6, 0, 1), ('a', 4, 7),
               ('v', 0), ('m', 1, 9), ('s', 4, 7), ('m', 10, 11), ('a', 8, 12), ('p', 13, 2), ('v', 1), ('p', 15, 2),
               ('p', 11, 2), ('m', 16, 17), ('s', 14, 18), ('v', 6), ('a', 4, 20), ('v', 7), ('a', 4, 22)]
POLEND_OUT = [3, 13, 19, 21, 23]


def teB(K, te, sg, pc, h):
    g = C.getD
    return (te * te == 1 and sg * sg == 1 and g(pc, 3, 0) == te * 2 ** K.S and g(h, 3, 0) == 0
            and g(pc, 4, 0) == sg * 2 ** K.S and g(h, 4, 0) == 0)


def ndB(KM, env):
    z = T.czero
    O = C.rops(KM)
    if not all(E.nzTest(KM, C.getD(env, i, z)) for i in (8, 9, 10, 5)):
        return False
    V = C.tvalues(O, env, POLEND_PROG)
    return all(E.nzTest(KM, C.tget(O, V, o)) for o in POLEND_OUT)


def hullRegP(HD):
    return len(HD) == 5 and all(C.getD(HD, c, (0, 0, 0, 0, 0, 0))[0] == PLAINP_OUT[c] for c in range(5))


def pole_hulls(KM, envK):
    HD, kflag = KT.kprog_hull_data(KM, envK, PLAINP_PROG, PLAINP_OUT)
    A2D = tuple(F.hull_data(KM, C.getD(envK, 5, T.czero)))
    nd = ndB(KM, envK)
    reg = hullRegP(HD)
    kp = KT.kprogHullB(KM, envK, PLAINP_PROG, HD)
    a2 = F.hullB(KM, C.getD(envK, 5, T.czero), A2D)
    return dict(HD=HD, A2D=A2D, nd=nd, reg=reg, kprog=kp, kflag=kflag, a2=a2, ok=nd and reg and kp and a2)


def pole_data(KR, KM, KC, pc, h, rR, rI, X, te, sg):
    XR = E.xR(KR, KC, X)
    envK = E.envMof(KR, KM, 6, pc, h, rR, rI, XR)
    d = pole_hulls(KM, envK)
    d['teb'] = teB(KR, te, sg, pc, h)
    d['pos'] = F.posB(pc, h)
    d['ok'] = d['ok'] and d['teb'] and d['pos']
    return d
