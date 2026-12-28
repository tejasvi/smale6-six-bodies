"""The same as mixfact_twin_v1 for the chart of a large first variable (Lean: MixTMS.checkHuge)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C
import mixcheckE_twin_v1 as E
import mixfact_twin_v1 as F
import mixkins_twin_v1 as KT

PLAINH_PROG = [('v', 4), ('i', 0), ('v', 5), ('m', 2, 1), ('v', 6), ('v', 7), ('v', 8), ('m', 6, 1)]
PLAINH_OUT = [1, 3, 4, 5, 7]
PLAINOO_PROG = [('v', 6), ('v', 7)]
PLAINOO_OUT = [0, 1]


def plainOf(typ):
    return {'none': (PLAINH_PROG, PLAINH_OUT), 'ooL': (PLAINOO_PROG, PLAINOO_OUT)}.get(typ, ([], []))


def nHull(typ):
    return {'none': 5, 'ooL': 2}.get(typ, 0)


def flagH(KM, typ, env):
    z = T.czero
    if typ == 'none':
        return E.nzTest(KM, C.getD(env, 4, z)) and E.nzTest(KM, C.getD(env, 5, z))
    if typ == 'ooL':
        return E.nzTest(KM, C.getD(env, 5, z))
    return False


def hullRegH(typ, HD):
    PO = plainOf(typ)[1]
    n = nHull(typ)
    return len(HD) == n and all(C.getD(HD, k, (0, 0, 0, 0, 0, 0))[0] == C.getD(PO, k, 0) for k in range(n))


def huge_hulls(KM, envK, typ):
    prog, outs = plainOf(typ)
    HD, kflag = KT.kprog_hull_data(KM, envK, prog, outs)
    A2D = tuple(F.hull_data(KM, C.getD(envK, 3, T.czero)))
    fl = flagH(KM, typ, envK)
    reg = hullRegH(typ, HD)
    kp = KT.kprogHullB(KM, envK, prog, HD)
    a2 = F.hullB(KM, C.getD(envK, 3, T.czero), A2D)
    return dict(HD=HD, A2D=A2D, flag=fl, reg=reg, kprog=kp, kflag=kflag, a2=a2, ok=fl and reg and kp and a2)


def huge_data(KR, KM, KC, pc, h, rR, rI, X, typ):
    XR = E.xR(KR, KC, X)
    envK = E.envMof(KR, KM, 6, pc, h, rR, rI, XR)
    d = huge_hulls(KM, envK, typ)
    d['pos'] = F.posB(pc, h)
    d['ok'] = d['ok'] and d['pos']
    return d
