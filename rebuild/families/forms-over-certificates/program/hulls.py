"""twin of the census check `MixTMS.checkFact` + `killK0`
(sem/MixTMFactCertV1.lean, sem/MixTMFactKillV1.lean, sem/MixTMHullV1.lean), and the hull data it needs.

hull_data(K, T) -> (cr, ci, e, rr, ri): centre = the constant digits of T (e = S), radii = mag1 of T - c (kernel `hullB`
passes by construction).  fact_data(...) evaluates the plain program (MixHoTM.PlainF) on the box environment envK = envM
(kit KM), the five hulls HD (register PO[c], data) and the a2 hull A2D (envK entry 3); posB / flagB / killK0 verdicts."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import polynomials as T
import newton as C
import environment as E


def ccstD(K, kr, ki, e):
    return (C.pcstD(K, kr, e), C.pcstD(K, ki, e))


def hull_data(K, Tm):
    cr, ci, e = E.c0(K, Tm[0]), E.c0(K, Tm[1]), K.S
    D = T.csub(K, Tm, ccstD(K, cr, ci, e))
    return (cr, ci, e, T.mag1(K, D[0]), T.mag1(K, D[1]))


def hullB(K, Tm, d):
    cr, ci, e, rr, ri = d
    D = T.csub(K, Tm, ccstD(K, cr, ci, e))
    return T.mag1(K, D[0]) <= rr and T.mag1(K, D[1]) <= ri


def posB(pc, h):
    return all(abs(C.getD(h, t, 0)) < C.getD(pc, t, 0) for t in range(3))


def flagB(K, typ, env):
    nz4 = E.nzTest(K, C.getD(env, 4, T.czero))
    nz5 = E.nzTest(K, C.getD(env, 5, T.czero))
    return {'none': nz4 and nz5, 'zeroL': nz5, 'd35L': nz4}.get(typ, False)


def typ_of(flags):
    f = flags or {}
    if f.get('ooL') or f.get('extL'):
        return 'other'
    if f.get('zeroL') and f.get('d35L'):
        return 'other'
    if f.get('zeroL'):
        return 'zeroL'
    if f.get('d35L'):
        return 'd35L'
    return 'none'


def fact_data(KR, KM, KC, pc, h, rR, rI, X, PP, PO, kprog, kout, typ):
    """-> dict(HD, A2D, pos, flag, kill, kill_margin, hulls_ok) for the census check + kill on envK = envMof(KR, KM, ...)"""
    XR = E.xR(KR, KC, X)
    envK = E.envMof(KR, KM, 6, pc, h, rR, rI, XR)
    O = C.rops(KM)
    V = C.tvalues(O, envK, PP)
    HD = []
    for c in range(5):
        reg = C.getD(PO, c, 0)
        HD.append((reg,) + hull_data(KM, C.tget(O, V, reg)))
    A2D = hull_data(KM, C.getD(envK, 3, T.czero))
    kill, nz1, nz2, m = E.killFM1(KM, envK, kprog, kout)
    kt = E.kmulT(KM, envK, kprog, C.getD(kout, 0, 0), C.getD(kout, 1, 0))
    muA, muB = E.negT(KM, kt[0]), E.posT(KM, kt[0])
    re_m = abs(2 * E.c0(KM, kt[0])) / max(1, T.n1(KM, kt[0]) + kt[0].e)
    hulls_ok = all(hullB(KM, C.tget(O, V, d[0]), d[1:]) for d in HD) and hullB(KM, C.getD(envK, 3, T.czero), A2D)
    return dict(HD=HD, A2D=A2D, pos=posB(pc, h), flag=flagB(KM, typ, envK), kill=kill, kill_margin=m, muA=muA, muB=muB,
                re_margin=re_m, hulls_ok=hulls_ok)
