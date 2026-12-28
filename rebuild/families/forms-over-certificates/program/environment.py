"""bit-exact twin of the PRODUCTION check `MixTMS.checkE`
(MixTMCheckV1.lean) and of the factored-chart kill / nonzero tests of `MixTMS.checkFM1` (MixTMCertFM1V1.lean).

checkE data path: XR = csan KR (ccast KC KR x), YR = csan KR (ccast KY KR y); envR = parEnv KR ++ XR;
envM = parEnv KM ++ [caddErr (ccast KR KM XR_j) rR_j rI_j]; YM = ccast KR KM (YR); rows as MixTMC6.rowTest.
Kill (MixHoTM.Kill.kmulT on kops KM): N (x) conj D from the kill program's values on envK = envM; kill passes iff
imPos or imNeg; nz tests (Kill.nzTest) on envK entries 4 and 5 (unknowns z1, z2)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import polynomials as T
import newton as C


def xR(KR, KC, X):
    return [T.csan(KR, T.ccast(KC, KR, x)) for x in X]


def yR(KR, KY, Y):
    return [[T.csan(KR, T.ccast(KY, KR, y)) for y in row] for row in Y]


def envMof(KR, KM, nu, pc, h, rR, rI, XR):
    return C.parEnv(KM, pc, h) + [T.caddErr(T.ccast(KR, KM, C.getD(XR, j, T.czero)), C.getD(rR, j, 0), C.getD(rI, j, 0))
                                  for j in range(nu)]


def checkE(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
    lens = len(pc) == k and len(h) == k and len(X) == nu and len(rR) == nu and len(rI) == nu and len(out) == nu
    OR, OM = C.rops(KR), C.rops(KM)
    XR = xR(KR, KC, X)
    YR = yR(KR, KY, Y)
    envR = C.parEnv(KR, pc, h) + XR
    V = C.tvalues(OR, envR, prog)
    F = [C.tget(OR, V, o) for o in out]
    envM = envMof(KR, KM, nu, pc, h, rR, rI, XR)
    st = C.tslopes(OM, k, nu, envM, prog)
    Sm = [C.tsget(OM, nu, st, o)[1] for o in out]
    YM = [[T.ccast(KR, KM, y) for y in row] for row in YR]
    St = KR.S
    YF = [C.yfT(OR, YR, F, nu, a) for a in range(nu)]
    A = [T.mag1(KR, YF[a][0]) for a in range(nu)] + [T.mag1(KR, YF[a][1]) for a in range(nu)]
    M = [[C.mT(OM, YM, Sm, nu, a, b) for b in range(nu)] for a in range(nu)]

    def bm(a, b):
        if a < nu:
            return T.mag1(KM, M[a][b][0]) if b < nu else T.mag1(KM, M[a][b - nu][1])
        return T.mag1(KM, M[a - nu][b][1]) if b < nu else T.mag1(KM, M[a - nu][b - nu][0])
    rad = list(rR) + list(rI)
    ok = lens and all(r > 0 for r in rad)
    worst = 0.0
    for a in range(2 * nu):
        lhs = A[a] * 2 ** St + sum(bm(a, b) * C.getD(rad, b, 0) for b in range(2 * nu))
        rhs = C.getD(rad, a, 0) * 2 ** St
        if not lhs < rhs:
            ok = False
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    if detail:
        return ok, worst, A, [[bm(a, b) for b in range(2 * nu)] for a in range(2 * nu)], envM
    return ok


# ---- kill ops (MixTMKillOpsV1) ----

def cnj(x):
    return (x[0], T.pneg(x[1]))


def c0(K, x):
    return (T.tonat(x.v + T.oin(K)) % 2 ** K.L.w) - 2 ** (K.L.w - 1)


def posT(K, x):
    return T.n1(K, x) + x.e < 2 * c0(K, x)


def negT(K, x):
    return T.n1(K, x) + x.e < -2 * c0(K, x)


def nzTest(K, z):
    return posT(K, z[1]) or negT(K, z[1]) or posT(K, z[0]) or negT(K, z[0])


def kmulT(K, env, kprog, iN, iD):
    O = C.rops(K)
    V = C.tvalues(O, env, kprog)
    return O.mul(C.tget(O, V, iN), cnj(C.tget(O, V, iD)))


def killFM1(KM, envK, kprog, kout):
    kt = kmulT(KM, envK, kprog, C.getD(kout, 0, 0), C.getD(kout, 1, 0))
    kill = posT(KM, kt[1]) or negT(KM, kt[1])
    nz1 = nzTest(KM, C.getD(envK, 4, T.czero))
    nz2 = nzTest(KM, C.getD(envK, 5, T.czero))
    # margin of the kill: |2 c0| / (n1 + e) on the imaginary part (> 1 passes)
    m = abs(2 * c0(KM, kt[1])) / max(1, T.n1(KM, kt[1]) + kt[1].e)
    return kill, nz1, nz2, m
