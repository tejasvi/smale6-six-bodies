"""The check of a zero over a box (checkE): with the improved zero X and inverse Y, the radii rad are enough when |Y F| + |1 - Y F'| rad < rad in all
rows.  envMof gives the numbers (parameters and zero, with the radii as errors) as Taylor models.  Same operations as in the Lean file."""
import straight_line as C
import taylor as T


def xR(KR, KC, X):
    return [T.csan(KR, T.ccast(KC, KR, x)) for x in X]


def yR(KR, KY, Y):
    return [[T.csan(KR, T.ccast(KY, KR, y)) for y in row] for row in Y]


def envMof(KR, KM, nu, pc, h, rR, rI, XR):
    return C.parEnv(KM, pc, h) + [T.caddErr(T.ccast(KR, KM, C.getD(XR, j, T.czero)), C.getD(rR, j, 0), C.getD(rI, j, 0)) for j in range(nu)]


def checkE(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
    lens = len(pc) == k and len(h) == k and (len(X) == nu) and (len(rR) == nu) and (len(rI) == nu) and (len(out) == nu)
    OR, OM = (C.rops(KR), C.rops(KM))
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
    ok = lens and all((r > 0 for r in rad))
    worst = 0.0
    for a in range(2 * nu):
        lhs = A[a] * 2 ** St + sum((bm(a, b) * C.getD(rad, b, 0) for b in range(2 * nu)))
        rhs = C.getD(rad, a, 0) * 2 ** St
        if not lhs < rhs:
            ok = False
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    if detail:
        return (ok, worst, A, [[bm(a, b) for b in range(2 * nu)] for a in range(2 * nu)], envM)
    return ok


def c0(K, x):
    return T.tonat(x.v + T.oin(K)) % 2 ** K.L.w - 2 ** (K.L.w - 1)

