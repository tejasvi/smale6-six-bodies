"""A Taylor model on half of its box (cres, envRestr: u_a -> (u_a - 1) / 2 or (u_a + 1) / 2, by Horner's rule over the layers of u_a),
and a Taylor model on a slanted box (shear: u_a is replaced by a linear form in u_a and u_b)."""
import taylor as T


def wtA(L, a):
    return T.pexp(L, T.axisT(a))


def zLay(K, a, d):
    if d == 0:
        return T.onesD(K, 0)
    return T.nsub(T.onesD(K, d), T.onesD(K, d - 1) << K.L.w * wtA(K.L, a))


def layerV(K, a, U, i):
    z = zLay(K, a, T.nsub(K.L.D, i))
    return (U >> K.L.w * (i * wtA(K.L, a)) & z * T.digit1(K.L)) - (z << T.nsub(K.L.w, 1))


def halfMask(K):
    return T.ones(K) * T.nsub(2 ** T.nsub(K.L.w, 1), 1)


def halfOff(K):
    return T.ones(K) * 2 ** T.nsub(K.L.w, 2)


def halveV(K, V):
    return (T.tonat(V + T.oin(K)) >> 1 & halfMask(K)) - halfOff(K)


def hstep(K, a, hi, R, M):
    Rs = R * (1 << K.L.w * wtA(K.L, a))
    return halveV(K, Rs + R if hi else Rs - R) + M


def hornerV(K, a, hi, U, n, R):
    for m in range(n - 1, -1, -1):
        R = hstep(K, a, hi, R, layerV(K, a, U, m))
    return R


def presT(K, a, hi, x):
    D = K.L.D
    if abs(x.v) == 0:
        return x
    if T.guard(K.L, 2 * (x.bd + D * T.nmon(D))):
        U = T.tonat(x.v + T.oin(K))
        R = hornerV(K, a, hi, U, D, layerV(K, a, U, D))
        return T.mkTM(K, R, x.e + D * T.nmon(D))
    return T.pfail(T.mag1(K, x))


def cres(K, a, hi, z):
    return (presT(K, a, hi, z[0]), presT(K, a, hi, z[1]))


def envRestr(K, a, hi, env):
    return [cres(K, a, hi, z) for z in env]

ONE = 1 << 64


def shP(K_, a, b, kap):
    return T.padd(K_, T.plin(K_, 0, (1 << K_.S) + abs(kap), a), T.plin(K_, 0, kap, b))


def shear(K_, a, P_, z):
    U1, U2, D = (T.tonat(z[0].v + T.oin(K_)), T.tonat(z[1].v + T.oin(K_)), K_.L.D)
    lay = lambda U, l: T.mkTM(K_, layerV(K_, a, U, l), 0)
    R = (lay(U1, D), lay(U2, D))
    for m in range(D - 1, -1, -1):
        R = T.cadd(K_, T.cmulC(K_, R, (P_, T.pzero)), (lay(U1, m), lay(U2, m)))
    return T.caddErr(R, z[0].e, z[1].e)

