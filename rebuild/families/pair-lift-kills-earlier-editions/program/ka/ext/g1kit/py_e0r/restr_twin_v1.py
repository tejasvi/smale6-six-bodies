""
import os, sys
sys.path.insert(0, '/pair-lift-kit/src/s17/mixk/py')
import mixtm4_twin_v1 as T
import mixcore_twin_v4 as C


def wtA(L, a):
    return T.pexp(L, T.axisT(a))


def zLay(K, a, d):
    if d == 0:
        return T.onesD(K, 0)
    return T.nsub(T.onesD(K, d), T.onesD(K, d - 1) << (K.L.w * wtA(K.L, a)))


def layerV(K, a, U, i):
    z = zLay(K, a, T.nsub(K.L.D, i))
    return ((U >> (K.L.w * (i * wtA(K.L, a)))) & (z * T.digit1(K.L))) - (z << T.nsub(K.L.w, 1))


def halfMask(K):
    return T.ones(K) * T.nsub(2 ** T.nsub(K.L.w, 1), 1)


def halfOff(K):
    return T.ones(K) * 2 ** T.nsub(K.L.w, 2)


def halveV(K, V):
    return ((T.tonat(V + T.oin(K)) >> 1) & halfMask(K)) - halfOff(K)


def hstep(K, a, hi, R, M):
    Rs = R * (1 << (K.L.w * wtA(K.L, a)))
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


# ---- cover kill: cover = None (leaf) or (axis, lo, hi) ----

def kmulT(K, env, kprog, iN, iD):
    O = C.rops(K)
    V = C.tvalues(O, env, kprog)
    return O.mul(C.tget(O, V, iN), (C.tget(O, V, iD)[0], T.pneg(C.tget(O, V, iD)[1])))


def c0(K, x):
    return (T.tonat(x.v + T.oin(K)) % 2 ** K.L.w) - 2 ** (K.L.w - 1)


def posT(K, x):
    return T.n1(K, x) + x.e < 2 * c0(K, x)


def negT(K, x):
    return T.n1(K, x) + x.e < -2 * c0(K, x)


# leaf tests of the Lean drop-ins: 'im' = killK0C (imPos || imNeg), 'reNeg' = killMuAC, 'rePos' = killMuBC,
# 'mixA' = killAC (imPos || imNeg || reNeg), 'mixB' = killBC (imPos || imNeg || rePos)
TESTS = {
    'im': lambda K, z: posT(K, z[1]) or negT(K, z[1]),
    'reNeg': lambda K, z: negT(K, z[0]),
    'rePos': lambda K, z: posT(K, z[0]),
    'mixA': lambda K, z: posT(K, z[1]) or negT(K, z[1]) or negT(K, z[0]),
    'mixB': lambda K, z: posT(K, z[1]) or negT(K, z[1]) or posT(K, z[0]),
}


def coverKill(K, test, kprog, o0, o1, cv, env):
    """cv: None or 'leaf' (leaf), or (axis, lo, hi) with axis in {0, 1, 2}; lo = half u_axis in [-1, 0] (hi = false),
    hi = half [0, 1].  Same order and evaluation as MixTMS.coverKillB (lazy &&)."""
    if cv is None or cv == 'leaf':
        return TESTS[test](K, kmulT(K, env, kprog, o0, o1))
    a, lo, hi = cv
    return coverKill(K, test, kprog, o0, o1, lo, envRestr(K, a, False, env)) and \
        coverKill(K, test, kprog, o0, o1, hi, envRestr(K, a, True, env))


def cover_lean(cv):
    """the Lean literal of a cover (namespace MixTMS open): Cover.leaf / (Cover.split a lo hi)"""
    if cv is None or cv == 'leaf':
        return 'Cover.leaf'
    a, lo, hi = cv
    return '(Cover.split %d %s %s)' % (a, cover_lean(lo), cover_lean(hi))
