import sys
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part08/mixk/py')
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part17/py')
import mixtm4_twin_v1 as T
import restr_twin_v1 as R

def divKV(K, k, V):
    mask = T.ones(K) * T.nsub(2 ** T.nsub(K.L.w, k), 1)
    off = T.ones(K) * 2 ** T.nsub(T.nsub(K.L.w, 1), k)
    return ((T.tonat(V + T.oin(K)) >> k) & mask) - off

def xA(K, a):
    return 1 << (K.L.w * R.wtA(K.L, a))

def hstepAff(K, a, cn, wn, k, Rv, M):
    return divKV(K, k, Rv * xA(K, a) * wn + Rv * cn) + M

def hornerAffV(K, a, cn, wn, k, U, n, Rv):
    for m in range(n - 1, -1, -1):
        Rv = hstepAff(K, a, cn, wn, k, Rv, R.layerV(K, a, U, m))
    return Rv

def rErr(K):
    return K.L.D * T.nmon(K.L.D)

def affOK(K, cn, wn, k, x):
    return abs(cn) + abs(wn) <= 2 ** k and k + 2 <= K.L.w and T.guard(K.L, 2 ** k * (x.bd + rErr(K)))

def presAffT(K, a, cn, wn, k, x):
    if abs(x.v) == 0:
        return x
    if affOK(K, cn, wn, k, x):
        U = T.tonat(x.v + T.oin(K))
        Rv = hornerAffV(K, a, cn, wn, k, U, K.L.D, R.layerV(K, a, U, K.L.D))
        return T.mkTM(K, Rv, x.e + rErr(K))
    return T.pfail(T.mag1(K, x))

def cresAff(K, a, cn, wn, k, z):
    return (presAffT(K, a, cn, wn, k, z[0]), presAffT(K, a, cn, wn, k, z[1]))

def envRestrAff(K, a, cn, wn, k, env):
    return [cresAff(K, a, cn, wn, k, z) for z in env]
