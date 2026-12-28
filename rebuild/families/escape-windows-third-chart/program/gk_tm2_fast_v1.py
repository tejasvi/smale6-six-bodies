# gk_tm2_fast_v1.py: the same operations, written for speed; the results are the same to the digit
import gk_tm2_v1 as _T

SC = _T.SC
SC2 = SC * SC
_PAIRS = {}
_ZQ = {}

def pairs(k):
    p = _PAIRS.get(k)
    if p is None:
        p = _PAIRS[k] = [(s, t) for s in range(k) for t in range(s, k)]
    return list(p)

def tconst(x, k):
    z = _ZQ.get(k)
    if z is None:
        z = _ZQ[k] = {p: 0 for p in pairs(k)}
    return (x, [0] * k, dict(z), 0)

def linmag(T, h):
    s = 0
    for lt, ht in zip(T[1], h):
        if lt < 0:
            s -= lt * ht
        else:
            s += lt * ht
    return -((-s) // SC)

def quadmag(T, h):
    s = 0
    for (a, b), q in T[2].items():
        if q:
            if q < 0:
                s -= q * h[a] * h[b]
            else:
                s += q * h[a] * h[b]
    return -((-s) // SC2)

def mag(T, h):
    return abs(T[0]) + linmag(T, h) + quadmag(T, h) + T[3]

def tadd(a, b):
    bQ = b[2]
    return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], {p: v + bQ[p] for p, v in a[2].items()}, a[3] + b[3])

def tneg(a):
    return (-a[0], [-x for x in a[1]], {p: -v for p, v in a[2].items()}, a[3])

def tsub(a, b):
    bQ = b[2]
    return (a[0] - b[0], [x - y for x, y in zip(a[1], b[1])], {p: v - bQ[p] for p, v in a[2].items()}, a[3] + b[3])

def _tmul(a, b, X, la, qa, lb, qb):
    a0, al, aQ, ae = a
    b0, bl, bQ, be = b
    c = (a0 * b0) // SC
    l = [(a0 * bl[t] + b0 * al[t]) // SC for t in range(X.k)]
    Q = {}
    for p in X.P:
        s, t = p
        if s != t:
            ll = al[s] * bl[t] + al[t] * bl[s]
        else:
            ll = al[s] * bl[s]
        Q[p] = (a0 * bQ[p] + b0 * aQ[p] + ll) // SC
    rest = (a0 if a0 >= 0 else -a0) * be + (b0 if b0 >= 0 else -b0) * ae + (la + qa + ae) * (lb + qb + be) - la * lb
    e = -((-rest) // SC) + 1 + X.hsum + X.qsum
    return (c, l, Q, e)

def tmul(a, b, X):
    h = X.h
    return _tmul(a, b, X, linmag(a, h), quadmag(a, h), linmag(b, h), quadmag(b, h))

def cmul(z, w, X):
    h = X.h
    z0, z1 = z
    w0, w1 = w
    lz0, qz0, lz1, qz1 = linmag(z0, h), quadmag(z0, h), linmag(z1, h), quadmag(z1, h)
    lw0, qw0, lw1, qw1 = linmag(w0, h), quadmag(w0, h), linmag(w1, h), quadmag(w1, h)
    return (tsub(_tmul(z0, w0, X, lz0, qz0, lw0, qw0), _tmul(z1, w1, X, lz1, qz1, lw1, qw1)),
            tadd(_tmul(z0, w1, X, lz0, qz0, lw1, qw1), _tmul(z1, w0, X, lz1, qz1, lw0, qw0)))

def patch(T):
    for nm in ('pairs', 'tconst', 'linmag', 'quadmag', 'mag', 'tadd', 'tneg', 'tsub', 'tmul', 'cmul'):
        setattr(T, nm, globals()[nm])
    T.FAST = 'gk_tm2_fast_v1'
    return T
