import math
S = 64


def monos(d):
    return [(t - i, i - j, j) for t in range(d + 1) for i in range(t + 1) for j in range(i + 1)]


def dec(x, wd, n):
    r = []
    for _ in range(n):
        f = x % (1 << wd)
        r.append(-(f >> 1) if f & 1 else f >> 1)
        x >>= wd
    return r


def enc(v, wd):
    r = 0
    for i, a in enumerate(v):
        f = (2 * (-a) + 1) if a < 0 else 2 * a
        assert f < (1 << wd), a
        r |= f << (wd * i)
    return r


def poly(C, l):
    pass
    ms = monos(C['DC'])
    a, b = C['cen_st'][l][0]
    return dict(zip(ms, dec(a, C['wd'], len(ms)))), dict(zip(ms, dec(b, C['wd'], len(ms))))


def l1c(p):
    pass
    return sum(math.isqrt(p[0][m] ** 2 + p[1][m] ** 2) + 1 for m in p[0] if p[0][m] or p[1][m])


def rmod(C, l):
    N = C['N']
    return C['rinN'][l] + C['rinN'][N + l]


def wide(C):
    N = C['N']
    assert N == 12
    Dm = l1c(poly(C, 11)) + rmod(C, 11)
    Hm = math.isqrt(Dm << S) + 1
    V = {j: l1c(poly(C, 5 + j)) + rmod(C, 5 + j) for j in range(2, 6)}
    V[6] = 1 << S
    rin = []
    for part in range(2):
        for j in range(7):
            r = C['rinN'][part * N + j]
            if j >= 2:
                r += (Hm * V[j] >> S) + 1
            rin.append(r)
    C7 = dict(DC=C['DC'], wd=C['wd'], N=7, pcs=C['pcs'], cen_st=C['cen_st'][:7], rinN=rin, LR=C['LR'], LM=C['LM'], DY=C['DY'])
    return C7, Hm, V
