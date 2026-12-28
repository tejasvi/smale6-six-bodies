import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import math
import numpy as np
import plib_v1 as PB
S = 64


def add(n, a, b):
    if n == 0:
        return a + b
    m = min(len(a), len(b))
    return [add(n - 1, x, y) for x, y in zip(a, b)] + (a[m:] if len(a) > m else b[m:])


def shl(n, k, a):
    return a << k if n == 0 else [shl(n - 1, k, x) for x in a]


def neg(n, a):
    return -a if n == 0 else [neg(n - 1, x) for x in a]


def mul(n, a, b):
    if n == 0:
        return a * b
    r = []
    for x in reversed(a):
        r = add(n, [mul(n - 1, x, y) for y in b], [[] if n > 1 else 0] + r if r or n >= 1 else r)
    return r


def x2(n, b):
    pass
    if not b:
        return []
    z = 0 if n == 1 else []
    return add(n, [z, shl(n - 1, 1, b[0])] + b[1:], b[1:])


def SS(n, p):
    pass
    if not p:
        return []
    return add(n, [shl(n - 1, len(p), p[0])], x2(n, SS(n, p[1:])))


def bnd(n, p):
    pass
    if n == 0:
        return abs(p)
    s = sum(bnd(n - 1, q) for q in SS(n, p))
    return -(-s >> len(p))


def l1(n, p):
    return abs(p) if n == 0 else sum(l1(n - 1, q) for q in p)


def nest(d):
    pass
    r = []
    for (i, j, k), c in d.items():
        if not c:
            continue
        while len(r) <= i:
            r.append([])
        while len(r[i]) <= j:
            r[i].append([])
        while len(r[i][j]) <= k:
            r[i][j].append(0)
        r[i][j][k] += c
    return r


def flat(p):
    return {(i, j, k): c for i, a in enumerate(p) for j, b in enumerate(a) for k, c in enumerate(b) if c}


def table(name):
    import sys
    if _ROOT not in sys.path:
        sys.path.append(_ROOT)
    import fit_matrices
    return fit_matrices.matrix(name, _os.environ['FIT_KIND'])


def inverse(TV):
    return table('IV_17') if len(TV) == 17 and _os.environ.get('FIT_KIND') else np.linalg.inv(TV)


ANGLES = {}


def angle(z):
    """the angle of z; on the way without AVX-512 out of data/angles.txt (z, angle), because numpy rounds it in other ways on other processors"""
    if not _os.environ.get('FIT_KIND'):
        return np.angle(z)
    if not ANGLES:
        ANGLES.update((tuple(l.split()[:2]), float.fromhex(l.split()[2])) for l in open(_ROOT + '/../data/angles.txt') if l[0] != '#')
    a = ANGLES.get((float(z.real).hex(), float(z.imag).hex()))
    return np.angle(z) if a is None else a


def powers(x, m):
    return table('XP_17')[:, m] if len(x) == 17 and m < 17 and _os.environ.get('FIT_KIND') else x ** m


def chebdata(n):
    from numpy.polynomial import chebyshev as Ch
    x = np.cos(np.pi * (np.arange(n) + .5) / n)
    TV = Ch.chebvander(x, n - 1)
    return x, TV, inverse(TV), np.add.outer(np.add.outer(np.arange(n), np.arange(n)), np.arange(n))


_CD = {}


def cd(n):
    if n not in _CD:
        _CD[n] = chebdata(n)
    return _CD[n]


def grid(p, x):
    out = np.zeros((len(x),) * 3, complex)
    for m, c in p.items():
        if c:
            out = out + c * powers(x, m[0])[:, None, None] * powers(x, m[1])[None, :, None] * powers(x, m[2])[None, None, :]
    return out


def to_mono(c, d):
    pass
    from numpy.polynomial import chebyshev as Ch
    M = np.zeros((d + 1, d + 1))
    for k in range(d + 1):
        e = np.zeros(k + 1)
        e[k] = 1
        q = Ch.cheb2poly(e)
        M[k, :len(q)] = q
    a = np.einsum('kls,ka,lb,sc->abc', c[:d + 1, :d + 1, :d + 1], M, M, M)
    return {(i, j, k): complex(a[i, j, k]) for i in range(d + 1) for j in range(d + 1 - i) for k in range(d + 1 - i - j)}


def two(C, DG, n=17):
    pass
    N = 12
    x, TV, IV, TD = cd(n)
    cheb = lambda A: np.einsum('ai,bj,ck,ijk->abc', IV, IV, IV, A, optimize=True)
    back = lambda A: np.einsum('ia,jb,kc,abc->ijk', TV, TV, TV, A, optimize=True)
    P = [PB.poly(C, l) for l in range(N)]
    fl = lambda l: {m: complex(P[l][0][m], P[l][1][m]) / 2.0 ** S for m in P[l][0]}
    D = grid(fl(11), x)
    mid = n // 2
    h0 = np.sqrt(D[mid, mid, mid])
    q = D / h0 ** 2
    if np.max(abs(np.angle(q))) > 2.6:
        return None
    ch = cheb(h0 * np.sqrt(q))
    ch[TD > DG] = 0
    gm = to_mono(ch, DG)
    rnd = lambda z: (int(round(z.real * 2.0 ** S)), int(round(z.imag * 2.0 ** S)))
    gi = {m: rnd(z) for m, z in gm.items()}
    gR, gI = nest({m: a for m, (a, b) in gi.items()}), nest({m: b for m, (a, b) in gi.items()})
    nP = [(nest(P[l][0]), nest(P[l][1])) for l in range(N)]
    DR, DI = nP[11]
    sub = lambda a, b: add(3, a, neg(3, b))
    ER = sub(shl(3, S, DR), sub(mul(3, gR, gR), mul(3, gI, gI)))
    EI = sub(shl(3, S, DI), shl(3, 1, mul(3, gR, gI)))
    eR = bnd(3, ER) + (C['rinN'][11] << S)
    eI = bnd(3, EI) + (C['rinN'][N + 11] << S)
    best = None
    G = back(ch)
    for t in angle(h0) + np.linspace(-.7, .7, 29):
        co = cheb((np.exp(-1j * t) * G).real).real
        lo = 2 * co[0, 0, 0] - np.sum(abs(co))
        if best is None or lo > best[0]:
            best = (lo, t)
    if best[0] <= 0:
        return None
    a, b = int(round(math.cos(best[1]) * 2 ** 20)), int(round(math.sin(best[1]) * 2 ** 20))
    qn = add(3, mul(3, [[[a]]], gR), mul(3, [[[b]]], gI))
    M0 = int(round(sum(abs(v) for v in [cheb((np.exp(-1j * best[1]) * G).real).real[0, 0, 0]]) * 2.0 ** (S + 20)))
    gam = M0 - bnd(3, add(3, qn, [[[-M0]]]))
    if gam <= 0:
        return None
    num = (eR * eR + eI * eI) * (a * a + b * b)
    eps = math.isqrt(num // (gam * gam)) + 1
    while eps * eps * gam * gam < num:
        eps += 1
    gmax = l1(3, gR) + l1(3, gI)
    out = {'DG': DG, 'g': gi, 'ab': [a, b], 'M0': M0, 'gam': gam, 'eR': eR, 'eI': eI, 'eps': eps, 'gmax': gmax, 'mem': {}}
    ms3 = [m for m in PB.monos(C['DC'])]
    for s in (1, -1):
        st, rin = [], [0] * 14
        for j in (0, 1):
            st.append(C['cen_st'][j])
            rin[j], rin[7 + j] = C['rinN'][j], C['rinN'][N + j]
        for j in range(2, 7):
            cR, cI = nP[j]
            if j < 6:
                vR, vI = nP[5 + j]
                pR = sub(mul(3, gR, vR), mul(3, gI, vI))
                pI = add(3, mul(3, gR, vI), mul(3, gI, vR))
                rv = C['rinN'][5 + j] + C['rinN'][N + 5 + j]
                Vm = l1(3, vR) + l1(3, vI) + rv
            else:
                pR, pI, rv, Vm = shl(3, S, gR), shl(3, S, gI), 0, 1 << S
            zR = add(3, shl(3, S, cR), pR if s > 0 else neg(3, pR))
            zI = add(3, shl(3, S, cI), pI if s > 0 else neg(3, pI))
            fz = {m: complex(v, 0) for m, v in flat(zR).items()}
            for m, v in flat(zI).items():
                fz[m] = fz.get(m, 0) + 1j * v
            cz = cheb(grid({m: v / 2.0 ** 128 for m, v in fz.items()}, x))
            cz[TD > 3] = 0
            R = {m: rnd(z) for m, z in to_mono(cz, 3).items()}
            RR, RI = nest({m: a_ for m, (a_, b_) in R.items()}), nest({m: b_ for m, (a_, b_) in R.items()})
            fR = bnd(3, sub(zR, shl(3, S, RR)))
            fI = bnd(3, sub(zI, shl(3, S, RI)))
            extra = eps * Vm + gmax * rv
            rin[j] = -(-(fR + extra) >> S) + C['rinN'][j] + 1
            rin[7 + j] = -(-(fI + extra) >> S) + C['rinN'][N + j] + 1
            st.append([[PB.enc([R.get(m, (0, 0))[0] for m in ms3], C['wd']), PB.enc([R.get(m, (0, 0))[1] for m in ms3], C['wd'])]])
        out['mem'][s] = dict(DC=C['DC'], wd=C['wd'], N=7, pcs=C['pcs'], cen_st=st, rinN=rin, LR=C['LR'], LM=C['LM'], DY=C['DY'])
    return out
