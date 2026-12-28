#!/usr/bin/env python3
import collections, math

def build(MR, co, ci, h, keep):
    ONE = MR.ONE
    e = [int(math.floor(-math.log2(x) + 1e-12)) for x in h]
    s = [1.0 / (h[i] * 2.0 ** e[i]) for i in range(3)]
    E = {}
    for k, v in co.items():
        if keep(k):
            w = complex(v) * s[0] ** k[0] * s[1] ** k[1] * s[2] ** k[2]
            E[k] = (int(round(w.real * ONE)), int(round(w.imag * ONE)))

    def horner(E, v):
        if v == 3:
            a = E.get((0, 0, 0), (0, 0))
            return ['c', a[0], a[1]]
        sub = collections.defaultdict(dict)
        for k, x in E.items():
            kk = list(k)
            p = kk[v]
            kk[v] = 0
            sub[p][tuple(kk)] = x
        K = max(sub) if sub else 0
        q = horner(sub[K], v + 1)
        for p in range(K - 1, -1, -1):
            q = ['a', horner(sub[p], v + 1), ['m', v, q]]
        return q
    return dict(e=e, g=list(ci), q=horner(E, 0), d=0)

def size(q):
    return 0 if q[0] == 'c' else size(q[1]) + size(q[2]) if q[0] == 'a' else 1 + size(q[2])

def best(MR, B, co, cs, hs, cenm, w0=0, log=None):
    ONE = MR.ONE
    h = [x / ONE for x in hs]
    out = []
    L = []
    for a in (2, 3, 4, 5, 6, 8):
        for b in (1, 2, 3, 4):
            L.append(('%d/%d' % (a, b), lambda k, a=a, b=b: k[0] <= a and k[1] + k[2] <= b and (k[0] + k[1] + k[2] <= max(a, b))))
    old = MR.UQ
    for nm, keep in L:
        q = build(MR, co, cs, h, keep)
        MR.UQ = q
        try:
            w = MR.near(cenm, MR.uq_mod(cs, hs), w0)
        except AssertionError:
            continue
        out.append((w, size(q['q']), nm, q))
    MR.UQ = old
    if not out:
        return None
    m = min((x[0] for x in out))
    x = min((x for x in out if x[0] <= m * 5 // 4 + 1), key=lambda x: x[1])
    if log is not None:
        log.extend(('%s:%.1e' % (y[2], y[0] / ONE) for y in sorted(out)[:6]))
    return (x[0], x[2], x[3])
