#!/usr/bin/env python3
import itertools, time
import numpy as np
import fit_model as UF

def wsep(d, lib, maxdepth=14, maxbox=400):
    MR, RB2, B, ly, kept, iv = lib
    FE = MR.L.FE
    ONE = 1 << 60
    t0 = time.time()
    deg = int(d['layout']['d'])
    D = 2 * deg + 1
    cs, hs = ([int(x) for x in d['box']['cs']], [int(x) for x in d['box']['hs']])
    h = [x / ONE for x in hs]
    Q, RR = ([], [])
    node = lambda n: np.cos(np.pi * (np.arange(n) + 0.5) / n)
    G = np.array(list(itertools.product(node(9), node(7), node(7))))
    old = MR.UQ
    try:
        for c in d['wclasses']:
            LV = []
            for x in c['leaves']:
                a, b = (RB2.dec_comp(ly, kept, iv(v)) for v in x['rec']['cen'][2])
                m, g = B.mk(ly, a, b)
                if not g:
                    return 'centre 2 of class %s' % c['census']
                da, db = (FE.digits_of(ly, a), FE.digits_of(ly, b))
                K = np.array([(j % D, j // D % D, j // (D * D)) for j in sorted(set(da) | set(db))])
                v = np.array([complex(da.get(j, 0), db.get(j, 0)) / ONE for j in sorted(set(da) | set(db))])
                LV.append(([int(y) for y in x['cs']], [int(y) for y in x['hs']], m, iv(x['rec']['rad'][2]), K, v))
            val = np.zeros(len(G), complex)
            for n, t in enumerate(G):
                P = [cs[i] + hs[i] * t[i] for i in range(3)]
                l = min(LV, key=lambda l: max((abs(P[i] - l[0][i]) / l[1][i] for i in range(3))))
                s = np.array([(P[i] - l[0][i]) / l[1][i] for i in range(3)])
                val[n] = (l[5] * np.prod(s[None, :] ** l[4], axis=1)).sum()
            best = None
            for a, b in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 4), (6, 4), (6, 5)):
                E = [k for k in itertools.product(range(a + 1), range(b + 1), range(b + 1)) if k[1] + k[2] <= b and sum(k) <= max(a, b)]
                M = np.stack([G[:, 0] ** k[0] * G[:, 1] ** k[1] * G[:, 2] ** k[2] for k in E], 1)
                w = np.linalg.lstsq(M, val, rcond=None)[0]
                q = UF.build(MR, {k: complex(z) for k, z in zip(E, w)}, cs, h, lambda k: True)
                MR.UQ = q
                try:
                    R = max((MR.near(l[2], MR.uq_mod(l[0], l[1]), l[3]) for l in LV))
                except AssertionError:
                    continue
                if best is None or R < best[0] * 0.8:
                    best = (R, q, '%d/%d' % (a, b))
            if best is None:
                return 'no polynomial for class %s' % c['census']
            Q.append(best[1])
            RR.append(best[0])
            print('WQ %s degree %s R 2^%.1f' % (c['census'], best[2], np.log2(best[0] / ONE)), flush=True)
        cache = {}

        def mod(i, b):
            if (i, b) not in cache:
                MR.UQ = Q[i]
                m, f = MR.uq_mod(list(b[0]), list(b[1]))
                assert f
                cache[i, b] = (m[0], m[1], m[2], m[3] + RR[i])
            return cache[i, b]
        out = []
        nb = [0]

        def tree(i, j, b, dep):
            x = B.sub(mod(i, b), mod(j, b))
            if B.loGt(ly, x, 0):
                nb[0] += 1
                return ['L', list(b[0]), list(b[1])]
            if dep == 0 or nb[0] > maxbox:
                return None
            p, q = (FE.digits_of(ly, x[0]), FE.digits_of(ly, x[1]))
            lin = [abs(p.get(D ** k, 0)) + abs(q.get(D ** k, 0)) for k in range(3)]
            a = max(range(3), key=lambda k: lin[k])
            c0, h0 = b
            if h0[a] % 2:
                return None
            hh = h0[a] // 2
            put = lambda t, v: tuple((v if k == a else t[k] for k in range(3)))
            l = tree(i, j, (put(c0, c0[a] - hh), put(h0, hh)), dep - 1)
            if l is None:
                return None
            r = tree(i, j, (put(c0, c0[a] + hh), put(h0, hh)), dep - 1)
            return None if r is None else ['N', a, c0[a], l, r]
        n = len(Q)
        per = []
        for i in range(n):
            for j in range(i + 1, n):
                nb[0] = 0
                t = tree(i, j, (tuple(cs), tuple(hs)), maxdepth)
                if t is None:
                    return 'classes %s and %s not apart by polynomials (%d boxes)' % (d['wclasses'][i]['census'], d['wclasses'][j]['census'], nb[0])
                out.append([i, j, t])
                per.append(nb[0])
    finally:
        MR.UQ = old
    d['wq'], d['wqR'], d['wqD'], d['wbad'] = (Q, RR, out, [])
    print('WSEP boxes per pair %s, %.1f s' % (per, time.time() - t0), flush=True)
    return None

def wsepk(d, lib):
    MR, RB2, B, ly, kept, iv = lib
    W = []
    for c in d['wclasses']:
        H = []
        for k in (4, 5, 6):
            M = []
            for x in c['leaves']:
                a, b = (RB2.dec_comp(ly, kept, iv(v)) for v in x['rec']['cen'][k])
                m, g = B.mk(ly, a, b)
                r = iv(x['rec']['rad'][k])
                if not g:
                    return 'centre %d of class %s' % (k, c['census'])
                p, q = (B.dig0(ly, a), B.dig0(ly, b))
                M.append((m, r, p, q, MR.near(m, (B.cst(p, q), True), r)))
            if len(M) == 1:
                H.append(M[0][2:])
                continue
            p = ((max((t[2] + t[4] for t in M)) + min((t[2] - t[4] for t in M))) // 2, (max((t[3] + t[4] for t in M)) + min((t[3] - t[4] for t in M))) // 2)
            H.append((p[0], p[1], max((MR.near(m, (B.cst(*p), True), r) for m, r, *_ in M))))
        W.append(H)
    er = lambda a, b: (abs(a[0]) + abs(a[1])) * b[2] + (abs(b[0]) + abs(b[1])) * a[2] + a[2] * b[2]
    pr = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def far(a, b, a1, b1):
        p, q = (pr(a, b), pr(a1, b1))
        return (er(a, b) + er(a1, b1)) ** 2 < (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
    for i in range(len(W)):
        for j in range(i + 1, len(W)):
            g, h = (W[i], W[j])
            if not (far(g[0], g[1], h[0], h[1]) or far(g[0], g[2], h[0], h[2]) or far(g[1], g[2], h[1], h[2])):
                return 'classes %s and %s not apart by products' % (d['wclasses'][i]['census'], d['wclasses'][j]['census'])
    d['wk'], d['wbad'] = ([[list(x) for x in h] for h in W], [])
    print('WSEPK radii of z4 z5 z6: %s' % ' '.join(('%.2g/%.2g/%.2g' % tuple((x[2] / 2 ** 60 for x in h)) for h in W)), flush=True)
    return None
