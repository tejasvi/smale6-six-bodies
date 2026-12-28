import collections
import json
import math
import os
import sys
import time

import numpy as np
from fractions import Fraction as Fr

sys.path.insert(0, '@ROOT@/p21/py')
import ds_pole_cover_v24 as V
G, D5, T, C, E, R = V.G, V.D5, V.T, V.C, V.E, V.R
LADE, LIGHT = V.LADE, V.LIGHT
RATIO = ((Fr(2295, 10000), 125, 8), (Fr(1, 4), 15625, 2197), (Fr(27, 100), 1000000, 300763), (Fr(3, 10), 15625, 12167), (Fr(32, 100), 1, 1))
sys.path += ['@ROOT@/p22/mixtm/py', '@ROOT@/p20/mixk/py']
import mixkins_twin_v1 as KI


def progtree(chart):
    P, g = [], {}

    def add(n, *ins):
        P.append(tuple(g[x] if isinstance(x, str) and k else x for k, x in enumerate(ins)))
        g[n] = len(P) - 1
    for n, i in (('r2', 0), ('r3', 1), ('s', 2), ('a', 3), ('z1', 4), ('z2', 5), ('z3', 6), ('z4', 7), ('z5', 8)):
        add(n, 'v', i)
    for x in (('one', 'c', 1, 0), ('t', 'p', 's', 3), ('it', 'k', 't', 0, 1), ('c', 's', 'one', 'it'), ('cb', 'a', 'one', 'it'), ('r2a', 'm', 'r2', 'a'), ('r2ac', 'm', 'r2a', 'c'), ('P', 'a', 'cb', 'r2ac'),
              ('rc', 'm', 'r3', 'c'), ('rc2', 'p', 'rc', 2), ('a2', 'p', 'a', 2), ('Aq', 's', 'a2', 'one'), ('P2', 'p', 'P', 2), ('Cq', 's', 'P2', 'rc2'), ('ar', 'm', 'a2', 'rc2'), ('Mq', 's', 'P2', 'ar')):
        add(*x)
    if chart == 'factored_mix1':
        for x in (('d12', 'm', 'z1', 'z3'), ('d13', 'm', 'z2', 'z4'), ('x3', 'p', 'z1', 3), ('y3', 'p', 'z2', 3), ('dd', 's', 'x3', 'y3'), ('D', 'm', 'rc2', 'dd'), ('iD', 'i', 'D'), ('w', 'm', 'z1', 'z2'), ('d23', 'm', 'w', 'z5')):
            add(*x)
    else:
        for x in (('d12', 'v', 6), ('d13', 'v', 7), ('x3', 'p', 'z1', 3), ('y3', 'p', 'z2', 3), ('dd', 's', 'one', 'y3'), ('D', 'm', 'rc2', 'dd'), ('iD', 'i', 'D'), ('d23', 'v', 8)):
            add(*x)
    for x in (('e12', 'p', 'd12', 2), ('e13', 'p', 'd13', 2), ('T12', 'm', 'e12', 'd12'), ('T13', 'm', 'e13', 'd13'), ('T23', 'p', 'd23', 3),
              ('A1', 'm', 'rc2', 'T12'), ('A1b', 'm', 'A1', 'Aq'), ('A2', 'm', 'T13', 'Cq'), ('A3', 'm', 'T23', 'Mq')):
        add(*x)
    if chart == 'factored_mix1':
        for x in (('n1', 's', 'A1b', 'A2'), ('N', 'a', 'n1', 'A3'), ('q', 'm', 'N', 'iD'), ('b1', 'm', 'y3', 'A1b'), ('b2', 'm', 'x3', 'A2')):
            add(*x)
    else:
        for x in (('n1', 's', 'A1b', 'A2'), ('n2', 'm', 'x3', 'n1'), ('N', 'a', 'n2', 'A3'), ('q', 'm', 'N', 'iD'), ('b1', 'm', 'y3', 'A1b')):
            add(*x)
        g['b2'] = g['A2']
    for x in (('b3', 's', 'b1', 'b2'), ('Gr', 'a', 'b3', 'A3'), ('gg', 'm', 'Gr', 'iD'),
              ('k1', 'm', 'e12', 'Aq'), ('i1', 'i', 'k1'), ('k2', 'm', 'e13', 'Cq'), ('i2', 'i', 'k2'), ('f1', 'm', 'r2', 'i1'), ('f2', 'm', 'r3', 'rc2'), ('f3', 'm', 'f2', 'i2'), ('F', 'a', 'f1', 'f3'), ('F3', 'p', 'F', 3), ('g2', 'p', 'gg', 2),
              ('V0', 'm', 'F3', 'g2'), ('V', 'n', 'V0'),
              ('ca', 'j', 'a'), ('aa', 'm', 'a', 'ca'), ('cq', 'm', 'c', 'cb'), ('s1', 'm', 'aa', 'cq'), ('s2', 'm', 'r2', 's1'), ('c2', 'p', 'c', 2), ('s3', 'm', 'a', 'c2'), ('sw', 'a', 's2', 's3')):
        add(*x)
    return P, (g['q'], g['V'], g['sw'])


Z = 2 ** 64
INF = 1e30


def main():
    recf, leaff, outp, MAXD, MAXN = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    DEGS = [int(x) for x in os.environ.get('DEG', '3').split(',')]
    PRICE = {3: .8, 4: 1.2, 5: 2.0}
    MH = '@ROOT@/p24/lean/MixHoTM/'
    RW = {'factored_mix1': G.read_named(MH + 'RowsFM1.lean', 'prog', 'out'), 'huge_mix1': G.read_named(MH + 'RowsHM1.lean', 'prog', 'out')}
    PR = {c_: progtree(c_) for c_ in RW}
    LFT = dict(x.split('\t')[:2] for x in open(os.environ['LIFTS']).read().splitlines()) if os.environ.get('LIFTS') else {}
    want = {}
    for ln in open(leaff).read().splitlines()[1:]:
        f = ln.split('\t')
        want[f[0]] = f
    fo = open(outp, 'w')
    fo.write('record_id\tinfo\tpath_lean\tok\tleaves\tdepth\ttree\tkinds\tsecs\tnodes\tdeg\n')
    KW = T.mk_kit(DEGS[0], 64, 192)
    S = KW.S
    ab = lambda x: T.n1(KW, x) + x.e
    lw = lambda x: max(0, 2 * abs(R.c0(KW, x)) - T.n1(KW, x) - x.e)
    u2 = lambda z: ab(z[0]) ** 2 + ab(z[1]) ** 2
    l2 = lambda z: lw(z[0]) ** 2 + lw(z[1]) ** 2
    conj = lambda z: (z[0], T.pneg(z[1]))

    def tight(x):
        c = 2 * abs(R.c0(KW, x))
        return (T.n1(KW, x) + x.e) / c if c else INF
    for ln in open(recf):
        r = json.loads(ln)
        rid = r.get('census_id') or r['id']
        if rid not in want:
            continue
        t0 = time.time()
        o = r['orders']
        gR, gM, cd, yd = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        pc, h = [int(v) for v in r['box']['pc']], [int(v) for v in r['box']['h']]
        Ks = [T.mk_kit(g, 64, r['kit']['W']) for g in range(max(gR, gM, cd, yd) + 1)]
        ch = r['chart']
        PT, OT = PR[ch]
        lifts = LFT.get(rid, 'AB')
        X, _y = C.newton(Ks, 3, 6, cd, yd, pc, h, [tuple(v) for v in r['seed']['x0']], [[tuple(v) for v in w] for w in r['seed']['Y0']], *RW[ch])
        KM = Ks[gM]
        env0 = E.envMof(Ks[gR], KM, 6, pc, h, r['radii']['rR'], r['radii']['rI'], E.xR(Ks[gR], Ks[cd], X))
        st = dict(n=0, why='')

        def test(env, bx):
            st['n'] += 1
            e = [T.ccast(KM, KW, z) for z in env]
            regs, fl = KI.kvalues(KW, e, PT)
            if not fl:
                return None, 1e6
            q2, vv, sw = [regs[x] for x in OT]
            side = E.posT(KW, sw[0]) or E.negT(KW, sw[0])
            vW = 0. if side else tight(sw[0])
            re_ = (lifts == 'A' and E.negT(KW, q2[0])) or (lifts == 'B' and E.posT(KW, q2[0]))
            if E.posT(KW, q2[1]) or E.negT(KW, q2[1]) or re_:
                return 'mu', 0.
            c_ = R.c0(KW, q2[0])
            vm = min(tight(q2[1]), tight(q2[0]) if (lifts == 'A' and c_ < 0) or (lifts == 'B' and c_ > 0) else INF)
            one2 = 1 << (2 * S)
            W2 = Fr(u2(vv), one2)
            u0, b_ = Fr(u2(q2), one2), Fr(l2(q2), one2)
            r2, r3, s0 = bx[0][0], bx[1][0], bx[2][0]
            A, B_ = 1 + r2 + r3, r2 + r3 + r2 * r3
            best = vm
            rl = [k for k, x in enumerate(LIGHT) if x[0] <= s0]
            if rl:
                k = rl[-1]
                a = Fr(LIGHT[k][1], LIGHT[k][2]) - 1
                c1, c2 = a ** 2 * u0 / A ** 2, W2 * A ** 2 / B_ ** 6
                if c1 <= 1 and c2 <= 1 and side:
                    return 'l%d' % k, 0.
                best = min(best, max(vW, float(c1) ** .5, float(c2) ** .5) if c1 < INF and c2 < INF else INF)
            ph = None
            for q0 in ([Fr(0)] + ([Fr(int(min(float(b_), 1e30) ** .5 * (1 - 1e-9) * 2 ** 40), 2 ** 40)] if b_ > 0 else [])):
                if q0 ** 2 > b_:
                    continue
                ph = ph or phase(vv[1], q2[1])
                sgn, vS, mul = ph
                rr = [k for k, x in enumerate(RATIO) if x[0] <= s0]
                re = [k for k, x in enumerate(LADE) if Fr(int(round(x[0] * 10 ** 5)), 10 ** 5) <= s0]
                base = W2 * (A + q0) ** 2 / (B_ + q0 * A) ** 6
                if rr:
                    k = rr[-1]
                    c = base * Fr(RATIO[k][1], RATIO[k][2]) ** 2
                    if sgn and side and c <= 1:
                        return 'r%d:%d:%d:%d' % ((k, int(q0 * Z)) + mul), 0.
                    best = min(best, max(vW, vS, float(c) ** .5 if c < INF else INF))
                if re and q0 > 0:
                    k = re[-1]
                    ep = Fr(LADE[k][1], LADE[k][2])
                    c = max(base, W2 / (ep ** 6 * q0 ** 10))
                    if sgn and side and c <= 1:
                        return 'e%d:%d:%d:%d' % ((k, int(q0 * Z)) + mul), 0.
                    best = min(best, max(vW, vS, float(c) ** .5 if c < INF else INF))
            return None, min(max(best, 1.0), 1e6)

        def phase(yi, zi):
            if E.posT(KW, yi) or E.negT(KW, yi):
                return True, 0., (1, 0)
            a, b = T.digits(KW, yi), T.digits(KW, zi)
            ks = sorted(a)
            fa, fb = [float(a[t]) for t in ks], [float(b[t]) for t in ks]
            sa, sb = max(map(abs, fa)) or 1., max(map(abs, fb)) or 1.
            va, vb = np.array(fa) / sa, np.array(fb) / sb
            ea, eb = float(yi.e) / sa, float(zi.e) / sb
            with np.errstate(all='ignore'):
                k = np.where(vb != 0, -va / vb, 0.)
            k = np.concatenate([k[np.isfinite(k) & (np.abs(k) < 1e6)], [0.]])
            i0 = ks.index((0, 0, 0))
            c = np.abs(va[i0] + k * vb[i0])
            r_ = np.abs(va[None, :] + k[:, None] * vb[None, :]).sum(1) - c + ea + np.abs(k) * eb
            with np.errstate(all='ignore'):
                t = np.where(c > 0, r_ / c, INF)
            i = int(t.argmin())
            if not t[i] < 1:
                return False, float(min(t[i], 1e6)), None
            kap = float(k[i]) * sa / sb
            m = 20
            al, be = 1 << m, int(round(kap * (1 << m)))
            if abs(kap) > 2 ** 20:
                al, be = 1, int(round(kap))
            elif 0 < abs(kap) < 2. ** -10:
                q = int(-math.floor(math.log2(abs(kap)))) + 12
                al, be = 1 << q, int(round(kap * 2. ** q))
            w = T.padd(KW, T.pscale(KW, al, yi), T.pscale(KW, be, zi))
            if E.posT(KW, w) or E.negT(KW, w):
                return True, 0., (al, be)
            return False, 1.0, None

        def halves(env, bx, ax):
            m = (bx[ax][0] + bx[ax][1]) / 2
            return [(R.envRestr(KM, ax, hi, env), [((b[0], m) if not hi else (m, b[1])) if k == ax else b for k, b in enumerate(bx)]) for hi in (False, True)]
        leaves, dep = [0], [0]
        kinds = collections.Counter()
        lim = [MAXN]

        def go(env, bx, d, tst):
            lf, sc = tst
            if lf:
                leaves[0] += 1
                dep[0] = max(dep[0], d)
                kinds[lf.split(':')[0]] += 1
                return lf
            if d >= MAXD or leaves[0] > lim[0]:
                st['why'] = 'depth or leaves, score %.3g at s %.4f' % (sc, float(bx[2][0]))
                return None
            bst = None
            for ax in range(3):
                hv = halves(env, bx, ax)
                ts = [test(*x) for x in hv]
                c = sum(0.5 if t[0] else 1 + min(t[1], 1e4) for t in ts)
                if bst is None or c < bst[0]:
                    bst = (c, ax, hv, ts)
                if ts[0][0] and ts[1][0]:
                    break
            _c, ax, hv, ts = bst
            lo = go(hv[0][0], hv[0][1], d + 1, ts[0])
            if lo is None:
                return None
            hi = go(hv[1][0], hv[1][1], d + 1, ts[1])
            return None if hi is None else '(%d %s %s)' % (ax, lo, hi)
        bx = [(Fr(pc[k] - abs(h[k]), Z), Fr(pc[k] + abs(h[k]), Z)) for k in range(3)]
        best_ = None
        for deg in DEGS:
            KW = Ks[deg]
            leaves[0], dep[0] = 0, 0
            kinds.clear()
            if best_:
                lim[0] = min(MAXN, int(best_[0] / PRICE[deg]))
            tr = go(env0, bx, 0, test(env0, bx))
            if tr is not None and (best_ is None or leaves[0] * PRICE[deg] < best_[0]):
                best_ = (leaves[0] * PRICE[deg], deg, tr, leaves[0], dep[0], ','.join('%s=%d' % kv for kv in sorted(kinds.items())))
        ok = best_ is not None
        fo.write('\t'.join([rid, want[rid][1], '[]', str(ok), str(best_[3]) if ok else '0', str(best_[4]) if ok else '-', best_[2] if ok else '-', best_[5] if ok else 'last: ' + st['why'], '%.1f' % (time.time() - t0), str(st['n']), str(best_[1]) if ok else '-']) + '\n')
        fo.flush()


if __name__ == '__main__':
    main()
