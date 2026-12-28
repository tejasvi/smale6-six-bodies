import json
import sys
import math
import time

sys.path.insert(0, '@ROOT@/p09/py')
import ds_diag_v2 as G
import ds_cover_v5 as D5

T, C, E, R = G.T, G.C, G.E, G.R
sys.path.insert(0, '@ROOT@/p21/py')
import os
import pmfast_v1
import numpy as np
STAT = pmfast_v1.install(T, R, E, check=os.environ.get('PMCHECK') == '1')
ROWS = '@ROOT@/p24/lean/MixHoTM/RowsPM1.lean'


def prog(mode):
    P, reg = [], {}

    def add(n, *ins):
        reg[n] = len(P)
        P.append(tuple(ins))
        return reg[n]
    g = lambda n: reg[n]
    for n, i in (('r2', 0), ('r3', 1), ('s', 2), ('te', 3), ('sg', 4), ('a', 5), ('z1', 6), ('z2', 7), ('lam', 8), ('z4', 9), ('z5', 10)):
        add(n, 'v', i)
    add('one', 'c', 1, 0)
    add('t', 'p', g('s'), 3)
    add('it', 'k', g('t'), 0, 1)
    add('c', 's', g('one'), g('it'))
    add('cb', 'a', g('one'), g('it'))
    add('r2a', 'm', g('r2'), g('a'))
    add('r2ac', 'm', g('r2a'), g('c'))
    add('P', 'a', g('cb'), g('r2ac'))
    add('a2', 'p', g('a'), 2)
    add('P2', 'p', g('P'), 2)
    add('r32', 'p', g('r3'), 2)
    add('c2', 'p', g('c'), 2)
    add('rc', 'm', g('r32'), g('c2'))
    add('Aq', 's', g('a2'), g('one'))
    add('Cq', 's', g('P2'), g('rc'))
    add('e1', 'a', g('one'), g('z1'))
    add('f1', 'a', g('one'), g('z2'))
    add('E', 'p', g('e1'), 2)
    add('F', 'p', g('f1'), 2)
    add('u', 'p', g('z4'), 3)
    add('v', 'p', g('z5'), 3)
    add('a2E', 'm', g('a2'), g('E'))
    add('X', 'm', g('a2E'), g('Cq'))
    add('uP2', 'm', g('u'), g('P2'))
    add('muP2', 'n', g('uP2'))
    add('mP2', 'n', g('P2'))
    add('rF', 'm', g('rc'), g('F'))
    add('y1', 'a', g('mP2'), g('rF'))
    add('y2', 'm', g('v'), g('y1'))
    add('y3', 's', g('muP2'), g('y2'))
    add('uv', 'm', g('u'), g('v'))
    add('uvrF', 'm', g('uv'), g('rF'))
    add('y4', 'a', g('y3'), g('uvrF'))
    add('N1a', 'm', g('X'), g('y4'))
    add('z42', 'p', g('z4'), 2)
    add('w1', 'm', g('z42'), g('F'))
    add('w2', 'm', g('w1'), g('P2'))
    add('Y', 'm', g('w2'), g('Aq'))
    add('vrc', 'm', g('v'), g('rc'))
    add('mvrc', 'n', g('vrc'))
    add('a2u', 'm', g('a2'), g('u'))
    add('a2urc', 'm', g('a2u'), g('rc'))
    add('x1', 'a', g('mvrc'), g('a2urc'))
    add('uvrc', 'm', g('uv'), g('rc'))
    add('mAq', 's', g('one'), g('a2'))
    add('x2', 'm', g('uvrc'), g('mAq'))
    add('x3', 'a', g('x1'), g('x2'))
    add('N1b', 'm', g('Y'), g('x3'))
    add('Nt', 'a', g('N1a'), g('N1b'))
    add('P3', 'p', g('P'), 3)
    add('c3', 'p', g('c'), 3)
    add('a3', 'p', g('a'), 3)
    add('r33', 'p', g('r3'), 3)
    add('f3', 'p', g('f1'), 3)
    add('e3', 'p', g('e1'), 3)
    add('d1', 'm', g('sg'), g('f3'))
    add('d1P', 'm', g('d1'), g('P3'))
    add('d2', 'm', g('te'), g('a3'))
    add('d3', 'm', g('d2'), g('r33'))
    add('d4', 'm', g('d3'), g('e3'))
    add('d5', 'm', g('d4'), g('c3'))
    add('Dp', 'a', g('d1P'), g('d5'))
    add('AC', 'm', g('Aq'), g('Cq'))
    if mode == 'sq':
        add('Nt2', 'p', g('Nt'), 2)
        add('N', 'm', g('rc'), g('Nt2'))
        add('Dp2', 'p', g('Dp'), 2)
        add('AC2', 'p', g('AC'), 2)
        add('uv2', 'p', g('uv'), 2)
        add('D1', 'm', g('lam'), g('uv2'))
        add('D2', 'm', g('D1'), g('Dp2'))
        add('D', 'm', g('D2'), g('AC2'))
        return P, (g('N'), g('D')), None
    add('rcc', 'm', g('r3'), g('c'))
    add('N', 'm', g('rcc'), g('Nt'))
    add('D1', 'm', g('uv'), g('Dp'))
    add('D', 'm', g('D1'), g('AC'))
    return P, (g('N'), g('D')), g('lam')


def gpoly(s0, s1, n=6):
    import numpy as np
    sc = .5 * (s0 + s1)
    x = np.cos((2 * np.arange(1, 65) - 1) * np.pi / 128)
    p = sc + .5 * (s1 - s0) * x
    M = np.stack([p ** k * (p / sc) ** 3 for k in range(n + 1)], 1)
    sclv = np.abs(M).max(0)
    c = np.linalg.lstsq(M / sclv, np.ones(64), rcond=None)[0] / sclv
    return [int(round(v * 2 ** 40)) for v in c]


from fractions import Fraction as Fr
LIGHT = ((Fr(2182, 10000), 372, 100), (Fr(2293, 10000), 3562, 1000), (Fr(24, 100), 3425, 1000), (Fr(1, 4), 3308, 1000), (Fr(26, 100), 3201, 1000), (Fr(27, 100), 3103, 1000), (Fr(28, 100), 3012, 1000), (Fr(3, 10), 2851, 1000), (Fr(32, 100), 2712, 1000), (Fr(35, 100), 2539, 1000), (Fr(3, 8), 2418, 1000), (Fr(2, 5), 2315, 1000), (Fr(425, 1000), 2227, 1000), (Fr(45, 100), 2152, 1000), (Fr(475, 1000), 2087, 1000), (Fr(505, 1000), 2019, 1000))
RATIO = ((Fr(2182, 10000), 4096, 1), (Fr(2293, 10000), 19683, 8), (Fr(1, 4), 9261, 8), (Fr(27, 100), 512, 1), (Fr(3, 10), 1331, 8), (Fr(32, 100), 2197, 27), (Fr(34986, 100000), 27, 1), (Fr(3, 8), 729, 64), (Fr(2, 5), 343, 64), (Fr(425, 1000), 343, 125), (Fr(4499, 10000), 216, 125), (Fr(4743, 10000), 9261, 8000), (Fr(505, 1000), 1, 1))
LADE = ((.2182, 21, 2000), (.2293, 131, 10000), (.24, 2, 125), (.25, 12, 625), (.26, 23, 1000), (.27, 137, 5000), (.28, 13, 400), (.30, 453, 10000), (.32, 1, 16), (.34986, 999, 10000), (.375, 1481, 10000), (.40, 441, 2000), (.425, 3381, 10000), (.4499, 2729, 5000), (.4743, 1, 1))


def progve(kx=0):
    P, g = [], {}

    def add(n, *ins):
        g[n] = len(P)
        P.append(tuple(g[x] if isinstance(x, str) and k else x for k, x in enumerate(ins)))
    for n, i in (('r2', 0), ('r3', 1), ('s', 2), ('te', 3), ('sg', 4), ('a', 5), ('z1', 6), ('z2', 7), ('lam', 8), ('z4', 9), ('z5', 10)):
        add(n, 'v', i)
    add('one', 'c', 1, 0)
    add('t', 'p', 's', 3)
    add('it', 'k', 't', 0, 1)
    add('c', 's', 'one', 'it')
    add('cb', 'a', 'one', 'it')
    add('r2a', 'm', 'r2', 'a')
    add('r2ac', 'm', 'r2a', 'c')
    add('P', 'a', 'cb', 'r2ac')
    add('e1', 'a', 'one', 'z1')
    add('f1', 'a', 'one', 'z2')
    add('ae', 'm', 'a', 'e1')
    add('Pf', 'm', 'P', 'f1')
    add('rc', 'm', 'r3', 'c')
    add('rc2', 'p', 'rc', 2)
    add('ae3', 'p', 'ae', 3)
    add('Pf3', 'p', 'Pf', 3)
    add('tae3', 'm', 'te', 'ae3')
    add('sPf3', 'm', 'sg', 'Pf3')
    add('rc3', 'p', 'rc', 3)
    add('d1', 'm', 'tae3', 'rc3')
    add('Dp', 'a', 'd1', 'sPf3')
    add('u', 'p', 'z4', 3)
    add('v', 'p', 'z5', 3)
    add('uv', 'm', 'u', 'v')
    add('a2', 'p', 'a', 2)
    add('Aq', 's', 'a2', 'one')
    add('P2', 'p', 'P', 2)
    add('g1', 'm', 'sPf3', 'Aq')
    add('g2', 'm', 'g1', 'uv')
    add('g3', 's', 'P2', 'rc2')
    add('g4', 'm', 'tae3', 'g3')
    add('g5', 'm', 'g4', 'rc')
    add('g6', 'm', 'g5', 'v')
    add('g7', 'm', 'a2', 'rc2')
    add('g8', 's', 'P2', 'g7')
    add('g9', 'm', 'g8', 'rc')
    add('g10', 'm', 'g9', 'u')
    add('g11', 'a', 'g2', 'g6')
    add('Gn', 's', 'g10', 'g11')
    add('p1', 'm', 'r2', 'g3')
    add('z42', 'p', 'z4', 2)
    add('p2', 'm', 'r3', 'rc2')
    add('p3', 'm', 'p2', 'z42')
    add('p4', 'm', 'p3', 'Aq')
    add('Pn', 'a', 'p1', 'p4')
    add('Pn3', 'p', 'Pn', 3)
    add('Gn2', 'p', 'Gn', 2)
    add('V0', 'm', 'Pn3', 'Gn2')
    add('Vn', 'n', 'V0')
    add('AC', 'm', 'Aq', 'g3')
    add('AC3', 'p', 'AC', 3)
    add('uv2', 'p', 'uv', 2)
    add('Dp2', 'p', 'Dp', 2)
    add('w1', 'm', 'AC3', 'uv2')
    add('UD', 'm', 'uv', 'Dp')
    add('Vd', 'm', 'w1', 'Dp2')
    if kx:
        P.append(('d', 1, 0, kx))
        g['kx'] = len(P) - 1
        add('Vns', 'm', 'Vn', 'kx')
        add('Vds', 'm', 'Vd', 'kx')
        return P, (g['Vns'], g['Vds'], g['Pn'], g['AC'], g['Gn'], g['UD'])
    return P, (g['Vn'], g['Vd'], g['Pn'], g['AC'], g['Gn'], g['UD'])


def up(K, z):
    return (((T.n1(K, z[0]) + z[0].e) ** 2 + (T.n1(K, z[1]) + z[1].e) ** 2) ** .5) / 2. ** K.S


def low(K, z):
    f = lambda x: max(0, 2 * abs(R.c0(K, x)) - T.n1(K, x) - x.e)
    a, b = f(z[0]) / 2. ** K.S, f(z[1]) / 2. ** K.S
    c = complex(R.c0(K, z[0]), R.c0(K, z[1])) / 2. ** K.S
    if c == 0:
        return max(a, b)
    w = c / abs(c)
    dr, di = T.digits(K, z[0]), T.digits(K, z[1])
    S = 2. ** K.S
    rest = sum(abs((complex(dr.get(t, 0), di.get(t, 0)) / S * w.conjugate()).real) for t in set(dr) | set(di) if sum(t)) + (z[0].e + z[1].e) / S
    return max(a, b, abs(c) - rest)


def main():
    recf, leaff, outp, CAP, mode = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), 'sqp'
    prR, ouR = G.read_named(ROWS, 'progR', 'outR')
    assert mode in ('sq', 'sqg', 'sqp')
    kp, ko = G.read_named('@ROOT@/other/lean/src/MixSE/KillPNM1.lean', 'progKN', 'outKN')
    o0, o1 = ko[0], ko[1]
    PD = int(sys.argv[5]) if len(sys.argv) > 5 else 9
    want = {}
    for ln in open(leaff).read().splitlines()[1:]:
        f = ln.split('\t')
        want[f[0]] = f
    if mode == 'root':
        sys.path.insert(1, '@ROOT@/p22/mixtm/py')
        import mixrecip_sqrt as SQ
    fo = open(outp, 'w')
    fo.write('record_id\tinfo\tpath_lean\tok\tleaves\tdepth\tcover\tpieces\tsecs\tinner\tscale\n')
    KWS = {}
    pv, vo = progve()
    for ln in open(recf):
        r = json.loads(ln)
        rid = r.get('census_id') or r['id']
        if rid not in want:
            continue
        t0 = time.time()
        o = r['orders']
        gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
        pc, h = [int(v) for v in r['box']['pc']], [int(v) for v in r['box']['h']]
        x0 = [tuple(v) for v in r['seed']['x0']]
        y0 = [[tuple(v) for v in row] for row in r['seed']['Y0']]
        rR, rI = r['radii']['rR'], r['radii']['rI']
        Ks = [T.mk_kit(g, 64, r['kit']['W']) for g in range(max(gR, gM, cdeg, ydeg) + 1)]
        X, Y = C.newton(Ks, 5, 6, cdeg, ydeg, pc, h, x0, y0, prR, ouR)
        env0 = E.envMof(Ks[gR], Ks[gM], 6, pc, h, rR, rI, E.xR(Ks[gR], Ks[cdeg], X))
        KM = Ks[gM]
        KW = KWS.setdefault(gM, T.mk_kit(gM, 128, 512))
        envw = [D5.cwide(KM, KW, z) for z in env0]
        st = dict(leaves=0, depth=0, r0=None)

        O = C.rops(KW)
        gc = gpoly((pc[2] - h[2]) / 2 ** 64, (pc[2] + h[2]) / 2 ** 64) if mode == 'sqg' else None
        MIX = R.TESTS['mixA']

        NP = [0]

        INNER = []
        KX = {}

        def polys(kt, d):
            if MIX(KW, kt):
                NP[0] += 1
                return 'leaf'
            if d >= PD:
                return None
            dig = T.digits(KW, kt[1])
            v = [sum(t[i] * abs(c) for t, c in dig.items()) for i in range(3)]
            ax = max(range(3), key=lambda i: v[i])
            if max(kt[0].e, kt[1].e) > 4 * max(abs(R.c0(KW, kt[0])), abs(R.c0(KW, kt[1]))):
                return None
            lo = polys(R.envRestr(KW, ax, False, [kt])[0], d + 1)
            hi = None if lo is None else polys(R.envRestr(KW, ax, True, [kt])[0], d + 1)
            return None if hi is None else (ax, lo, hi)

        def test(kt):
            if mode == 'sqp':
                n0 = NP[0]
                cv = polys(kt, 0)
                if cv is None:
                    NP[0] = n0
                    return False
                INNER.append(cv)
                return True
            if mode == 'sq':
                return MIX(KW, kt)
            return E.posT(KW, kt[1]) or E.negT(KW, kt[1])

        pass

        KAP = (2 ** 64 + pc[0] - h[0] + pc[1] - h[1]) // 2 ** 64
        KP2 = (2 ** 64 + pc[0] + h[0] + pc[1] + h[1]) // 2 ** 64 + 1
        ru = [(a, b) for x, a, b in LADE if (pc[2] - h[2]) * 10 ** 5 >= int(round(x * 10 ** 5)) * 2 ** 64]
        ru = ru[-1] if ru else None
        NN = max(8, -(-ru[1] // ru[0])) if ru else 0

        def energy(M):
            y, n0, n1, vn = M
            if ru is None or KAP < 1:
                st['why'] = 'no energy step'
                return False
            ab = lambda x: T.n1(KW, x) + x.e
            lo = lambda x: max(0, 2 * abs(R.c0(KW, x)) - T.n1(KW, x) - x.e)
            u1, uv = ab(n1[0]) ** 2 + ab(n1[1]) ** 2, ab(vn[0]) ** 2 + ab(vn[1]) ** 2
            l0, ly = lo(n0[0]) ** 2 + lo(n0[1]) ** 2, lo(y[0]) ** 2 + lo(y[1]) ** 2
            c1 = (NN * KP2) ** 4 * u1 <= l0
            c2 = (NN + 1) ** 2 * uv ** 2 * u1 <= NN ** 2 * KAP ** 6 * 2 ** (2 * KW.S) * ly * l0
            if not (c1 and c2):
                st['why'] = 'C1 %s C2 %s' % (c1, c2)
            return c1 and c2

        BX = {}

        def setbox(bx):
            r2, r3, s0 = bx[0][0], bx[1][0], bx[2][0]
            BX['A'], BX['B'] = 1 + r2 + r3, r2 + r3 + r2 * r3
            BX['rows'] = dict(e=[k for k, x in enumerate(LADE) if Fr(int(round(x[0] * 10 ** 5)), 10 ** 5) <= s0], r=[k for k, x in enumerate(RATIO) if x[0] <= s0], l=[k for k, x in enumerate(LIGHT) if x[0] <= s0])
        ms7 = np.array(T.monos(gM))
        gr = np.linspace(-1, 1, 5)
        UG = np.array([(a, b, c) for a in gr for b in gr for c in gr])
        PG = np.prod(UG[:, None, :] ** ms7[None, :, :], axis=2)
        ab = lambda x: T.n1(KW, x) + x.e
        lw = lambda x: max(0, 2 * abs(R.c0(KW, x)) - T.n1(KW, x) - x.e)
        u2 = lambda z: ab(z[0]) ** 2 + ab(z[1]) ** 2
        l2 = lambda z: lw(z[0]) ** 2 + lw(z[1]) ** 2

        def val(z):
            a, b = T.digits(KW, z[0]), T.digits(KW, z[1])
            v = np.array([complex(a[tuple(t)] / 2. ** KW.S, b[tuple(t)] / 2. ** KW.S) for t in ms7.tolist()])
            return PG @ v

        def choose(q2, F_, G_):
            rows, Ac, Bc = BX['rows'], BX['A'], BX['B']
            ang = np.abs(np.angle(q2))
            m = ang <= max(0.5, float(np.sort(ang)[min(8, len(ang) - 1)]))
            q = np.sqrt(np.abs(q2[m]))
            q0, q1, fm, gm = float(q.min()), float(q.max()), float(F_[m].max()), float(G_[m].max())
            w1 = max(fm ** 3 * gm ** 2, 1e-300)
            out = []
            for kd, shares in (('l', (0., .7, .85, .93)), ('r', (.6, .8, .9)), ('e', (.7, .85, .93))):
                if not rows[kd]:
                    continue
                k = rows[kd][-1]
                bst = None
                for sh in shares:
                    Ql = Fr(int(q0 * sh * 2 ** 64), 2 ** 64)
                    rb = (Bc + Ql * Ac) ** 3 / (Ac + Ql)
                    Qh = Fr(0)
                    if kd == 'l':
                        Qh, Wu = Fr(int(Ac / (Fr(LIGHT[k][1], LIGHT[k][2]) - 1) * 2 ** 64), 2 ** 64), rb
                        if q1 > 0.97 * float(Qh):
                            continue
                    elif kd == 'r':
                        Wu = rb / Fr(RATIO[k][1], RATIO[k][2])
                    else:
                        Wu = min(rb, Fr(LADE[k][1], LADE[k][2]) ** 3 * Ql ** 5)
                    x = float(Wu) / w1
                    if x < 1.03:
                        continue
                    sc = min(x, 50.) * (1 - sh) ** .5
                    if bst is None or sc > bst[0]:
                        t = min(x, 1e6) ** .2 * (1 - 1e-9)
                        Fu, Gu = Fr(int(fm * t * 2 ** 64), 2 ** 64), Fr(int(gm * t * 2 ** 64), 2 ** 64)
                        if Fu ** 3 * Gu ** 2 <= Wu:
                            bst = (sc, (kd, k, Ql, Qh, Fu, Gu))
                if bst:
                    out.append(bst)
            out.sort(key=lambda x: -x[0])
            return [x[1] for x in out]

        def both(M, d, c):
            z, y, n0, n1, pn, ac, gn, ud = M
            if MIX(KW, z):
                NP[0] += 1
                return 'leaf'
            kd, _k, ql, qh, fu, gu = c
            t = [ql ** 4 * u2(n1) <= 2 ** 256 * l2(n0), 2 ** 128 * u2(pn) <= fu ** 2 * l2(ac), 2 ** 128 * u2(gn) <= gu ** 2 * l2(ud),
                 (u2(n0) * 2 ** 256 <= qh ** 4 * l2(n1)) if kd == 'l' else (E.posT(KW, y[1]) or E.negT(KW, y[1]))]
            if all(t):
                NP[0] += 1
                return 'leaf'
            if d >= PD:
                st['why'] = 's2 %s: Q1 %s F1 %s G1 %s %s %s' % (kd, t[0], t[1], t[2], 'Q2' if kd == 'l' else 'ray', t[3])
                return None
            v = [0.0] * 3
            for w in [z[1]] + ([y[1]] if kd != 'l' and not t[3] else []) + ([pn[0], pn[1], ac[0], ac[1]] if not t[1] else []) + ([gn[0], gn[1], ud[0], ud[1]] if not t[2] else []) + ([n0[0], n0[1]] if not t[0] else []):
                dig = T.digits(KW, w)
                n = sum(abs(x) for x in dig.values()) or 1
                for t_, x in dig.items():
                    for k in range(3):
                        v[k] += t_[k] * abs(x) / n
            ax = max(range(3), key=lambda i: v[i])
            lo = both(R.envRestr(KW, ax, False, M), d + 1, c)
            hi = None if lo is None else both(R.envRestr(KW, ax, True, M), d + 1, c)
            return None if hi is None else (ax, lo, hi)

        def ve(envc):
            V = C.tvalues(O, envc, kp)
            if 'k' not in KX:
                U = C.tvalues(O, envc, pv)
                cz = lambda m: math.log2(max(abs(complex(R.c0(KW, m[0]), R.c0(KW, m[1]))) / 2. ** KW.S, 1e-300))
                KX['k'] = max(0, int(math.ceil((cz(U[vo[0]]) + cz(U[vo[1]]) - 180) / 2)))
                KX['p'] = progve(KX['k'])
            pv1, vo1 = KX['p']
            U = C.tvalues(O, envc, pv1)
            n0, n1 = C.tget(O, V, o0), C.tget(O, V, o1)
            vn, vd, pn, ac, gn, ud = [C.tget(O, U, x) for x in vo1]
            with np.errstate(all='ignore'):
                cand = choose(val(n0) / val(n1), np.abs(val(pn) / val(ac)), np.abs(val(gn) / val(ud)))
            if not cand:
                st['why'] = 'no step'
                return None
            M = [O.mul(n0, (n1[0], T.pneg(n1[1]))), O.mul(vn, (vd[0], T.pneg(vd[1]))), n0, n1, pn, ac, gn, ud]
            for kd, k, Ql, Qh, Fu, Gu in cand:
                p0 = NP[0]
                q = (kd, k, int(Ql * 2 ** 64), int(Qh * 2 ** 64), int(Fu * 2 ** 64), int(Gu * 2 ** 64))
                r = both(M, 0, q)
                if r is not None:
                    return (q, r)
                NP[0] = p0
            return None

        def search(envc, depth, bx):
            setbox(bx)
            kt = D5.kmulS(KW, envc, kp, o0, o1, 0, 0)
            if gc:
                q = O.cstD(gc[-1], 0, 40)
                for v in gc[-2::-1]:
                    q = O.add(O.mul(q, envc[2]), O.cstD(v, 0, 40))
                kt = O.mul(kt, q)
            if st['r0'] is None:
                st['r0'] = D5.ratio(KW, kt)
            okv = test(kt)
            if okv:
                INNER[-1] = ('mu', INNER[-1])
            else:
                n0 = NP[0]
                r = ve(envc)
                if r is None:
                    NP[0] = n0
                else:
                    INNER.append(('s2:%s%d:%d:%d:%d:%d' % r[0], r[1]))
                    okv = True
            if okv:
                st['leaves'] += 1
                st['depth'] = max(st['depth'], depth)
                return 'leaf'
            if depth >= CAP:
                return None
            dig = T.digits(KW, kt[1])
            v = [sum(t[i] * abs(c) for t, c in dig.items()) for i in range(3)]
            ax = max(range(3), key=lambda i: v[i])
            mid = (bx[ax][0] + bx[ax][1]) / 2
            lo = search(R.envRestr(KW, ax, False, envc), depth + 1, [(b[0], mid) if k == ax else b for k, b in enumerate(bx)])
            if lo is None:
                return None
            hi = search(R.envRestr(KW, ax, True, envc), depth + 1, [(mid, b[1]) if k == ax else b for k, b in enumerate(bx)])
            return None if hi is None else (ax, lo, hi)
        cv = search(envw, 0, [(Fr(pc[k] - abs(h[k]), 2 ** 64), Fr(pc[k] + abs(h[k]), 2 ** 64)) for k in range(3)])
        ok = cv is not None
        fo.write('\t'.join([rid, want[rid][1], '[]', str(ok), str(st['leaves']) if ok else '0', str(st['depth']) if ok else '-', R.cover_lean(cv) if ok else '-', ('%d' % NP[0]) if mode == 'sqp' else '%.4g' % (st['r0'] or 0), '%.1f' % (time.time() - t0), ' ; '.join(k + ':' + R.cover_lean(c) for k, c in INNER) if ok else 'last: ' + str(st.get('why')), str(KX.get('k', '-'))]) + '\n')
        fo.flush()


if __name__ == '__main__':
    main()
    if STAT['checked']:
        print('CHECKED equal', STAT)
