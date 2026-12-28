#!/usr/bin/env python3
""
import json
import math
import os
import sys
import time

P = '/pair-lift-kit/src'
sample, out, DMAX, NCAP, sh, nsh = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
_a = list(sys.argv)
sys.argv = ['x', '/dev/null', '/dev/null', '0', '1']
sys.path.insert(0, P + '/s28/tools')
import blk_surf_rec_v1 as SR  # noqa: E402
sys.argv = _a
sys.path.insert(0, P + '/s38/py')
import restr_twin_v1 as RT  # noqa: E402
X5, BP, mp = SR.X5, SR.BP, SR.mp
os.environ['SA2EB_NODC'] = '1'
os.environ['MIX_EB'] = '0'
_dm = out + '.dummy.tsv'
open(_dm, 'w').write('dummy\tA\tnone\t000\tx\n')
_a = list(sys.argv)
sys.argv = ['kit_mixtree_v5d.py', _dm, '10', '99', '/dev/null']
sys.path.insert(0, P + '/s27/py')
import kit_mixtree_v5d as KT  # noqa: E402
sys.argv = _a
TW, GR, KC, EL = KT.TW, KT.GR, KT.KC, KT.EL
SSTAR = 19 ** -0.5
ALLB = frozenset((j, b) for j in range(4, 12) for b in (0, 1))
C, T, E, F, R = X5.C, X5.T, X5.E, X5.F, X5.R
K = X5.Ks[int(os.environ.get('BLK_ORD', '5'))]
O = C.rops(K)
S = K.S
ONE = O.cstD(1, 0, 0)


def cj(z):
    return (z[0], T.pneg(z[1]))


def hull(z):
    h = F.hull_data(K, z)
    return h[0] / 2 ** S, h[1] / 2 ** S, h[3] / 2 ** S, h[4] / 2 ** S


def nrm(z):
    """z times 2^k (k so that the box size is about 1): sign tests do not see a positive factor; returns (z', k)"""
    a, b, ra, rb = hull(z)
    m = max(abs(a) + ra, abs(b) + rb)
    if m == 0:
        return z, 0
    k = -math.ceil(math.log2(m))
    if k > 0:
        z = O.kmul(z, 1 << k, 0)
    elif k < 0:
        z = O.mul(z, O.cstD(1, 0, -k))
    return z, k


def pw(z, n):
    r = z
    for _ in range(n - 1):
        r = O.mul(r, z)
    return r


XV = [(T.plin(K, 0, 1 << S, a), T.pzero) for a in range(3)]


def imvec(z):
    """coefficients of the imaginary part of a TM (dict monomial -> float)"""
    q = z[1]
    return {t: v / 2 ** S for t, v in SR.coeffs(K, q.v if hasattr(q, 'v') else q).items()}


def fit(u, P):
    """real k_j minimising the NON-constant part of u + sum k_j P_j (weighted least squares; two reweighting rounds towards the 1-norm)"""
    ms = sorted(set(u) | set(t for q in P for t in q))
    ms = [t for t in ms if t != (0, 0, 0)]
    n = len(P)
    w = {t: 1.0 for t in ms}
    k = None
    for _ in range(4):
        A = [[sum(w[t] * P[i].get(t, 0) * P[j].get(t, 0) for t in ms) for j in range(n)] for i in range(n)]
        b = [-sum(w[t] * P[i].get(t, 0) * u.get(t, 0) for t in ms) for i in range(n)]
        for i in range(n):
            A[i][i] += 1e-14 * (A[0][0] + 1e-300)
        # Gauss elimination
        M_ = [r[:] + [b[i]] for i, r in enumerate(A)]
        for i in range(n):
            pv = max(range(i, n), key=lambda r: abs(M_[r][i]))
            if abs(M_[pv][i]) < 1e-280:
                return k
            M_[i], M_[pv] = M_[pv], M_[i]
            for r in range(n):
                if r != i:
                    f = M_[r][i] / M_[i][i]
                    M_[r] = [x - f * y for x, y in zip(M_[r], M_[i])]
        k = [M_[i][n] / M_[i][i] for i in range(n)]
        res = {t: abs(u.get(t, 0) + sum(k[i] * P[i].get(t, 0) for i in range(n))) for t in ms}
        eps = 1e-3 * (max(res.values()) + 1e-300)
        w = {t: 1.0 / (res[t] + eps) for t in ms}
    return k


def lin(z):
    """centre and linear coefficients (complex) of a TM"""
    o = []
    for part in z:
        d = SR.coeffs(K, part.v if hasattr(part, 'v') else part)
        o.append([d.get(t, 0) / 2 ** S for t in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))])
    return [complex(o[0][i], o[1][i]) for i in range(4)]


def _r5b():
    o = []
    for st in TW.R5B_NODC:
        st = dict(st)
        if st['slot'] == 46:
            assert st['x'][0] == 'mul' and st['x'][2] == ['var', 14]
            st['x'] = st['x'][1]                         # the bracket G itself
        elif st['slot'] == 54:
            assert st['x'] == ['var', 47]
            st['x'] = ['mul', ['var', 14], ['var', 47]]  # M5 = Nc / G
        elif st['slot'] == 85:
            st = dict(slot=85, kind='ce', x=['conj', ['var', 84]], name='cden')   # KG' = KG |den|^2
        o.append(st)
    return o


R5B_G = _r5b()
_FR = {}


def front_g(lift, mirror):
    """front without 1 / Nc, 1 / Dc: output 13 := Dc, 14 := Nc"""
    if (lift, mirror) not in _FR:
        FR, outs2, fM = X5.front('factored', lift, 0, 0, scaled=True, mu=False, mirror=mirror)
        FR, outs2 = list(FR), list(outs2)
        lam, idc = outs2[13], outs2[14]
        inc = lam - 1
        assert FR[inc][0] == 'i' and FR[idc][0] == 'i' and FR[lam][0] == 'm'
        nc, dc = FR[inc][1], FR[idc][1]
        FR[inc], FR[idc] = ('d', 1, 0, 0), ('d', 1, 0, 0)
        outs2[13], outs2[14] = dc, nc
        _FR[(lift, mirror)] = ([tuple(x) for x in FR], outs2, fM)
    return _FR[(lift, mirror)]


_MF = {}


def prog_free(labs, mirror=False):
    """KT.prog_ea_multi without 1 / bm5, with the weight lam (input slot 119 = den); returns steps, {label-branch: slots}"""
    key0 = tuple(sorted(labs))
    key = (key0, mirror)
    if key in _MF:
        return _MF[key]
    V, mul, add, sub, cj_, cst, ONE_ = KT.V, KT.mul, KT.add, KT.sub, KT.cj, KT.cst, KT.ONE
    p = KT.PB()
    r = p.ce(mul(V(8), V(8)), 'r')
    opr = p.ce(add(ONE_, r), 'opr')
    is_ = p.rcp(V(8), 'is')
    r2 = p.ce(mul(r, r), 'r2')
    opr3 = p.ce(mul(opr, opr, opr), 'opr3')
    dd = p.ce(mul(V(119), cj_(V(119))), 'dd')
    b5 = p.ce(mul(V(54), cj_(V(54))), 'b5b5')
    b52 = p.ce(mul(b5, b5), 'b5_4')
    lam = p.ce(mul(dd, dd, dd, b52, b52), 'lam')
    c5 = p.ce(mul(cj_(V(54)), cj_(V(54))), 'c5_2')
    c54 = p.ce(mul(c5, c5), 'c5_4')
    out = {}
    for (j, b) in key0:
        k = 2 * j + 1
        zi, sa, sr = k // 8, (k // 4) % 2 == 1, (k // 2) % 2 == 1
        zeta = V(15) if zi == 1 else cj_(V(15))
        bet = V(20) if zi == 1 else cj_(V(20))
        if mirror:
            bet = p.ce(mul(bet, V(8), V(8)), 'betL')
        qz = p.ce(mul(opr, add(ONE_, mul(r, zeta))), 'qz')
        strip = p.ce(sub(ONE_, mul(r2, zeta)), 'strip')
        alpha = p.ce(mul(cst(-1 if sa else 1), bet, is_), 'alpha')
        rho = p.ce(mul(cst(0, -1 if sr else 1), V(8)), 'rho')
        a2p = p.ce(mul(cst(-1 if b else 1), V(2)), 'a2p')
        rho3 = p.ce(mul(rho, rho, rho), 'rho3')
        a2c = p.ce(mul(a2p, a2p, a2p), 'a2c')
        om = p.ce(sub(sub(ONE_, rho3), mul(a2c, add(ONE_, rho3))), 'om')
        fgn = p.ce(sub(mul(qz, V(91), alpha), mul(r, V(92))), 'fgn')
        fgd = p.ce(mul(qz, om, om), 'fgd')
        ifgd = p.rcp(fgd, 'ifgd')
        bs = p.ce(mul(V(86), strip, fgn, ifgd), 'b')
        Z = p.ce(mul(bs, bs, bs, c54), 'Z')
        a = p.ce(mul(alpha, alpha, alpha), 'a')
        u = p.ce(sub(Z, cj_(Z)), 'u')
        v = p.ce(sub(a, cj_(a)), 'v')
        w = p.ce(sub(mul(cj_(a), Z), mul(a, cj_(Z))), 'w')
        f1 = p.ce(mul(u, v), 'f1n')
        f2 = p.ce(mul(w, v), 'f2n')
        f3 = p.ce(sub(mul(opr3, u, u, u, u), mul(lam, v, w, w, w)), 'f3n')
        out[(j, b)] = dict(f1=KT.slot_of(f1), f2=KT.slot_of(f2), f3=KT.slot_of(f3), Z=KT.slot_of(Z), a=KT.slot_of(a), lam=KT.slot_of(lam))
    _MF[key] = (p.steps, out)
    return _MF[key]


class _K:
    pass


def eatf(env, lift, mirror, labs):
    """label-branches of labs killed by GBEATF on this node; (killed set, offM sign or None, info)"""
    FR, outs2, fM = front_g(lift, mirror)
    regs1, f1, ff1 = TW.run_kins(K, O, env, FR)
    if not f1:
        return frozenset(), None, 'front %s' % (ff1,)
    h = TW.hd_row(K, C.tget(O, regs1, fM), fM)
    offm = bool(TW.offB(S, h[1:]))
    if offm:
        labs = frozenset(x for x in labs if x[1] == 0)
    cen = lambda z: mp.mpc(mp.mpf(E.c0(K, z[0])) / 2 ** S, mp.mpf(E.c0(K, z[1])) / 2 ** S)  # noqa: E731
    cs = [cen(z) for z in env]
    V0 = X5.front_point(FR, [cs[0].real, cs[1].real, cs[2].real] + cs[3:9])
    ref = {i: V0[outs2[i]] for i in range(24)}
    try:
        EL.run_pt(R5B_G, ref)
        g = GR.grade_lean(R5B_G, 24, ref, ties=[(91, 94)])
    except Exception:  # noqa: BLE001
        return frozenset(), offm, 'grade'
    kins2, regof2 = KC.compile_prog(g['gsteps'], 24)
    kit = _K()
    kit.KM, kit.O = K, O
    st, why = KT.Kit.p2es(kit, dict(g=g, kins2=kins2, regof2=regof2, ref=ref, env2=[C.tget(O, regs1, r) for r in outs2]))
    if st is None:
        import re as _re
        m = _re.search(r'P2Es \((\d+), .(\w).', str(why))
        inv = {r: sl for sl, r in regof2.items()}
        sl = inv.get(int(m.group(1))) if m else None
        return frozenset(), offm, 'P2Es slot %s %s' % (sl, str(why)[5:30])
    lay = dict(TW.label_layout(st, 0, 0))
    outs, ix, vals = list(lay['outs']), dict(lay['ix']), dict(lay['vals'])
    for sl in (15, 20):
        outs[sl], ix[sl], vals[sl] = st['regof2'][sl], 0, ref[sl]
    outs[119], ix[119], vals[119] = st['regof2'][84], st['ex'][84], ref[84]
    lay.update(outs=outs, ix=ix, vals=vals)
    stm, slm = prog_free(labs, mirror)
    R2 = KT.run_prog(st, stm, lay)
    if R2 is None:
        return frozenset(), offm, 'eatf program'
    got = set()
    for lb in labs:
        a = slm[lb]
        for cl in ((a['f1'], 1), (a['f2'], 0), (a['f3'], 0), (a['f3'], 1)):
            if R2['ok'](*cl):
                got.add(lb)
                break
    return frozenset(got), offm, None


def quant(env, lift):
    r2, r3, s, a2, e, d35, r12, r13, r23 = env
    t = O.mul(O.mul(s, s), s)
    it = O.kmul(t, 0, 1)
    c1, c2 = O.add(ONE, it), O.sub(ONE, it)
    if not all(R.recipOK(K, z) for z in (c2, r3)):
        return None
    w = O.add(c1, O.mul(O.mul(c2, r2), a2))
    a3 = O.neg(O.mul(w, O.mul(R.crecip(K, c2), R.crecip(K, r3))))
    e2, e3 = O.mul(a2, a2), O.mul(a3, a3)
    q2, q3 = O.mul(e, e), O.mul(d35, d35)
    C2, C3 = O.mul(q2, e), O.mul(q3, d35)
    y2, y3 = O.mul(pw(r12, 3), O.sub(e2, ONE)), O.mul(pw(r13, 3), O.sub(e3, ONE))
    y4 = O.mul(pw(r23, 3), O.sub(e3, e2))
    g0 = O.add(O.sub(y2, y3), y4)
    Nc = O.add(O.sub(O.mul(C2, y2), O.mul(C3, y3)), O.mul(O.mul(C2, C3), y4))
    if lift == 'B':                       # d12, d13, d23 change sign (cubes: Nc -> -Nc, g0 -> -g0, only g0^2 is used)
        Nc = O.neg(Nc)
    Dc = O.sub(C2, C3)
    Gh = O.add(O.add(O.mul(q2, q3), O.mul(r2, q3)), O.mul(r3, q2))
    m = O.add(O.add(ONE, r2), r3)
    Sn = O.add(O.mul(m, Dc), Nc)
    sg = O.add(O.mul(O.add(O.add(r2, r3), O.mul(r2, r3)), Dc), O.mul(m, Nc))
    return dict(Nc=Nc, Dc=Dc, G=g0, Gh=Gh, Sn=Sn, sg=sg, s=s, dd=None)


def tests(Q, need_hol):
    """returns (atom of Nc conj Dc, P normalised, hol_ok or None, ray function)"""
    Nc, kn = nrm(Q['Nc'])
    Dc, kd = nrm(Q['Dc'])
    Pq = O.mul(Nc, cj(Dc))
    a, b, ra, rb = hull(Pq)
    atom = 1 if a + ra < 0 else (2 if b - rb > 0 else (3 if b + rb < 0 else 0))
    if atom:
        return atom, Pq, None, None
    G, kg = nrm(Q['G'])
    Gh, kh = nrm(Q['Gh'])
    dd, kdd = nrm(Q['dd']) if Q['dd'] is not None else (None, 0)
    hol = None
    if need_hol:
        Sn, ks = nrm(Q['Sn'])
        sg, k2 = nrm(Q['sg'])
        m2 = lambda z: O.mul(z, cj(z))  # noqa: E731
        L = O.mul(O.mul(m2(Sn), pw(m2(Gh), 3)), pw(m2(G), 2))
        Rr = pw(m2(sg), 3)
        if dd is not None:
            Rr = O.mul(Rr, pw(m2(dd), 6))
        # |Sn|^2 |Gh|^6 |G|^4 = L 2^(-2 ks - 6 kh - 4 kg),  |sg|^6 = Rr 2^(-6 k2)
        sf = (-6 * k2 - 12 * kdd) - (-2 * ks - 6 * kh - 4 * kg)
        if sf >= 60:
            a, b, ra, rb = hull(Rr)
            hol = a - ra > 2.0 ** -40
        else:
            Rr = O.kmul(Rr, 1 << sf, 0) if sf >= 0 else O.mul(Rr, O.cstD(1, 0, -sf))
            a, b, ra, rb = hull(O.sub(L, Rr))
            hol = a + ra < 0

    def ray():
        base = O.mul(pw(Gh, 3), O.mul(G, G))
        B4 = [Pq] + [O.mul(x, Pq) for x in XV]           # Im P, x1 Im P, x2 Im P, x3 Im P: all vanish at an end
        vp = [imvec(z) for z in B4]
        best = None
        for X, tag in ((Nc, 'm5'), (Dc, 'm1')):
            x = hull(X)
            if math.hypot(x[0], x[1]) <= math.hypot(x[2], x[3]):
                continue
            U, _ = nrm(O.mul(base, cj(O.mul(X, X))))
            a, b, ra, rb = hull(U)
            if abs(b) > rb:
                return 'RAY_' + tag, 1 if b > 0 else -1
            vu = imvec(U)
            for nk in (1, 4):
                kk = fit(vu, vp[:nk])
                if kk is None:
                    continue
                m = [int(round(v * 2 ** 24)) for v in kk]
                if max(abs(v) for v in m) >= 2 ** 80:
                    continue
                V = U
                for v, z in zip(m, B4):
                    if v:
                        V = O.add(V, O.mul(O.kmul(z, v, 0), O.cstD(1, 0, 24)))
                a, b, ra, rb = hull(V)
                if abs(b) > rb:
                    return ('RAYK_' if nk == 1 else 'RAYL_') + tag, 1 if b > 0 else -1
        return None, None
    return 0, Pq, hol, ray


RSTEP = [(4096.0, 0.2182), (19683 / 8, 0.2294), (9261 / 8, 0.25), (512.0, 0.27), (1331 / 8, 0.30), (2197 / 27, 0.32), (27.0, 0.35), (729 / 64, 0.375),
         (343 / 64, 0.40), (343 / 125, 0.425), (216 / 125, 0.45), (9261 / 8000, 0.4744), (1.0, 0.505)]


def ratio_step(Q, Kst):
    """K^2 |Sn|^2 |Gh|^6 |g0|^4 < |sg|^6 on the node (GBHS.HR K)"""
    Sn, ks = nrm(Q['Sn'])
    sg, k2 = nrm(Q['sg'])
    G, kg = nrm(Q['G'])
    Gh, kh = nrm(Q['Gh'])
    m2 = lambda z: O.mul(z, cj(z))  # noqa: E731
    L = O.mul(O.mul(m2(Sn), pw(m2(Gh), 3)), pw(m2(G), 2))
    a, b, ra, rb = hull(L)
    c, d_, rc, rd = hull(pw(m2(sg), 3))
    return c - rc > 0 and (Kst ** 2) * (a + ra) * 2.0 ** (-2 * ks - 6 * kh - 4 * kg) < (c - rc) * 2.0 ** (-6 * k2) * (1 - 1e-9)


KAP = [(1 / 21, 1.27), (1 / 19, 1.28), (1 / 16, 1.31), (0.09, 1.38), (1 / 9, 1.41), (9 / 64, 1.45), (0.2, 1.50), (0.5, 1.58), (1.0, 1.60)]


def cstc(z, e=40):
    return O.cstD(int(round(z.real * 2 ** e)), int(round(z.imag * 2 ** e)), e)


def re_tm(z):
    return (z[0], T.pzero)


def wide1(Q, sg_v, lo, hi):
    """wide zeta = 1 kill on the node (Im V has the strict sign sg_v at every end)"""
    r0 = min(lo * lo, 1 / (hi * hi))
    ks_ = [k for r, k in KAP if r0 >= r]
    if not ks_:
        return False
    kap = max(ks_)
    Sn, ks = nrm(Q['Sn'])
    sg, k2 = nrm(Q['sg'])
    G, kg = nrm(Q['G'])
    Gh, kh = nrm(Q['Gh'])
    s3 = pw(sg, 3)
    Y = O.mul(O.mul(O.mul(Sn, pw(Gh, 3)), O.mul(G, G)), cj(s3))
    Rr = re_tm(O.mul(s3, cj(s3)))
    e = 3 * k2 - ks - 3 * kh - 2 * kg
    if e > 0:
        if e > 60:
            return False
        Y = O.kmul(Y, 1 << e, 0)
    elif e < 0:
        Y = O.mul(Y, O.cstD(1, 0, -e))
    if sg_v < 0:
        Y = cj(Y)
    a, b, _, _ = hull(Y)
    c, _, rc, _ = hull(Rr)
    if c - rc <= 0:
        return False
    Z = complex(a, b) / c
    ab = kap - 1j
    A = [1 + (ab * Z).imag, 4 * kap + 2 * (ab ** 2 * Z).imag, 6 * kap ** 2 + 2 + (ab ** 3 * Z).imag, 4 * kap * (kap ** 2 + 1), (kap ** 2 + 1) ** 2]
    Ft = lambda t: A[0] + t * (A[1] + t * (A[2] + t * (A[3] + t * A[4])))  # noqa: E731
    u = min([i / 64 for i in range(0, 257)] + [4 + i / 4 for i in range(1, 60)], key=Ft)
    if Ft(u) <= 0:
        return False
    A3, A4 = A[3], A[4]
    lc = lambda c0, w: re_tm(O.add(O.mul(cstc(complex(c0)), Rr), O.mul(cstc(-1j * w), Y)))  # noqa: E731   real part = c0 R + Im(w Y)
    B0 = lc(1 - u ** 4 * A4 - 1e-9, ab)
    B1 = lc(4 * kap - u * u * A3 - 1e-9, 2 * ab ** 2)
    B2 = lc(6 * kap ** 2 + 2 + 2 * u * A3 + 2 * u * u * A4 - 1e-9, ab ** 3)
    lowr = lambda z: hull(z)[0] - hull(z)[2]  # noqa: E731
    if lowr(B0) <= 0 or lowr(B2) <= 0:
        return False
    if lowr(B1) >= 0:
        return True
    n0, k0 = nrm(B0)
    n2, k2_ = nrm(B2)
    n1, k1 = nrm(B1)
    D = O.sub(O.mul(O.mul(n0, n2), O.cstD(4, 0, 0)), O.mul(O.mul(n1, n1), O.cstD(1, 0, 0)) if 2 * k1 == k0 + k2_ else
              (O.mul(O.mul(n1, n1), O.cstD(1, 0, 2 * k1 - k0 - k2_)) if 2 * k1 > k0 + k2_ else O.kmul(O.mul(n1, n1), 1 << (k0 + k2_ - 2 * k1), 0)))
    return lowr(re_tm(D)) > 0


def run(env0, lift):
    leaves, cnt, t0 = [], dict(nodes=0, maxd=0), time.time()

    def rec(env, path, hol, z1, oc, oh, sv=0, hol2=False):
        d = len(path)
        cnt['nodes'] += 1
        cnt['maxd'] = max(cnt['maxd'], d)
        Q = quant(env, lift)
        Pq = None
        if Q is None:
            cnt['recip'] = cnt.get('recip', 0) + 1
        else:
            atom, Pq, h, ray = tests(Q, not hol)
            if atom:
                leaves.append(('DEAD', d))
                return
            hol = hol or bool(h)
            sx = hull(Q['s'])
            lo, hi = sx[0] - sx[2], sx[0] + sx[2]
            if hi <= SSTAR:
                oc = frozenset()
            if lo >= SSTAR:
                oh = frozenset()
            if hol and lo >= 0.505:
                oc = frozenset()
            if (oc or oh) and not hol2 and lo >= 0.2182:
                kr = [k_ for k_, s_ in RSTEP if lo >= s_]
                hol2 = bool(kr) and ratio_step(Q, min(kr))
            if hol2:
                oc = oh = frozenset()
            if not z1:
                if not sv:
                    tag, sv = ray()
                    sv = sv or 0
                    if tag:
                        cnt[tag] = cnt.get(tag, 0) + 1
                if sv and hol:
                    z1 = True
                elif sv and wide1(Q, sv, lo, hi):
                    z1 = True
                    cnt['WIDE'] = cnt.get('WIDE', 0) + 1
            if z1 or d >= 3:
                for mir in (False, True):
                    lab = oh if mir else oc
                    if lab:
                        got, offm, why = eatf(env, lift, mir, lab)
                        cnt['eatf'] = cnt.get('eatf', 0) + 1
                        if why:
                            cnt['eatf fail ' + why[:40]] = cnt.get('eatf fail ' + why[:40], 0) + 1
                        lab = lab - got
                        if offm:
                            lab = frozenset(x for x in lab if x[1] == 0)
                        if mir:
                            oh = lab
                        else:
                            oc = lab
            if z1 and not oc and not oh:
                leaves.append(('BLK', d))
                return
        if d >= DMAX or cnt['nodes'] >= NCAP or time.time() - t0 > 1200:
            leaves.append(('OPEN', d, ('z1' if not z1 else '') + ('' if not (oc or oh) else 'zn') + ('' if hol else ' hol'), len(oc), len(oh)))
            return
        ax = d % 3
        if Pq is not None:
            c = lin(Pq)
            sc = [abs(c[1 + a].imag) for a in range(3)]
            ax = max(range(3), key=lambda a: sc[a])
            if d % 2 == 1:
                nsp = [path.count(a) for a in range(3)]
                ax = min((a for a in range(3) if a != ax), key=lambda a: (nsp[a], a))
        for up in (False, True):
            rec([RT.cres(K, ax, up, z) for z in env], path + [ax], hol, z1, oc, oh, sv)
    rec(env0, [], False, False, ALLB, ALLB)
    return leaves, cnt, round(time.time() - t0, 1)


def root_env(rec, path):
    pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
    x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
    rR, rI = [int(v) for v in rec['radii']['rR']], [int(v) for v in rec['radii']['rI']]
    rprog, rout = X5.rows(rec.get('chart', 'factored_mix1').split('_')[0])
    X, Y = C.newton(X5.Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
    env = E.envMof(X5.Ks[12], K, 6, pc, h, rR, rI, E.xR(X5.Ks[12], X5.Ks[8], X))
    env = [C.getD(env, i, T.czero) for i in range(9)]
    for st in path.split(','):
        env = [RT.cres(K, int(st[0]), st[1] == '+', z) for z in env]
    return env


def main():
    done = set()
    if os.path.exists(out):
        for ln in open(out):
            try:
                x = json.loads(ln); done.add((x['k'], x['lift']))
            except ValueError:
                pass
    cache = {}
    with open(out, 'a') as fo:
        for i, ln in enumerate(open(sample)):
            if i % nsh != sh:
                continue
            cause, k, lift, rf, idx, path = ln.rstrip('\n').split('\t')[:6]
            rf = os.path.expandvars(rf)
            if (k, lift) in done:
                continue
            d = dict(cause=cause, k=k, lift=lift)
            try:
                if rf not in cache:
                    cache.clear() if len(cache) > 40 else None
                    cache[rf] = open(rf).read().splitlines()
                rec = json.loads(cache[rf][1 + int(idx)])
                if rec['id'].endswith('_a2x3'):
                    for c in ('rR', 'rI'):
                        v = int(rec['radii'][c][0]); assert v % 3 == 0; rec['radii'][c][0] = v // 3
                env = root_env(rec, path)
                Q = quant(env, lift)
                d['free'] = Q is not None and Q['dd'] is not None
                pq = SR.RecBinder(rec, lift, path).full((0, 0, 0))
                cen = lambda z: complex(E.c0(K, z[0]) / 2 ** S, E.c0(K, z[1]) / 2 ** S)  # noqa: E731
                rel = lambda a, b: abs(a - b) / max(abs(b), 1e-300)  # noqa: E731
                if Q is None:
                    d['ctl'] = [0, 0, 0]
                    d['no_root_inverse'] = [bool(R.recipOK(K, env[1]))]
                else:
                    g, n5, n1, gh = (cen(Q[x]) for x in ('G', 'Nc', 'Dc', 'Gh'))
                    if Q['dd'] is not None:
                        gh /= cen(Q['dd']) ** 2
                    q_, V_ = n5 / n1, gh ** 3 * g ** 2 * n1 ** 3 / n5 ** 5
                    hol_ = abs(cen(Q['Sn'])) * abs(gh) ** 3 * abs(g) ** 2 / abs(cen(Q['sg'])) ** 3
                    d['ctl'] = [round(rel(q_, complex(pq['q'])), 6), round(rel(V_, complex(pq['V'])), 6), round(rel(hol_, float(pq['hol'])), 6)]
                lv, cnt, secs = run(env, lift)
                vol = {}
                for x in lv:
                    vol[x[0]] = vol.get(x[0], 0) + 2.0 ** -x[1]
                assert abs(sum(vol.values()) - 1) < 1e-12
                op = {}
                for x in lv:
                    if x[0] == 'OPEN':
                        op[x[2]] = op.get(x[2], 0) + 2.0 ** -x[1]
                d.update(closed='OPEN' not in vol, n_leaves=len(lv), n_blk=sum(1 for x in lv if x[0] == 'BLK'), vol=vol, open=op, cnt=cnt, secs=secs)
            except Exception as ex:  # noqa: BLE001
                d['error'] = repr(ex)[:300]
            fo.write(json.dumps(d) + '\n')
            fo.flush()
    print('POLYTREE shard %d done' % sh, flush=True)


if __name__ == '__main__':
    main()
