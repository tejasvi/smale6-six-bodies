import numpy as np
c30 = 1 << 30
ONE = 1 << 60

def q_row(Bd):
    u = Bd.fv(0)
    m1, m2, m3, z = (Bd.pv(k) for k in range(4))
    mul, add = (Bd.mul, Bd.add)
    z2 = mul(z, z)
    m1s, m2s = (mul(m1, m1), mul(m2, m2))
    c0 = mul(mul(m1, m2s), z2)
    c1 = Bd.smul(2, mul(mul(m1s, m2), z))
    c2 = add(mul(m1s, m1), mul(add(mul(m2s, m2), mul(mul(m3, m3), m3)), z2))
    c3 = Bd.smul(2, mul(mul(m1, m2s), z))
    c4 = mul(m1s, m2)
    u2 = mul(u, u)
    return [add(add(add(add(mul(c0, mul(u2, u2)), mul(c1, mul(u2, u))), mul(c2, u2)), mul(c3, u)), c4)]
ZP = [('pv', 0), ('cst', 0, ONE), ('add', 2, 1), ('rcp', 1, 0), ('sub', 4, 3), ('mul', 1, 2)]

class Lib:

    def __init__(self, V4, N1, PG, G2, KL, R):
        self.V4, self.N1, self.PG, self.G2, self.KL, self.R = (V4, N1, PG, G2, KL, R)

def digits(L, ly, m, deg):
    out = {}
    for i in range(deg + 1):
        for j in range(deg + 1 - i):
            for k in range(deg + 1 - i - j):
                w = ly.s * ly.idx((i, j, k))
                out[i, j, k] = w
    re, im = (ly.unpack(m[0]), ly.unpack(m[1]))
    return {e: (re.get(e, 0), im.get(e, 0)) for e in out}
ZT = [4, 40]
BT = [4, 40]

def root_tube(P, E1, L, cell, uc, deg):
    V4, N1, PG, G2, R = (L.V4, L.N1, L.PG, L.G2, L.R)
    m1q, m2q, hq, T0q, T1q = cell
    Tcq, dTq = ((T0q + T1q) // 2, (T1q - T0q) // 2)
    Q = c30
    E1.setup_chart(P, R, E1.chart_T(m1q, m2q, hq, T0q / Q, T1q / Q, uc), deg)
    ly, N = (P.G['ly'], P.G['N'])
    T0, T1, T2 = P.G['T']
    S, DM = (ly.s, V4.deg_map(ly))
    pm1 = R.cm_add(R.cm_cst(ly, m1q * c30, 0), N1.mono(ly, 0, hq * c30))
    pm2 = R.cm_add(R.cm_cst(ly, m2q * c30, 0), N1.mono(ly, 1, hq * c30))
    pm3 = R.cm_add(R.cm_add(R.cm_cst(ly, (c30 - m1q - m2q) * c30, 0), N1.mono(ly, 0, -hq * c30)), N1.mono(ly, 1, -hq * c30))
    pT = R.cm_add(R.cm_cst(ly, Tcq * c30, 0), N1.mono(ly, 2, dTq * c30))
    m1v, m2v = (m1q / Q + hq / Q * T0, m2q / Q + hq / Q * T1)
    Tv = Tcq / Q + dTq / Q * T2
    zv = (Tv - 1j) / (Tv + 1j)
    rr = lambda p, t, k: (V4.rnd_rel(p[0], S, DM, t, k), V4.rnd_rel(p[1], S, DM, t, k))
    SZ = rr(PG.to_model(ly, P.taylor3(1 / (Tv + 1j), N, deg)[0])[1], ZT[0], ZT[1])
    resz, okz = R.eval_prog(ly, ZP, [], [pT], [R.cm_mk(ly, *SZ)[0]])
    PZ = R.node_at(resz, 5)
    us = G2.System(ly.ONE, 1, q_row)
    uv = E1.follow(m1q / Q, m2q / Q, Tcq / Q, uc, m1v, m2v, Tv)
    co, tail = P.taylor3(uv, N, deg)
    uD = PG.to_model(ly, co)[1]
    uD = (V4.rnd_abs(uD[0], S, 10 if deg > 6 else 14), V4.rnd_abs(uD[1], S, 10 if deg > 6 else 14))
    cv = P.peval3(co, T0, T1, T2)
    Jv = us.Jnum([cv], [m1v, m2v, 1 - m1v - m2v, zv])[0][0]
    Y0 = PG.to_model(ly, P.taylor3(1 / np.broadcast_to(np.asarray(Jv, dtype=complex), T0.shape), N, deg)[0])[1]
    ok = oy = False
    for t, k in ((2, 16), (3, 24), (6, 40)):
        YD = rr(Y0, t, k)
        Yr, oy = R.cm_mk(ly, *YD)
        ok, rad, rho, Bm, its = PG.krawczyk_radii(ly, us, [uD], [[Yr]], [pm1, pm2, pm3, PZ], [1 << 20])
        if ok and oy:
            break
    if not (ok and oy and okz):
        return None
    return dict(ly=ly, zerr=PZ[3] / ONE, um=R.cm_mk(ly, *uD)[0], rad=int(rad[0]), uD=uD, YD=YD, SZ=SZ, PZ=PZ, pm=(pm1, pm2, pm3), tail=float(tail))

def pb_of(P, L, ly, pm, PA, m1v, m2v, av, N, deg):
    V4, N1, PG, R = (L.V4, L.N1, L.PG, L.R)
    S, DM = (ly.s, V4.deg_map(ly))
    S0 = PG.to_model(ly, P.taylor3(1 / (m1v * av + m2v), N, deg)[0])[1]
    SB = (V4.rnd_rel(S0[0], S, DM, BT[0], BT[1]), V4.rnd_rel(S0[1], S, DM, BT[0], BT[1]))
    resb, okb = R.eval_prog(ly, N1.PBP, [], [pm[0], pm[1], pm[2], PA], [R.cm_mk(ly, *SB)[0]])
    return (R.node_at(resb, 9), SB, okb)

def pins(P, E1, L, cell, uc, droot=8):
    R = L.R
    Q = c30
    m1q, m2q, hq = cell[:3]
    if droot == 6:
        r = root_tube(P, E1, L, cell, uc, 6)
        if r is None:
            return None
        ly = r['ly']
        PA, oka = R.cm_mul(ly, R.cm_adde(r['um'], r['rad']), R.cm_adde(r['um'], r['rad']))
    else:
        r = root_tube(P, E1, L, cell, uc, droot)
        if r is None:
            return None
        l8 = r['ly']
        P8, oka = R.cm_mul(l8, R.cm_adde(r['um'], r['rad']), R.cm_adde(r['um'], r['rad']))
        re, im = (l8.unpack(P8[0]), l8.unpack(P8[1]))
        cut = sum((abs(v) for e, v in re.items() if sum(e) > 6)) + sum((abs(v) for e, v in im.items() if sum(e) > 6))
        E1.setup_chart(P, R, E1.chart_T(cell[0], cell[1], cell[2], cell[3] / Q, cell[4] / Q, uc), 6)
        ly = P.G['ly']
        lo, okm = R.cm_mk(ly, ly.pack({e: v for e, v in re.items() if sum(e) <= 6}), ly.pack({e: v for e, v in im.items() if sum(e) <= 6}))
        PA = R.cm_adde(lo, int(P8[3]) + int(cut))
        oka = oka and okm
        N1 = L.N1
        pm1 = R.cm_add(R.cm_cst(ly, m1q * c30, 0), N1.mono(ly, 0, hq * c30))
        pm2 = R.cm_add(R.cm_cst(ly, m2q * c30, 0), N1.mono(ly, 1, hq * c30))
        pm3 = R.cm_add(R.cm_add(R.cm_cst(ly, (c30 - m1q - m2q) * c30, 0), N1.mono(ly, 0, -hq * c30)), N1.mono(ly, 1, -hq * c30))
        r['pm'] = (pm1, pm2, pm3)
        r['cut'] = int(cut)
    T0, T1, T2 = P.G['T']
    m1v, m2v = (m1q / Q + hq / Q * T0, m2q / Q + hq / Q * T1)
    av = P.base(1.0, 1.0)[3]
    PB, SB, okb = pb_of(P, L, ly, r['pm'], PA, m1v, m2v, av, P.G['N'], 6)
    if not (oka and okb):
        return None
    r.update(PINS=[tuple(p) for p in r['pm'] + (PA, PB)], SB=SB, a_err=PA[3] / ONE, b_err=PB[3] / ONE)
    return r
