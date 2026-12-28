import numpy as np
import mmd_pins_v1 as P1
c30, ONE = (1 << 30, 1 << 60)
Q = 1 << 30
NG = {8: 18, 6: 16}

def mass_pins(L, ly, cell):
    R, N1 = (L.R, L.N1)
    m1q, m2q, hq = cell[:3]
    return (R.cm_add(R.cm_cst(ly, m1q * c30, 0), N1.mono(ly, 0, hq * c30)), R.cm_add(R.cm_cst(ly, m2q * c30, 0), N1.mono(ly, 1, hq * c30)), R.cm_add(R.cm_add(R.cm_cst(ly, (c30 - m1q - m2q) * c30, 0), N1.mono(ly, 0, -hq * c30)), N1.mono(ly, 1, -hq * c30)))

def root8(P, E1, L, cell, uc, deg=8, fast=None):
    V4, N1, PG, G2, R = (L.V4, L.N1, L.PG, L.G2, L.R)
    m1q, m2q, hq, T0q, T1q = cell
    Tcq, dTq = ((T0q + T1q) // 2, (T1q - T0q) // 2)
    E1.setup_chart(P, R, E1.chart_T(m1q, m2q, hq, T0q / Q, T1q / Q, uc), deg, N=NG[deg])
    ly, N = (P.G['ly'], P.G['N'])
    T0, T1, T2 = P.G['T']
    S, DM = (ly.s, V4.deg_map(ly))
    pm = mass_pins(L, ly, cell)
    pT = R.cm_add(R.cm_cst(ly, Tcq * c30, 0), N1.mono(ly, 2, dTq * c30))
    m1v, m2v = (m1q / Q + hq / Q * T0, m2q / Q + hq / Q * T1)
    Tv = Tcq / Q + dTq / Q * T2
    zv = (Tv - 1j) / (Tv + 1j)
    rr = lambda p, t, k: (V4.rnd_rel(p[0], S, DM, t, k), V4.rnd_rel(p[1], S, DM, t, k))
    SZ = rr(PG.to_model(ly, P.taylor3(1 / (Tv + 1j), N, deg)[0])[1], deg, 52)
    resz, okz = R.eval_prog(ly, P1.ZP, [], [pT], [R.cm_mk(ly, *SZ)[0]])
    PZ = R.node_at(resz, 5)
    us = G2.System(ly.ONE, 1, P1.q_row)
    uv = np.sqrt(P.base(1.0, 1.0)[3].astype(complex))
    uv = np.where(np.abs(uv - uc) <= np.abs(uv + uc), uv, -uv)
    co, tail = P.taylor3(uv, N, deg)
    uD = PG.to_model(ly, co)[1]
    uD = (V4.rnd_abs(uD[0], S, 10), V4.rnd_abs(uD[1], S, 10))
    cv = P.peval3(co, T0, T1, T2)
    Jv = us.Jnum([cv], [m1v, m2v, 1 - m1v - m2v, zv])[0][0]
    Y0 = PG.to_model(ly, P.taylor3(1 / np.broadcast_to(np.asarray(Jv, dtype=complex), T0.shape), N, deg)[0])[1]
    ok = oy = False
    for t, k in ((2, 16), (3, 24), (6, 40)):
        YD = rr(Y0, t, k)
        Yr, oy = R.cm_mk(ly, *YD)
        ok, rad, rho, Bm, its = PG.krawczyk_radii(ly, us, [uD], [[Yr]], [pm[0], pm[1], pm[2], PZ], [1 << 20])
        if ok and oy:
            break
    if not (ok and oy and okz):
        return None
    return dict(ly=ly, um=R.cm_mk(ly, *uD)[0], rad=int(rad[0]), uD=uD, YD=YD, SZ=SZ, PZ=tuple(PZ), pm=pm, tail=float(tail), Tcq=Tcq, dTq=dTq)

def pins8(P, E1, L, cell, uc, tick=None):
    V4, N1, PG, R, KL = (L.V4, L.N1, L.PG, L.R, L.KL)
    r = root8(P, E1, L, cell, uc, 8)
    if r is None:
        return None
    l8 = r['ly']
    Ue = R.cm_adde(r['um'], r['rad'])
    P8, oka = R.cm_mul(l8, Ue, Ue)
    re, im = (l8.unpack(P8[0]), l8.unpack(P8[1]))
    cut = sum((abs(v) for e, v in re.items() if sum(e) > 6)) + sum((abs(v) for e, v in im.items() if sum(e) > 6))
    kb = max(10, int(P8[3] + cut).bit_length() - 12)
    h = 1 << kb - 1
    rnd = lambda v: v + h >> kb << kb
    lo_re = {e: rnd(v) for e, v in re.items() if sum(e) <= 6}
    lo_im = {e: rnd(v) for e, v in im.items() if sum(e) <= 6}
    p8, ok8 = R.cm_mk(l8, l8.pack(lo_re), l8.pack(lo_im))
    df = R.cm_sub(P8, p8)
    if not (oka and ok8 and (df[2] < l8.HALF)):
        return None
    E = int(KL.hiv(l8, df))
    r8 = dict(r)
    E1.setup_chart(P, R, E1.chart_T(cell[0], cell[1], cell[2], cell[3] / Q, cell[4] / Q, uc), 6, N=NG[6])
    ly = P.G['ly']
    p6, ok6 = R.cm_mk(ly, ly.pack(lo_re), ly.pack(lo_im))
    PA = R.cm_adde(p6, E)
    pm = mass_pins(L, ly, cell)
    T0, T1, T2 = P.G['T']
    m1v, m2v = (cell[0] / Q + cell[2] / Q * T0, cell[1] / Q + cell[2] / Q * T1)
    av = P.base(1.0, 1.0)[3]
    S, DM = (ly.s, V4.deg_map(ly))
    S0 = PG.to_model(ly, P.taylor3(1 / (m1v * av + m2v), P.G['N'], 6)[0])[1]
    SB = (V4.rnd_rel(S0[0], S, DM, 6, 44), V4.rnd_rel(S0[1], S, DM, 6, 44))
    resb, okb = R.eval_prog(ly, N1.PBP, [], [pm[0], pm[1], pm[2], PA], [R.cm_mk(ly, *SB)[0]])
    PB = R.node_at(resb, 9)
    if not (ok6 and okb):
        return None
    order = sorted(lo_re.keys() | lo_im.keys() | {(i, j, k) for i in range(7) for j in range(7 - i) for k in range(7 - i - j)}, key=lambda e: (sum(e), e[2], e[1]))
    cs = [(int(lo_re.get(e, 0)), int(lo_im.get(e, 0))) for e in order]
    assert len(cs) == 84 and PA[2] == sum((abs(x) + abs(y) for x, y in cs))
    return dict(ly=ly, l8=l8, r8=r8, cs=cs, E=E, PINS=[tuple(p) for p in pm + (PA, PB)], SB=SB, a_err=PA[3] / ONE, b_err=PB[3] / ONE, rad=r['rad'] / ONE)
