"""The same with whole numbers over 2^30, another edition of the search: other rules for the radii and for the scale factors."""
import math

import floats as F

S = 1073741824
S2 = S * S
INV_S = 1.0 / S
def cdiv(a, b):
    return (a + b - 1) // b
def row_eps_is_pos(row, p):
    if row == 0 and p == 5:
        return False
    if row == 1 and p == 1:
        return False
    if row == 2 and (p == 1 or p == 5):
        return False
    if row == 5 and (p == 1 or p == 3):
        return False
    if row == 13 and p == 0:
        return False
    return True
def clamp_box(row, b):
    (x3l, x3h), (y3l, y3h), (x4l, x4h), (y4l, y4h) = b
    y3l = max(0, y3l)
    if row in (1, 2, 5):
        y4l = max(0, y4l)
    return ((x3l, x3h), (y3l, y3h), (x4l, x4h), (y4l, y4h))
def tm_const(v):
    return (v, 0, 0, 0, 0, 0)
def tm_var(iv, ax):
    lo, hi = iv
    mid = (lo + hi) // 2
    half = hi - mid
    if ax == 0:
        return (mid, half, 0, 0, 0, 0)
    if ax == 1:
        return (mid, 0, half, 0, 0, 0)
    if ax == 2:
        return (mid, 0, 0, half, 0, 0)
    return (mid, 0, 0, 0, half, 0)
def tm_gsum(a):
    return abs(a[1]) + abs(a[2]) + abs(a[3]) + abs(a[4])
def tm_rad(a):
    return abs(a[1]) + abs(a[2]) + abs(a[3]) + abs(a[4]) + a[5]
def tm_lo(a):
    return a[0] - tm_rad(a)
def tm_hi(a):
    return a[0] + tm_rad(a)
def tm_maxabs(a):
    return abs(a[0]) + tm_rad(a)
def tm_lin(a):
    return (a[0], a[1], a[2], a[3], a[4], 0)
def tm_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5])
def tm_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3], a[4] - b[4], a[5] + b[5])
def tm_neg(a):
    return (-a[0], -a[1], -a[2], -a[3], -a[4], a[5])
def tm_scale_int(k, a):
    ak = abs(k)
    return (k * a[0], k * a[1], k * a[2], k * a[3], k * a[4], ak * a[5])
def tm_scale_S(k, a):
    return (k * a[0] // S, k * a[1] // S, k * a[2] // S, k * a[3] // S, k * a[4] // S, cdiv(abs(k) * a[5], S) + 5)
def tm_mul(a, b):
    ac, ag0, ag1, ag2, ag3, ar = a
    bc, bg0, bg1, bg2, bg3, br = b
    c_ = ac * bc // S
    g0_ = (ac * bg0 + bc * ag0) // S
    g1_ = (ac * bg1 + bc * ag1) // S
    g2_ = (ac * bg2 + bc * ag2) // S
    g3_ = (ac * bg3 + bc * ag3) // S
    ga = abs(ag0) + abs(ag1) + abs(ag2) + abs(ag3)
    gb = abs(bg0) + abs(bg1) + abs(bg2) + abs(bg3)
    rem = ga * gb + (abs(ac) + ga) * br + (abs(bc) + gb) * ar + ar * br
    return (c_, g0_, g1_, g2_, g3_, cdiv(rem, S) + 5)
def tm_sq(a):
    return tm_mul(a, a)
TM_ZERO = (0, 0, 0, 0, 0, 0)
TM_ONE = (S, 0, 0, 0, 0, 0)
CTM_ZERO = (TM_ZERO, TM_ZERO)
CTM_ONE = (TM_ONE, TM_ZERO)
def ctm_real(a):
    return (a, TM_ZERO)
def ctm_add(a, b):
    return (tm_add(a[0], b[0]), tm_add(a[1], b[1]))
def ctm_sub(a, b):
    return (tm_sub(a[0], b[0]), tm_sub(a[1], b[1]))
def ctm_neg(a):
    return (tm_neg(a[0]), tm_neg(a[1]))
def ctm_conj(a):
    return (a[0], tm_neg(a[1]))
def ctm_scale_S(k, a):
    return (tm_scale_S(k, a[0]), tm_scale_S(k, a[1]))
def ctm_mul(a, b):
    return (tm_sub(tm_mul(a[0], b[0]), tm_mul(a[1], b[1])), tm_add(tm_mul(a[0], b[1]), tm_mul(a[1], b[0])))
def ctm_norm_lo(z):
    l0, h0 = (tm_lo(z[0]), tm_hi(z[0]))
    rx = l0 if l0 > 0 else -h0 if h0 < 0 else 0
    l1, h1 = (tm_lo(z[1]), tm_hi(z[1]))
    ry = l1 if l1 > 0 else -h1 if h1 < 0 else 0
    return max(rx, ry)
def ctm_norm_hi(z):
    return tm_maxabs(z[0]) + tm_maxabs(z[1])
def ctm_lin(z):
    return (tm_lin(z[0]), tm_lin(z[1]))
def check_div_tm(num, den, w):
    if w[5] < 0:
        return False
    l, h = (tm_lo(den), tm_hi(den))
    dlo = l if l > 0 else -h if h < 0 else 0
    if dlo <= 0:
        return False
    res = tm_sub(num, tm_mul(den, tm_lin(w)))
    return tm_maxabs(res) * S <= w[5] * dlo
def synth_div_tm(num, den):
    l, h = (tm_lo(den), tm_hi(den))
    dlo = l if l > 0 else -h if h < 0 else 0
    if dlo <= 0:
        return None
    dc = den[0] * INV_S
    if abs(dc) < 1e-15:
        return None
    nc = num[0] * INV_S
    qc = nc / dc
    inv_d = 1.0 / dc
    inv_d2 = inv_d * inv_d
    g = [round((num[k] * INV_S * dc - nc * (den[k] * INV_S)) * inv_d2 * S) for k in range(1, 5)]
    c = round(qc * S)
    wlin = (c, g[0], g[1], g[2], g[3], 0)
    res = tm_sub(num, tm_mul(den, wlin))
    r = max(0, cdiv(tm_maxabs(res) * S, dlo))
    w = (c, g[0], g[1], g[2], g[3], r)
    if not check_div_tm(num, den, w):
        return None
    return w
def synth_inv_tm(a):
    return synth_div_tm(TM_ONE, a)
def check_pow_neg32(r2, w):
    ylo = tm_lo(tm_lin(w))
    r2lo = tm_lo(r2)
    if w[5] < 0 or ylo <= 0 or r2lo <= 0:
        return False
    p = tm_mul(tm_lin(w), r2)
    res = tm_sub(TM_ONE, tm_mul(tm_sq(p), r2))
    return tm_maxabs(res) * S2 * S2 <= w[5] * ylo * (r2lo * r2lo * r2lo)
def synth_pow_neg32(r2):
    r2lo = tm_lo(r2)
    if r2lo <= 0:
        return None
    c0 = r2[0] * INV_S
    if c0 <= 0:
        return None
    v = F.power(c0, 3)
    dv = -1.5 * F.power(c0, 5)
    c = round(v * S)
    g = [round(dv * (r2[k] * INV_S) * S) for k in range(1, 5)]
    wlin = (c, g[0], g[1], g[2], g[3], 0)
    ylo = tm_lo(wlin)
    if ylo <= 0:
        return None
    p = tm_mul(wlin, r2)
    res = tm_sub(TM_ONE, tm_mul(tm_sq(p), r2))
    den = ylo * (r2lo * r2lo * r2lo)
    r = max(0, cdiv(tm_maxabs(res) * S2 * S2, den))
    w = (c, g[0], g[1], g[2], g[3], r)
    if not check_pow_neg32(r2, w):
        return None
    return w
def check_pow_neg52(r2, w):
    ylo = tm_lo(tm_lin(w))
    r2lo = tm_lo(r2)
    if w[5] < 0 or ylo <= 0 or r2lo <= 0:
        return False
    p = tm_mul(tm_mul(tm_lin(w), r2), r2)
    res = tm_sub(TM_ONE, tm_mul(tm_sq(p), r2))
    return tm_maxabs(res) * S2 * S2 * S2 <= w[5] * ylo * r2lo ** 5
def synth_pow_neg52(r2):
    r2lo = tm_lo(r2)
    if r2lo <= 0:
        return None
    c0 = r2[0] * INV_S
    if c0 <= 0:
        return None
    v = F.power(c0, 5)
    dv = -2.5 * F.power(c0, 7)
    c = round(v * S)
    g = [round(dv * (r2[k] * INV_S) * S) for k in range(1, 5)]
    wlin = (c, g[0], g[1], g[2], g[3], 0)
    ylo = tm_lo(wlin)
    if ylo <= 0:
        return None
    p = tm_mul(tm_mul(wlin, r2), r2)
    res = tm_sub(TM_ONE, tm_mul(tm_sq(p), r2))
    den = ylo * r2lo ** 5
    r = max(0, cdiv(tm_maxabs(res) * S2 * S2 * S2, den))
    w = (c, g[0], g[1], g[2], g[3], r)
    if not check_pow_neg52(r2, w):
        return None
    return w
def check_ctm_inv_sqrt(zt, w):
    rErr = min(w[0][5], w[1][5])
    ylo = ctm_norm_lo(ctm_lin(w))
    zlo = ctm_norm_lo(zt)
    if rErr < 0 or ylo <= 0 or zlo <= 0:
        return False
    wl = ctm_lin(w)
    res = ctm_sub(CTM_ONE, ctm_mul(ctm_mul(wl, wl), zt))
    return ctm_norm_hi(res) * S2 <= rErr * ylo * zlo
def check_same_branch(yOld, yNew):

    def mp(al, ah, bl, bh):
        return min(al * bl, al * bh, ah * bl, ah * bh)
    mr = mp(tm_lo(yOld[0]), tm_hi(yOld[0]), tm_lo(yNew[0]), tm_hi(yNew[0]))
    mi = mp(tm_lo(yOld[1]), tm_hi(yOld[1]), tm_lo(yNew[1]), tm_hi(yNew[1]))
    return mr + mi > 0
def synth_ctm_inv_sqrt(zt, align_old=None):
    zlo = ctm_norm_lo(zt)
    if zlo <= 0:
        return None
    zc = (zt[0][0] * INV_S, zt[1][0] * INV_S)
    if F.length(*zc) < 1e-15:
        return None
    v = F.turned(zc)
    if align_old is not None and v[0] * (align_old[0][0] * INV_S) + v[1] * (align_old[1][0] * INV_S) < 0:
        v = (-v[0], -v[1])
    dv = F.over((-0.5 * v[0], -0.5 * v[1]), zc)
    d = [F.times(dv, (zt[0][k] * INV_S, zt[1][k] * INV_S)) for k in range(1, 5)]
    wl = tuple((round(v[j] * S), *(round(x[j] * S) for x in d), 0) for j in (0, 1))
    ylo = ctm_norm_lo(wl)
    if ylo <= 0:
        return None
    res = ctm_sub(CTM_ONE, ctm_mul(ctm_mul(wl, wl), zt))
    r = max(0, cdiv(ctm_norm_hi(res) * S2, ylo * zlo))
    return (wl[0][:5] + (r,), wl[1][:5] + (r,))
def check_ctm_div(num, den, w):
    rErr = min(w[0][5], w[1][5])
    dlo = ctm_norm_lo(den)
    if rErr < 0 or dlo <= 0:
        return False
    res = ctm_sub(num, ctm_mul(den, ctm_lin(w)))
    return ctm_norm_hi(res) * S <= rErr * dlo
def synth_ctm_div(num, den):
    dlo = ctm_norm_lo(den)
    if dlo <= 0:
        return None
    dc = (den[0][0] * INV_S, den[1][0] * INV_S)
    if F.length(*dc) < 1e-15:
        return None
    nc = (num[0][0] * INV_S, num[1][0] * INV_S)
    q = F.over(nc, dc)
    inv_d2 = F.over((1.0, 0.0), F.times(dc, dc))
    d = []
    for k in range(1, 5):
        a, b = F.times((num[0][k] * INV_S, num[1][k] * INV_S), dc)
        e, f = F.times(nc, (den[0][k] * INV_S, den[1][k] * INV_S))
        d.append(F.times((a - e, b - f), inv_d2))
    wl = tuple((round(q[j] * S), *(round(x[j] * S) for x in d), 0) for j in (0, 1))
    res = ctm_sub(num, ctm_mul(den, wl))
    r = max(0, cdiv(ctm_norm_hi(res) * S, dlo))
    return (wl[0][:5] + (r,), wl[1][:5] + (r,))
def check_contract_axis(oldIv, newIv, c, gAx, otherG, r):
    olo, ohi = oldIv
    nlo, nhi = newIv
    if not olo <= nlo <= nhi <= ohi:
        return False
    mid = (olo + ohi) // 2
    half = ohi - mid
    if half <= 0:
        return olo == nlo and ohi == nhi
    bound = otherG + r
    okLo = nlo == olo or (gAx > 0 and gAx * (nlo - mid) <= (-c - bound) * half) or (gAx < 0 and -gAx * (nlo - mid) <= (c - bound) * half)
    okHi = nhi == ohi or (gAx > 0 and (bound - c) * half <= gAx * (nhi - mid)) or (gAx < 0 and (c + bound) * half <= -gAx * (nhi - mid))
    return okLo and okHi
def check_contract_zero_tm(oldBox, newBox, ztm):
    gsum = tm_gsum(ztm)
    c, g0, g1, g2, g3, r = ztm
    gs = (g0, g1, g2, g3)
    for ax in range(4):
        if not check_contract_axis(oldBox[ax], newBox[ax], c, gs[ax], gsum - abs(gs[ax]), r):
            return False
    return True
def synth_contract_box(oldBox, ztm):
    gsum = tm_gsum(ztm)
    c, g0, g1, g2, g3, r = ztm
    gs = (g0, g1, g2, g3)
    nb = []
    vol_ratio = 1.0
    for ax in range(4):
        olo, ohi = oldBox[ax]
        mid = (olo + ohi) // 2
        half = ohi - mid
        gAx = gs[ax]
        if half <= 0 or gAx == 0:
            nb.append((olo, ohi))
            continue
        bound = gsum - abs(gAx) + r
        if gAx > 0:
            nlo = mid + (-c - bound) * half // gAx
            nhi = mid + cdiv((bound - c) * half, gAx)
        else:
            ga = -gAx
            nlo = mid + (c - bound) * half // ga
            nhi = mid + cdiv((c + bound) * half, ga)
        nlo = max(olo, nlo)
        nhi = min(ohi, nhi)
        if nlo > nhi:
            return None
        nb.append((nlo, nhi))
        if ohi > olo:
            vol_ratio *= (nhi - nlo) / (ohi - olo)
    nb = tuple(nb)
    assert check_contract_zero_tm(oldBox, nb, ztm)
    return (nb, vol_ratio)
def box_coord_tms(b):
    return (tm_var(b[0], 0), tm_var(b[1], 1), tm_var(b[2], 2), tm_var(b[3], 3))
def box_r2_tms(x3, y3, x4, y4):
    omx3 = tm_sub(TM_ONE, x3)
    omx4 = tm_sub(TM_ONE, x4)
    return (TM_ONE, tm_add(tm_sq(x3), tm_sq(y3)), tm_add(tm_sq(x4), tm_sq(y4)), tm_add(tm_sq(omx3), tm_sq(y3)), tm_add(tm_sq(omx4), tm_sq(y4)), tm_add(tm_sq(tm_sub(x3, x4)), tm_sq(tm_sub(y3, y4))))
def box_d_tms(x3, y3, x4, y4):
    omx3 = tm_sub(TM_ONE, x3)
    omx4 = tm_sub(TM_ONE, x4)
    return (tm_sub(tm_mul(y3, omx4), tm_mul(omx3, y4)), tm_sub(tm_mul(y3, x4), tm_mul(x3, y4)), y4, tm_neg(y3))
def synth_ir3_wit6(r2s):
    res = []
    for p in range(6):
        w = synth_pow_neg32(r2s[p])
        if w is None:
            return None
        res.append(w)
    return tuple(res)
def synth_ir5_wit6(r2s):
    res = []
    for p in range(6):
        w = synth_pow_neg52(r2s[p])
        if w is None:
            return None
        res.append(w)
    return tuple(res)
def mk_e_tms(row, ir3):
    return tuple((ir3[p] if row_eps_is_pos(row, p) else tm_neg(ir3[p]) for p in range(6)))
def mk_dzdet_tm(es):
    a0 = tm_add(es[0], es[5])
    p0 = tm_mul(es[0], es[5])
    a1 = tm_add(es[1], es[4])
    p1 = tm_mul(es[1], es[4])
    a2 = tm_add(es[2], es[3])
    p2 = tm_mul(es[2], es[3])
    return tm_sub(tm_mul(tm_sub(a0, a1), tm_sub(p0, p2)), tm_mul(tm_sub(a0, a2), tm_sub(p0, p1)))
PAIR_IDX = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (0, 3): 2, (3, 0): 2, (1, 2): 3, (2, 1): 3, (1, 3): 4, (3, 1): 4, (2, 3): 5, (3, 2): 5}
COMBO_SIGNS = []
for idx in range(128):
    ma = idx // 16
    mb = idx % 16
    a = (1, 1 if ma >> 0 & 1 else -1, 1 if ma >> 1 & 1 else -1, 1 if ma >> 2 & 1 else -1)
    b = (1 if mb >> 0 & 1 else -1, 1 if mb >> 1 & 1 else -1, 1 if mb >> 2 & 1 else -1, 1 if mb >> 3 & 1 else -1)
    COMBO_SIGNS.append((a, b))
def mk_pair_ip10(mys):
    m0, m1, m2, m3 = mys
    return (ctm_mul(m0, ctm_conj(m0)), ctm_mul(m1, ctm_conj(m1)), ctm_mul(m2, ctm_conj(m2)), ctm_mul(m3, ctm_conj(m3)), ctm_mul(m0, ctm_conj(m1)), ctm_mul(m0, ctm_conj(m2)), ctm_mul(m0, ctm_conj(m3)), ctm_mul(m1, ctm_conj(m2)), ctm_mul(m1, ctm_conj(m3)), ctm_mul(m2, ctm_conj(m3)))
def combo_qp(ip, idx):
    (a0, a1, a2, a3), (b0, b1, b2, b3) = COMBO_SIGNS[idx]
    p00, p11, p22, p33, p01, p02, p03, p12, p13, p23 = ip

    def addS(s, t, acc):
        return acc if s == 0 else tm_add(acc, tm_scale_int(s, t))
    re0 = tm_add(tm_add(tm_scale_int(b0 * a0, p00[0]), tm_scale_int(b1 * a1, p11[0])), tm_add(tm_scale_int(b2 * a2, p22[0]), tm_scale_int(b3 * a3, p33[0])))
    re1 = addS(b0 * a1 + b1 * a0, p01[0], addS(b0 * a2 + b2 * a0, p02[0], addS(b0 * a3 + b3 * a0, p03[0], addS(b1 * a2 + b2 * a1, p12[0], addS(b1 * a3 + b3 * a1, p13[0], addS(b2 * a3 + b3 * a2, p23[0], re0))))))
    im1 = addS(b0 * a1 - b1 * a0, p01[1], addS(b0 * a2 - b2 * a0, p02[1], addS(b0 * a3 - b3 * a0, p03[1], addS(b1 * a2 - b2 * a1, p12[1], addS(b1 * a3 - b3 * a1, p13[1], addS(b2 * a3 - b3 * a2, p23[1], TM_ZERO))))))
    return (re1, im1)
def combo_p2(ip, idx):
    (a0, a1, a2, a3), _ = COMBO_SIGNS[idx]
    p00, p11, p22, p33, p01, p02, p03, p12, p13, p23 = ip
    d = tm_add(tm_add(p00[0], p11[0]), tm_add(p22[0], p33[0]))
    off = tm_add(tm_add(tm_add(tm_scale_int(a0 * a1, p01[0]), tm_scale_int(a0 * a2, p02[0])), tm_add(tm_scale_int(a0 * a3, p03[0]), tm_scale_int(a1 * a2, p12[0]))), tm_add(tm_scale_int(a1 * a3, p13[0]), tm_scale_int(a2 * a3, p23[0])))
    return tm_add(d, tm_scale_int(2, off))
PERMS = ((0, 1, 2, 3), (1, 0, 2, 3), (0, 2, 1, 3), (2, 3, 0, 1))
def build_B8_ctm(permTag, ms, qs, row, ilam, ir3, ir5, w1, w2, bns, cb):
    pL1, pL2, pH1, pH2 = PERMS[permTag]
    mL1 = ctm_real(ms[pL1])
    mL2 = ctm_real(ms[pL2])
    mH1 = ctm_real(ms[pH1])
    mH2 = ctm_real(ms[pH2])
    mL = ctm_add(mL1, mL2)
    halfS = S // 2
    threeHalfS = 3 * halfS

    def kpq(a, b):
        pidx = PAIR_IDX[a, b]
        sgn = 1 if row_eps_is_pos(row, pidx) else -1
        kv = ctm_real(tm_scale_S(sgn * halfS, tm_mul(ir3[pidx], ilam)))
        fac5 = ctm_real(tm_scale_S(sgn * threeHalfS, tm_mul(ir5[pidx], ilam)))
        dq = ctm_sub(qs[a], qs[b])
        dq2 = ctm_mul(dq, dq)
        return (kv, ctm_mul(fac5, dq2), ctm_mul(fac5, ctm_conj(dq2)))
    cL1H1, aL1H1, gL1H1 = kpq(pL1, pH1)
    cL1H2, aL1H2, gL1H2 = kpq(pL1, pH2)
    cL2H1, aL2H1, gL2H1 = kpq(pL2, pH1)
    cL2H2, aL2H2, gL2H2 = kpq(pL2, pH2)
    cH1H2, aH1H2, gH1H2 = kpq(pH1, pH2)
    k12, p12, q12 = kpq(pL1, pL2)
    cL12 = ctm_mul(mL, k12)
    aL12 = ctm_mul(mL, p12)
    gL12 = ctm_mul(mL, q12)
    S1 = ctm_add(ctm_mul(mH1, cL1H1), ctm_mul(mH2, cL1H2))
    S2 = ctm_add(ctm_mul(mH1, cL2H1), ctm_mul(mH2, cL2H2))
    A1 = ctm_add(ctm_mul(mH1, aL1H1), ctm_mul(mH2, aL1H2))
    A2 = ctm_add(ctm_mul(mH1, aL2H1), ctm_mul(mH2, aL2H2))
    G1 = ctm_add(ctm_mul(mH1, gL1H1), ctm_mul(mH2, gL1H2))
    G2 = ctm_add(ctm_mul(mH1, gL2H1), ctm_mul(mH2, gL2H2))
    dS = ctm_sub(S1, S2)
    dA = ctm_sub(A1, A2)
    dG = ctm_sub(G1, G2)
    w12 = ctm_mul(w1, w2)
    mH1mL = ctm_mul(mH1, mL)
    mH2mL = ctm_mul(mH2, mL)
    mH1mH2 = ctm_mul(mH1, mH2)

    def mix(x1, x2):
        return ctm_add(x1, ctm_mul(w2, ctm_sub(x2, x1)))
    c12m = mix(cL1H2, cL2H2)
    c11m = mix(cL1H1, cL2H1)
    a11m = mix(aL1H1, aL2H1)
    a12m = mix(aL1H2, aL2H2)
    g12m = mix(gL1H2, gL2H2)
    S1m = ctm_sub(S1, ctm_mul(w2, dS))
    A1m = ctm_sub(A1, ctm_mul(w2, dA))
    G1m = ctm_sub(G1, ctm_mul(w2, dG))
    bhL1 = bns[pL1]
    bhL2 = bns[pL2]
    bhH2 = bns[pH2]
    u4 = ctm_scale_S(cb, ctm_add(ctm_mul(w1, bhL1), ctm_mul(w2, bhL2)))
    u5 = ctm_scale_S(cb, ctm_sub(bhL1, bhL2))
    u6 = ctm_scale_S(cb, ctm_mul(mH2, bhH2))
    v0 = u4
    v1 = ctm_scale_S(cb, ctm_mul(w12, ctm_sub(bhL1, bhL2)))
    v2 = u6
    return [[ctm_add(CTM_ONE, S1m), ctm_mul(w12, dS), ctm_neg(ctm_mul(mH2mL, c12m)), A1m, ctm_mul(w12, dA), ctm_neg(ctm_mul(mH1, a11m)), ctm_neg(ctm_mul(mH2, a12m)), CTM_ZERO], [dS, ctm_add(CTM_ONE, ctm_add(cL12, ctm_sub(S1, ctm_mul(w1, dS)))), ctm_neg(ctm_mul(mH2mL, ctm_sub(cL1H2, cL2H2))), dA, ctm_add(aL12, ctm_sub(A1, ctm_mul(w1, dA))), ctm_neg(ctm_mul(mH1, ctm_sub(aL1H1, aL2H1))), ctm_neg(ctm_mul(mH2, ctm_sub(aL1H2, aL2H2))), CTM_ZERO], [ctm_neg(ctm_mul(mH1mL, c11m)), ctm_neg(ctm_mul(mH1mL, ctm_mul(w12, ctm_sub(cL1H1, cL2H1)))), ctm_neg(ctm_mul(ctm_mul(mH1mH2, mL), cH1H2)), ctm_neg(ctm_mul(mH1mL, a11m)), ctm_neg(ctm_mul(mH1mL, ctm_mul(w12, ctm_sub(aL1H1, aL2H1)))), ctm_add(ctm_mul(mH1mL, a11m), ctm_mul(mH1mH2, aH1H2)), ctm_neg(ctm_mul(mH1mH2, aH1H2)), CTM_ZERO], [ctm_neg(S1m), ctm_neg(ctm_mul(w12, dS)), ctm_add(mH2, ctm_mul(mH2mL, c12m)), ctm_neg(A1m), ctm_neg(ctm_mul(w12, dA)), ctm_mul(mH1, a11m), ctm_mul(mH2, a12m), CTM_ZERO], [G1m, ctm_mul(w12, dG), ctm_neg(ctm_mul(mH2mL, g12m)), ctm_add(CTM_ONE, S1m), ctm_mul(w12, dS), ctm_neg(ctm_mul(mH1, c11m)), ctm_neg(ctm_mul(mH2, c12m)), u4], [dG, ctm_add(gL12, ctm_sub(G1, ctm_mul(w1, dG))), ctm_neg(ctm_mul(mH2mL, ctm_sub(gL1H2, gL2H2))), dS, ctm_add(CTM_ONE, ctm_add(cL12, ctm_sub(S1, ctm_mul(w1, dS)))), ctm_neg(ctm_mul(mH1, ctm_sub(cL1H1, cL2H1))), ctm_neg(ctm_mul(mH2, ctm_sub(cL1H2, cL2H2))), u5], [ctm_neg(ctm_mul(mH2mL, g12m)), ctm_neg(ctm_mul(mH2mL, ctm_mul(w12, ctm_sub(gL1H2, gL2H2)))), ctm_mul(mH2mL, ctm_add(ctm_mul(mL, g12m), ctm_mul(mH1, gH1H2))), ctm_neg(ctm_mul(mH2mL, c12m)), ctm_neg(ctm_mul(mH2mL, ctm_mul(w12, ctm_sub(cL1H2, cL2H2)))), ctm_neg(ctm_mul(mH1mH2, cH1H2)), ctm_add(mH2, ctm_add(ctm_mul(mH2mL, c12m), ctm_mul(mH1mH2, cH1H2))), u6], [v0, v1, v2, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO, CTM_ZERO]]

