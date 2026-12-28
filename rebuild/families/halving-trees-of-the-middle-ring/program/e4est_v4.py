"""Fast float bounds over many boxes at once (numpy): an estimate which test can close a box. Only a guide for the search."""
import sys, time, math
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from escmap_iv_v1 import CB, cdiv, sqrt_branch, const, realiv  # noqa: E402

I = 1j
import os
ZR = float(os.environ.get('ZR', '0.1')); ZG = float(os.environ.get('ZG', '0.1'))
ZONED = [0]
YFO = os.environ.get('YFO', '1') == '1'
RELSPLIT = os.environ.get('RELSPLIT', '1') == '1'
USE_YF = os.environ.get('YF', '1') == '1'
K5CNT = [0]
ZO = float(os.environ.get('ZO', '0')); ZS = float(os.environ.get('ZS', '0'))
ONESIDED = os.environ.get('ONESIDED', '1') == '1'
KL = []
XW = float(os.environ.get('XW', '8'))
KT = []  # kill type per killed box: 1 K1, 2 K23, 3 K4, 4 YF, 5 zone


def dist_rect(rl, rh, il, ih, p):
    """min and max distance from the rectangle to the point p (arrays)."""
    dx = np.maximum(0, np.maximum(rl - p.real, p.real - rh)); dy = np.maximum(0, np.maximum(il - p.imag, p.imag - ih))
    dmin = np.hypot(dx, dy)
    Dx = np.maximum(np.abs(rl - p.real), np.abs(rh - p.real)); Dy = np.maximum(np.abs(il - p.imag), np.abs(ih - p.imag))
    return dmin, np.hypot(Dx, Dy)


def absiv(z):
    """bounds of |z| over a complex box z (CB)."""
    lo2, hi2 = z.abs2()
    return np.sqrt(np.maximum(lo2, 0)), np.sqrt(hi2)


def evaluate(C, T=None):
    N = C.shape[0]
    x2l, x2h, x3l, x3h = C[:, 0], C[:, 1], C[:, 2], C[:, 3]
    if T is None:
        tl = x3l - x2h; th = x3h - x2l
    else:
        tl = T[:, 0].copy(); th = T[:, 1].copy()
    valid = (tl > 0) & (x2l > 0)
    tl = np.where(valid, tl, 1.0); th = np.where(valid, th, 2.0)
    k2l = np.sqrt(1 + x2l ** 2); k2h = np.sqrt(1 + x2h ** 2); k3l = np.sqrt(1 + x3l ** 2); k3h = np.sqrt(1 + x3h ** 2)
    W2 = CB(C[:, 4], C[:, 5], C[:, 6], C[:, 7]); W3 = CB(C[:, 8], C[:, 9], C[:, 10], C[:, 11])
    p2m, p2M = dist_rect(C[:, 4], C[:, 5], C[:, 6], C[:, 7], 1j)
    q2m, q2M = dist_rect(C[:, 4], C[:, 5], C[:, 6], C[:, 7], -1j)
    p3m, p3M = dist_rect(C[:, 8], C[:, 9], C[:, 10], C[:, 11], 1j)
    q3m, q3M = dist_rect(C[:, 8], C[:, 9], C[:, 10], C[:, 11], -1j)
    D = W2 - W3
    gm, gM = absiv(D)
    sing = (p2m <= 0) | (q2m <= 0) | (p3m <= 0) | (q3m <= 0) | (gm <= 0)
    with np.errstate(all='ignore'):
        aL = 8 / (k2h * p2M) ** 1.5; aH = 8 / (k2l * p2m) ** 1.5
        bL = 8 / (k2h * q2M) ** 1.5; bH = 8 / (k2l * q2m) ** 1.5
        cL = 8 / (k3h * p3M) ** 1.5; cH = 8 / (k3l * p3m) ** 1.5
        dL = 8 / (k3h * q3M) ** 1.5; dH = 8 / (k3l * q3m) ** 1.5
        eL = 8 / (th * gM) ** 1.5; eH = 8 / (tl * gm) ** 1.5
    x2 = realiv(x2l, x2h); x3 = realiv(x3l, x3h); t = realiv(tl, th)
    ix3 = CB(np.ones(N), np.ones(N), x3l, x3h); ix2 = CB(np.ones(N), np.ones(N), x2l, x2h)
    jx3 = CB(np.ones(N), np.ones(N), -x3h, -x3l); jx2 = CB(np.ones(N), np.ones(N), -x2h, -x2l)
    d1 = (ix3 * W2 - ix2 * W3 + t).scale(0.5); d0 = (jx3 * W2 - jx2 * W3 + t).scale(0.5)
    d1L, d1H = absiv(d1); d0L, d0H = absiv(d0)
    d2L, d2H = absiv(W3 - x3); d3L, d3H = absiv(x2 - W2)
    BL, BH = absiv(x3 * W2 - x2 * W3)
    W2L, W2H = absiv(W2); W3L, W3H = absiv(W3)
    with np.errstate(all='ignore'):
        # y-free mass box (lower bounds: num lo / den hi; upper: num hi / den lo)
        one_m = lambda L, H: np.maximum(0, np.maximum(1 - H, L - 1))
        diffL = lambda xL, xH, yL, yH: np.maximum(0, np.maximum(xL - yH, yL - xH))  # lower bound of | |x| - |y| |
        m2lo = np.maximum(one_m(cL, cH) * d2L / ((eH + bH) * d0H), one_m(dL, dH) * d2L / ((eH + aH) * d1H))
        m2hi = np.minimum((1 + cH) * d2H / (diffL(eL, eH, bL, bH) * d0L), (1 + dH) * d2H / (diffL(eL, eH, aL, aH) * d1L))
        m3lo = np.maximum(one_m(bL, bH) * d3L / ((eH + cH) * d1H), one_m(aL, aH) * d3L / ((eH + dH) * d0H))
        m3hi = np.minimum((1 + bH) * d3H / (diffL(eL, eH, cL, cH) * d1L), (1 + aH) * d3H / (diffL(eL, eH, dL, dH) * d0L))
    m2hi = np.where(np.isfinite(m2hi), m2hi, 1e12); m3hi = np.where(np.isfinite(m3hi), m3hi, 1e12)
    m2lo = np.where(np.isfinite(m2lo), m2lo, 0.0); m3lo = np.where(np.isfinite(m3lo), m3lo, 0.0)
    scope = 2 * x2h / tl
    k1 = (m2lo > m2hi) | (m3lo > np.minimum(m3hi, scope)) | (m3lo >= scope)
    m3hi = np.minimum(m3hi, scope)
    # sandwich + pole kills, worst over a log grid of the mass box
    allkill = np.ones(N, dtype=bool)
    m2lo_ = np.maximum(m2lo, 1e-9); m3lo_ = np.maximum(m3lo, 1e-12)
    m2hi_ = np.maximum(np.minimum(m2hi, 1e9), m2lo_); m3hi_ = np.maximum(m3hi, m3lo_)
    for f2 in (0.0, 0.2, 0.4, 0.6, 0.8, 1.0):
        M2 = np.exp(np.log(m2lo_) * (1 - f2) + np.log(m2hi_) * f2)
        for f3 in (0.0, 0.33, 0.67, 1.0):
            M3 = np.exp(np.log(m3lo_) * (1 - f3) + np.log(m3hi_) * f3)
            with np.errstate(all='ignore'):
                M4 = 2 + M2 + M3
                Dd = 2 * x2l - M3 * th  # lower bound of D
                DdH = 2 * x2h - M3 * tl
                Z3pH = 2 * x3h + M2 * th
                QB = 2 * M4 + M2 * DdH * W2H + M3 * Z3pH * W3H
                Nn = 1 + 2 * M2 + 2 * M3 + M2 * M3
                sdiv = lambda num, den: np.where(den > 0, num / np.where(den > 0, den, 1.0), np.inf)
                # |2 W3 + M2 (W3 - W2)| lower bound etc. via boxes
                v3 = absiv((W3.scale(2.0) + (W3 - W2) * CB(M2, M2, np.zeros(N), np.zeros(N))))[0]
                v4 = absiv((W2 * CB(M2, M2, np.zeros(N), np.zeros(N)) + W3 * CB(M3, M3, np.zeros(N), np.zeros(N))))[0]
                v6 = absiv((W2.scale(2.0) + (W2 - W3) * CB(M3, M3, np.zeros(N), np.zeros(N))))[0]
                v7 = np.hypot(M2 * x2l + M3 * x3l, M4)
                v9 = absiv(CB(-M2 * 0, -M2 * 0, M4, M4) - W2 * CB(M2, M2, np.zeros(N), np.zeros(N)) - W3 * CB(M3, M3, np.zeros(N), np.zeros(N)))[0]
                v10 = absiv(CB(np.zeros(N), np.zeros(N), -M4, -M4) - W2 * CB(M2, M2, np.zeros(N), np.zeros(N)) - W3 * CB(M3, M3, np.zeros(N), np.zeros(N)))[0]
                Ys = [
                    (k3h * (cH + dH) + M2 * th * eH) / (2 * x3l + M2 * tl),
                    (M2 * k2h * (aH + bH) + M3 * k3h * (cH + dH)) / (2 * (M2 * x2l + M3 * x3l)),
                    sdiv(p3M * cH + q3M * dH + M2 * gM * eH, v3),
                    sdiv(M2 * (p2M * aH + q2M * bH) + M3 * (p3M * cH + q3M * dH), 2 * v4),
                    sdiv(k2h * (aH + bH) + M3 * th * eH, Dd),
                    sdiv(p2M * aH + q2M * bH + M3 * gM * eH, v6),
                    (2 + M2 * k2h * aH + M3 * k3h * cH) / v7,
                    (2 + M2 * k2h * bH + M3 * k3h * dH) / v7,
                    sdiv(2 + M2 * p2M * aH + M3 * p3M * cH, v9),
                    sdiv(2 + M2 * q2M * bH + M3 * q3M * dH, v10),
                    sdiv(bH * d0H + aH * d1H, BL), sdiv(dH * d0H + cH * d1H, BL),
                ]
                Y = np.min(np.stack(Ys), axis=0)
                r = Y ** 2 * QB ** 3 / (64 * Nn ** 3)
                kill = (r < 1)
                kill |= (Y < 1) & (eL > Y) & ((1 - Y) * (eL - Y) > (aH + Y) * (dH + Y))
                s01 = d0H + d1H
                kill |= (cL * d1L > Y * s01 + dH * d0H) | (dL * d0L > Y * s01 + cH * d1H) | (aL * d1L > Y * s01 + bH * d0H) | (bL * d0L > Y * s01 + aH * d1H)
            allkill &= kill
    k23 = allkill
    # identity kills I1, I2 per mask (complex boxes)
    k4 = np.zeros(N, dtype=bool)
    need = ~(k1 | k23) & ~sing
    if need.any():
        idx = np.nonzero(need)[0]
        Cs = C[idx]
        n = len(idx)
        W2s = CB(Cs[:, 4], Cs[:, 5], Cs[:, 6], Cs[:, 7]); W3s = CB(Cs[:, 8], Cs[:, 9], Cs[:, 10], Cs[:, 11])
        x2s = realiv(Cs[:, 0], Cs[:, 1]); x3s = realiv(Cs[:, 2], Cs[:, 3]); ts = realiv(tl[idx], th[idx])
        Ic = const(n, 0.0, 1.0); m4c = const(n, -4.0); one = const(n, 1.0)
        Ls = [(Ic - x2s) * (Ic - W2s), (-Ic - x2s) * (-Ic - W2s), (Ic - x3s) * (Ic - W3s), (-Ic - x3s) * (-Ic - W3s), (-ts) * (W2s - W3s)]
        roots = []; okb = np.ones(n, dtype=bool)
        for L in Ls:
            z, o1 = cdiv(m4c, L); S, o2 = sqrt_branch(z); roots.append(S * S * S); okb &= o1 & o2
        a0, b0, c0, dd0, e0 = roots
        ix3s = CB(np.ones(n), np.ones(n), Cs[:, 2], Cs[:, 3]); ix2s = CB(np.ones(n), np.ones(n), Cs[:, 0], Cs[:, 1])
        jx3s = CB(np.ones(n), np.ones(n), -Cs[:, 3], -Cs[:, 2]); jx2s = CB(np.ones(n), np.ones(n), -Cs[:, 1], -Cs[:, 0])
        d1s = (ix3s * W2s - ix2s * W3s + ts).scale(0.5); d0s = (jx3s * W2s - jx2s * W3s + ts).scale(0.5)
        d1Ls, d1Hs = absiv(d1s); d0Ls, d0Hs = absiv(d0s)
        eLs = eL[idx]; cHs = cH[idx]; dHs = dH[idx]; aHs = aH[idx]; bHs = bH[idx]
        allm = np.ones(n, dtype=bool)
        for sa in (1, -1):
            for sb in (1, -1):
                for sc in (1, -1):
                    for sd in (1, -1):
                        a = a0.scale(sa); b = b0.scale(sb); c = c0.scale(sc); d = dd0.scale(sd)
                        oma = one - a; omb = one - b; omc = one - c; omd = one - d
                        oaL, oaH = absiv(oma); obL, obH = absiv(omb); ocL, ocH = absiv(omc); odL, odH = absiv(omd)
                        X1L, _ = absiv(oma * d1s - omb * d0s)
                        X2L, _ = absiv(omd * d0s - omc * d1s)
                        k_1 = eLs * X1L > 1.05 * (oaH * cHs * d1Hs + obH * dHs * d0Hs)
                        k_2 = eLs * X2L > 1.05 * (odH * bHs * d0Hs + ocH * aHs * d1Hs)
                        allm &= (k_1 | k_2)
        k4[idx] = allm & okb
    k1 &= valid; k23 &= valid; k4 &= valid
    killed = (k1 | k23 | k4) if ONESIDED else ((k1 | k23 | k4) & ~sing)
    ktype = np.where(k1, 1, np.where(k23, 2, np.where(k4, 3, 0)))
    if USE_YF:
        need5 = ~killed & ~sing & (fo_guard(C) if YFO else True)
        if need5.any():
            k5 = yf_kill_fo(C[need5]) if YFO else yf_kill(C[need5])
            kk = np.zeros(N, dtype=bool); kk[np.nonzero(need5)[0]] = k5
            K5CNT[0] += int(kk.sum())
            ktype = np.where(kk & (ktype == 0), 4, ktype)
            killed |= kk
    # v2: zone-out boxes entirely inside a pole disc (radius ZR) or the collision band (|W2 - W3| <= ZG): handled by zone lemmas
    zoned = (p2M <= ZR) | (q2M <= ZR) | (p3M <= ZR) | (q3M <= ZR) | (gM <= ZG)
    zoned |= ((p2M <= ZO) & (q3M <= ZO)) | ((q2M <= ZO) & (p3M <= ZO))  # opposite-pole zone D(+-i, ZO) x D(-+i, ZO)
    zoned |= ((p2M <= ZS) & (p3M <= ZS)) | ((q2M <= ZS) & (q3M <= ZS))  # same-pole corner D(+-i, ZS) x D(+-i, ZS)
    zoned &= ~killed
    ktype = np.where(zoned, 5, ktype)
    ZONED[0] += int(zoned.sum())
    killed |= zoned
    KT.append(ktype[killed])
    return killed, (k1 & ~sing).sum(), (k23 & ~k1 & ~sing).sum(), (k4 & ~k1 & ~k23).sum(), ktype


def run(x2, x3, W2c, R2, W3c, R3, maxdepth, x2w=0.0, x3w=0.0, maxcells=2_000_000, verbose=True):
    C = np.array([[x2 - x2w / 2, x2 + x2w / 2, x3 - x3w / 2, x3 + x3w / 2,
                   W2c.real - R2, W2c.real + R2, W2c.imag - R2, W2c.imag + R2,
                   W3c.real - R3, W3c.real + R3, W3c.imag - R3, W3c.imag + R3]])
    killed = 0; t0 = time.time(); pd = []; kc = np.zeros(3, dtype=np.int64)
    esc = np.zeros((0, 12))
    for depth in range(maxdepth + 1):
        if C.shape[0] == 0:
            break
        k, n1, n2, n3 = evaluate(C)
        kc += [n1, n2, n3]
        nk = int(k.sum()); killed += nk; surv = C[~k]; pd.append((depth, C.shape[0], nk))
        KL.append(C[k])
        if depth == maxdepth or surv.shape[0] > maxcells:
            esc = surv; break
        wW = surv[:, [5, 7, 9, 11]] - surv[:, [4, 6, 8, 10]]
        if RELSPLIT:
            # relative width: W2 dims / distance of the W2-box to {+-i} and to the W3-box; W3 dims likewise
            p2m_, _ = dist_rect(surv[:, 4], surv[:, 5], surv[:, 6], surv[:, 7], 1j); q2m_, _ = dist_rect(surv[:, 4], surv[:, 5], surv[:, 6], surv[:, 7], -1j)
            p3m_, _ = dist_rect(surv[:, 8], surv[:, 9], surv[:, 10], surv[:, 11], 1j); q3m_, _ = dist_rect(surv[:, 8], surv[:, 9], surv[:, 10], surv[:, 11], -1j)
            Dm = CB(surv[:, 4] - surv[:, 9], surv[:, 5] - surv[:, 8], surv[:, 6] - surv[:, 11], surv[:, 7] - surv[:, 10])
            gm_, _ = absiv(Dm)
            s2 = np.minimum(np.minimum(p2m_, q2m_), gm_) + 0.05 * (1 + np.abs(surv[:, 4:8]).max(axis=1))
            s3 = np.minimum(np.minimum(p3m_, q3m_), gm_) + 0.05 * (1 + np.abs(surv[:, 8:12]).max(axis=1))
            wW = wW / np.stack([s2, s2, s3, s3], axis=1)
        wx = np.stack([(surv[:, 1] - surv[:, 0]) / surv[:, 0] * XW, (surv[:, 3] - surv[:, 2]) / surv[:, 2] * XW], axis=1)
        j = np.argmax(np.concatenate([wx, wW], axis=1), axis=1)
        lo_idx = 2 * j; n = surv.shape[0]; ar = np.arange(n)
        mid = (surv[ar, lo_idx] + surv[ar, lo_idx + 1]) / 2
        A = surv.copy(); B = surv.copy(); A[ar, lo_idx + 1] = mid; B[ar, lo_idx] = mid
        C = np.vstack([A, B])
    if verbose:
        print('x2 %g x3 %g W2c %s R2 %g W3c %s R3 %g depth %d xw (%g,%g): killed %d unresolved %d [K1 %d K23 %d K4 %d] %.1fs' % (
            x2, x3, W2c, R2, W3c, R3, maxdepth, x2w, x3w, killed - ZONED[0], len(esc), kc[0], kc[1], kc[2], time.time() - t0), flush=True)
        print('  zoned-out boxes (pole discs r %g, collision band %g): %d; YF kills %d' % (ZR, ZG, ZONED[0], K5CNT[0]), flush=True)
        print('  per depth:', pd, flush=True)
    return killed, esc



def yf_kill(Cs):
    n = Cs.shape[0]
    W2s = CB(Cs[:, 4], Cs[:, 5], Cs[:, 6], Cs[:, 7]); W3s = CB(Cs[:, 8], Cs[:, 9], Cs[:, 10], Cs[:, 11])
    x2s = realiv(Cs[:, 0], Cs[:, 1]); x3s = realiv(Cs[:, 2], Cs[:, 3]); ts = realiv(Cs[:, 2] - Cs[:, 1], Cs[:, 3] - Cs[:, 0])
    Ic = const(n, 0.0, 1.0); m4c = const(n, -4.0); one = const(n, 1.0)
    Ls = [(Ic - x2s) * (Ic - W2s), (-Ic - x2s) * (-Ic - W2s), (Ic - x3s) * (Ic - W3s), (-Ic - x3s) * (-Ic - W3s), (-ts) * (W2s - W3s)]
    roots = []; okb = np.ones(n, dtype=bool)
    for L in Ls:
        z, o1 = cdiv(m4c, L); S, o2 = sqrt_branch(z); roots.append(S * S * S); okb &= o1 & o2
    a0, b0, c0, dd0, e0 = roots
    ix3s = CB(np.ones(n), np.ones(n), Cs[:, 2], Cs[:, 3]); ix2s = CB(np.ones(n), np.ones(n), Cs[:, 0], Cs[:, 1])
    jx3s = CB(np.ones(n), np.ones(n), -Cs[:, 3], -Cs[:, 2]); jx2s = CB(np.ones(n), np.ones(n), -Cs[:, 1], -Cs[:, 0])
    d1s = (ix3s * W2s - ix2s * W3s + ts).scale(0.5); d0s = (jx3s * W2s - jx2s * W3s + ts).scale(0.5)
    d2s = W3s - x3s; d3s = x2s - W2s
    tl = Cs[:, 2] - Cs[:, 1]; x2h = Cs[:, 1]
    def formkill(Nn, Dd):
        P = Nn * Dd.conj()
        return (P.rh < 0) | (P.il > 0) | (P.ih < 0)
    allm = np.ones(n, dtype=bool)
    for sa in (1, -1):
        for sb in (1, -1):
            for sc in (1, -1):
                for sd in (1, -1):
                    for se in (1, -1):
                        a = a0.scale(sa); b = b0.scale(sb); c = c0.scale(sc); d = dd0.scale(sd); e = e0.scale(se)
                        N3 = -((one - b) * d3s); D3 = (e - c) * d1s
                        N3p = -((one - a) * d3s); D3p = (e - d) * d0s
                        N2 = -((one - c) * d2s); D2 = (e - b) * d0s
                        N2p = -((one - d) * d2s); D2p = (e - a) * d1s
                        k = formkill(N3, D3) | formkill(N3p, D3p) | formkill(N2, D2) | formkill(N2p, D2p)
                        n3l, _ = N3.abs2(); _, d3h = D3.abs2()
                        k |= np.sqrt(n3l) * tl >= 2 * x2h * np.sqrt(d3h)
                        n3pl, _ = N3p.abs2(); _, d3ph = D3p.abs2()
                        k |= np.sqrt(n3pl) * tl >= 2 * x2h * np.sqrt(d3ph)
                        I1 = (one - a) * D3 - (one - b) * D3p   # (1-a)(e-c)d1 - (1-b)(e-d)d0
                        I2 = (one - c) * D2p - (one - d) * D2   # (1-c)(e-a)d1 - (1-d)(e-b)d0
                        k |= I1.excl0() | I2.excl0()
                        allm &= k
    return allm & okb


def fo_guard(C):
    p2m, _ = dist_rect(C[:, 4], C[:, 5], C[:, 6], C[:, 7], 1j); q2m, _ = dist_rect(C[:, 4], C[:, 5], C[:, 6], C[:, 7], -1j)
    p3m, _ = dist_rect(C[:, 8], C[:, 9], C[:, 10], C[:, 11], 1j); q3m, _ = dist_rect(C[:, 8], C[:, 9], C[:, 10], C[:, 11], -1j)
    Dm = CB(C[:, 4] - C[:, 9], C[:, 5] - C[:, 8], C[:, 6] - C[:, 11], C[:, 7] - C[:, 10])
    gm, _ = absiv(Dm)
    r2 = np.hypot((C[:, 5] - C[:, 4]) / 2, (C[:, 7] - C[:, 6]) / 2); r3 = np.hypot((C[:, 9] - C[:, 8]) / 2, (C[:, 11] - C[:, 10]) / 2)
    return (r2 < 0.5 * np.minimum(p2m, q2m)) & (r3 < 0.5 * np.minimum(p3m, q3m)) & ((r2 + r3) < 0.5 * gm)


def yf_vals(x2, x3, W2, W3, ref=None):
    t = x3 - x2
    Ls = [(1j - x2) * (1j - W2), (-1j - x2) * (-1j - W2), (1j - x3) * (1j - W3), (-1j - x3) * (-1j - W3), (x2 - x3) * (W2 - W3)]
    vs = []
    for k, L in enumerate(Ls):
        v = np.sqrt(-4.0 / L)
        if ref is not None:
            v = np.where(np.abs(v - ref[k]) <= np.abs(v + ref[k]), v, -v)
        vs.append(v)
    d1 = ((1 + 1j * x3) * W2 - (1 + 1j * x2) * W3 + t) / 2
    d0 = ((1 - 1j * x3) * W2 - (1 - 1j * x2) * W3 + t) / 2
    return vs, d0, d1, W3 - x3, x2 - W2, t


def yf_funcs(vs, d0, d1, d2, d3, t, x2, mask):
    sa, sb, sc, sd, se = mask
    a = sa * vs[0] ** 3; b = sb * vs[1] ** 3; c = sc * vs[2] ** 3; d = sd * vs[3] ** 3; e = se * vs[4] ** 3
    N3 = -(1 - b) * d3; D3 = (e - c) * d1; N3p = -(1 - a) * d3; D3p = (e - d) * d0
    N2 = -(1 - c) * d2; D2 = (e - b) * d0; N2p = -(1 - d) * d2; D2p = (e - a) * d1
    out = [('m', N3 * np.conj(D3)), ('m', N3p * np.conj(D3p)), ('m', N2 * np.conj(D2)), ('m', N2p * np.conj(D2p)),
           ('p', np.abs(N3) * t - 2 * x2 * np.abs(D3)), ('p', np.abs(N3p) * t - 2 * x2 * np.abs(D3p)),
           ('z', (1 - a) * D3 - (1 - b) * D3p), ('z', (1 - c) * D2p - (1 - d) * D2)]
    return out


MASKS32 = [(sa, sb, sc, sd, se) for sa in (1, -1) for sb in (1, -1) for sc in (1, -1) for sd in (1, -1) for se in (1, -1)]


def yf_kill_fo(Cs, SAFE=1.5):
    """first-order (centered form) estimate of the YF kills (non-rigorous; what affine arithmetic achieves)."""
    n = Cs.shape[0]
    lo = Cs[:, 0::2]; hi = Cs[:, 1::2]; cen = (lo + hi) / 2; rad = (hi - lo) / 2
    def pt(P):
        return P[:, 0], P[:, 1], P[:, 2] + 1j * P[:, 3], P[:, 4] + 1j * P[:, 5]
    x2c, x3c, W2c, W3c = pt(cen)
    B0 = yf_vals(x2c, x3c, W2c, W3c)
    dims = [j for j in range(6) if np.any(rad[:, j] > 0)]
    sh = []
    for j in dims:
        Pp = cen.copy(); Pm = cen.copy(); Pp[:, j] += rad[:, j]; Pm[:, j] -= rad[:, j]
        sh.append((yf_vals(*pt(Pp), ref=B0[0]), yf_vals(*pt(Pm), ref=B0[0]), pt(Pp)[0], pt(Pm)[0]))
    allm = np.ones(n, dtype=bool)
    for mask in MASKS32:
        f0 = yf_funcs(*B0, x2c, mask)
        fs = [(yf_funcs(*Bp, x2p, mask), yf_funcs(*Bm, x2m, mask)) for (Bp, Bm, x2p, x2m) in sh]
        mk = np.zeros(n, dtype=bool)
        for i, (kind, v) in enumerate(f0):
            if kind == 'm':
                er = np.zeros(n); ei = np.zeros(n)
                for fp, fm in fs:
                    vp = fp[i][1]; vm = fm[i][1]
                    er += np.abs(vp.real - vm.real) / 2 + np.abs(vp.real + vm.real - 2 * v.real) / 2
                    ei += np.abs(vp.imag - vm.imag) / 2 + np.abs(vp.imag + vm.imag - 2 * v.imag) / 2
                with np.errstate(invalid='ignore'):
                    k = (v.real + SAFE * er < 0) | (np.abs(v.imag) > SAFE * ei)
            else:
                err = np.zeros(n)
                for fp, fm in fs:
                    vp = fp[i][1]; vm = fm[i][1]
                    err += np.abs(vp - vm) / 2 + np.abs(vp + vm - 2 * v) / 2
                with np.errstate(invalid='ignore'):
                    k = (v > SAFE * err) if kind == 'p' else (np.abs(v) > SAFE * err)
            mk |= k & np.isfinite(np.abs(v))
        allm &= mk
    return allm


if __name__ == '__main__':
    a = sys.argv
    x2 = float(a[1]); x3 = float(a[2]); W2c = complex(float(a[3]), float(a[4])); R2 = float(a[5])
    W3c = complex(float(a[6]), float(a[7])); R3 = float(a[8]); md = int(a[9])
    x2w = float(a[10]) if len(a) > 10 else 0.0; x3w = float(a[11]) if len(a) > 11 else 0.0
    mc = int(a[12]) if len(a) > 12 else 2_000_000
    k, esc = run(x2, x3, W2c, R2, W3c, R3, md, x2w, x3w, mc)
    LEAFSTATS = True
    if len(esc):
        from escmap_fo_v2 import summarize
        summarize(esc)


def leafstats(KLs):
    L = np.vstack(KLs)
    T = np.concatenate(KT)
    xw2 = L[:, 1] - L[:, 0]; xw3 = L[:, 3] - L[:, 2]; ww = np.maximum(L[:, 5] - L[:, 4], L[:, 7] - L[:, 6]); w3 = np.maximum(L[:, 9] - L[:, 8], L[:, 11] - L[:, 10])
    print('  leaf kill types (1 K1, 2 K23, 3 K4, 4 YF, 5 zone):', np.bincount(T, minlength=6).tolist(), flush=True)
    for nm, w in (('x2w', xw2), ('x3w', xw3), ('W2w', ww), ('W3w', w3)):
        with np.errstate(divide='ignore'):
            lg = np.floor(np.log2(np.maximum(w, 1e-12))).astype(int)
        u, c = np.unique(lg, return_counts=True)
        print('  %s log2 histogram:' % nm, list(zip(u.tolist(), c.tolist())), flush=True)
    W2m = (L[:, 4] + L[:, 5]) / 2 + 1j * (L[:, 6] + L[:, 7]) / 2
    W3m = (L[:, 8] + L[:, 9]) / 2 + 1j * (L[:, 10] + L[:, 11]) / 2
    p2 = np.minimum(np.abs(W2m - 1j), np.abs(W2m + 1j)); p3 = np.minimum(np.abs(W3m - 1j), np.abs(W3m + 1j)); g = np.abs(W2m - W3m)
    dmin = np.minimum(np.minimum(p2, p3), g)
    which = np.argmin(np.stack([p2, p3, g]), axis=0)
    print('  leaves %d; by nearest singular set (pole2, pole3, coll):' % len(L), np.bincount(which, minlength=3).tolist(), flush=True)
    for lo, hi in ((0, 0.6), (0.6, 0.8), (0.8, 1.2), (1.2, 2), (2, 99)):
        m = (dmin >= lo) & (dmin < hi)
        print('    dist to nearest singular set in [%g, %g): %d leaves; by type' % (lo, hi, int(m.sum())), np.bincount(T[m], minlength=6).tolist(), flush=True)

if __name__ == '__main__':
    leafstats(KL)
    if os.environ.get('DUMP'):
        np.savez_compressed(os.environ['DUMP'], L=np.vstack(KL), T=np.concatenate(KT))
