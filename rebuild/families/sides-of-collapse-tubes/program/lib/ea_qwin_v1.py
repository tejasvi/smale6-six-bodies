import sys, os, math; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_hom_v8 as H8, ea_side_v1 as E
from ea_side_v1 import ONE
from p_prog_v1 import SG
def root(h, inc, a=-70., b=70.):
    for _ in range(64):
        m = (a + b) / 2
        if (h(10. ** m) > 0) == inc: b = m
        else: a = m
    return a if inc else b
INF = {}
def qwin(TT, neg, fl):
    nm = {n: i for i, n in H8.prg(TT.cls).names.items()}; U, L = {}, {}
    for n in H8.UPX + ('An', 'P1h'): c, e = H8.disc(fl[nm[n]]); U[n] = abs(c) + e; L[n] = abs(c) - e
    for n in ('Hk', 'K', 'Om', 'm5', 'mu5', 'd', 'Mx', 'x3'):
        if L[n] <= 0: return -9., 'low %s %.2g' % (n, L[n] / max(U[n], 1e-300))
    t1, t2 = max((TT.box[4] - TT.box[5]) / ONE, 0.), (TT.box[4] + TT.box[5]) / ONE
    if t1 <= 0: return -9., 't from 0'
    sg = SG[TT.cls][4]; th = t2 ** (1 / 3) * 1.0000001; tau = math.sqrt(t2) * 1.0000001; W = 1 + th ** 2; D, d = U['d'], L['d']; sig = sg * (-1 if neg else 1); h1, h2 = t1 ** 1.5, t2 ** 1.5; hc, hr = (h1 + h2) / 2, (h2 - h1) / 2 * 1.0001
    (a0, ra), (b0, rb), (x0, rx), (p0, rp) = (H8.disc(fl[nm[n]]) for n in ('mY', 'YMh', 'An', 'P1h')); x0, rx = 12 * x0, 12 * rx
    def comb(a, ra, b, rb, g, rg): c = a * g - sig * hc * b; e = ra * (abs(g) + rg) + abs(a) * rg + hr * abs(b) + (hc + hr) * rb; return abs(c), e
    k1, k2 = math.sqrt(t1), math.sqrt(t2) * 1.0000001; kc, kr = (k1 + k2) / 2, (k2 - k1) / 2 * 1.0001; sn = -1 if neg else 1; yk = abs(a0 + sn * kc * b0); er = ra + kr * abs(b0) + k2 * rb
    if yk <= er: return -9., 'low Ky'
    KyU, KyL = (yk + er) / d ** 2, (yk - er) / D ** 2; u = {n: U[n] / d for n in ('mu5', 'Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke')}; m5L, MxL = L['mu5'] / D, L['Mx'] / D
    fU, fL = U['x3'] * U['Hk'] / (L['m5'] * L['K'] * L['Om'] ** 2), L['x3'] * L['Hk'] / (U['m5'] * U['K'] * U['Om'] ** 2); ki, kiU = 1 / (D * U['m5'] * U['K'] * U['Hk'] ** 2), 1 / (d * L['m5'] * L['K'] * L['Hk'] ** 2); best = (99., ''); C3 = 4 * t2 * tau ** 3 * (u['Sa'] * t2 * (2 * th ** 4 + 3 * th ** 2 + 1) + u['Sb'] * (th ** 4 + 3 * th ** 2 + 2)); S2 = 12 * u['mu5'] * (th ** 5 * u['Sa'] + u['Sb']); S10 = 12 * (t2 * W * u['Mx'] * u['Ke'] + t2 * th ** 2 * u['Sc'] + u['Sd']); INF.clear()
    for k, (g, rg, gL, gU, zL, zU) in enumerate(H8.roots(t1, t2, sg)):
        c, e = comb(a0, ra, b0, rb, g, rg); BuU, BlL = (c + e) / d ** 2, (c - e) / D ** 2; c2, e2 = comb(x0, rx, p0, rp, g, rg); Al, Au = (c2 - e2) * ki, (c2 + e2) * kiU
        if BlL <= 0: return -9., 'root%d bb' % k
        K2, K10, K00U, K00L = S2 * gU ** 2.5, S10 * gU ** 2, 12 * KyU * u['Mx'] * gU ** 2, 12 * KyL * MxL * gL ** 2; L3 = zL * gL * Al - gU * C3; L3U = zU * gU * Au + gU * C3
        if L3 <= 0: return -9., 'root%d a3 %.2g' % (k, L3 / max(zL * gL * c2 * ki, 1e-300))
        KbU, KbL = zU * BuU * fU / gL, zL * BlL * fL / gU
        rhob = root(lambda r: tau ** 3 * K2 / r + KbU * K10 / r ** 2 + KbU * K00U / r ** 3 - L3, False); rhoc = root(lambda r: tau ** 3 * K2 * r ** 2 + KbU * K10 * r + L3U * r ** 3 - KbL * K00L, True)
        eta = W * t2 * 10 ** rhob * 1.02 / (m5L * gL ** 1.5)
        if eta >= .9: return -6., 'root%d eta %.2g' % (k, eta)
        rhoa = math.log10(KbU ** 3 / (k1 ** 9 * t1 * m5L * gL ** 1.5 * (1 - eta))) / 3 if KbU > 0 else -99.; w = rhoc - rhoa; INF[k] = (rhoa, rhoc, rhob, eta)
        if w < best[0]: best = (w, 'root%d Q %.2f' % (k, w))
    return best
