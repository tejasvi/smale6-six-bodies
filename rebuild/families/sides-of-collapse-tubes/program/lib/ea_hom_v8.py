import sys, os, math, cmath; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_hom_v6 as H6, ea_side_v1 as E, ea_half_v1 as EH
from ea_side_v1 import ONE
from p_prog_v1 import R, SG
def build(cls, A=1, B=1):
    T_ = H6.build(cls, A, B); nm = {x: i for i, x in T_.names.items()}; r = lambda x: R(T_, nm[x]); N = T_.nm; g2, g3 = N('a2c', r('a23') * r('sa2')), N('a3c', -(r('be3') * r('sa3'))); M1, M2, M3 = r('M1'), r('M2'), r('M3'); Ie, Ie3 = r('Ieps'), r('Ieps3')
    p2, p3 = N('Ma2c', M2 * g2), N('Ma3c', M3 * g3); N('Sa', M1 + p2 + p3); N('Sb', M1 * 1j + p2 * Ie + p3 * Ie3); q2, q3 = N('Mas2', M2 * r('a2') * r('sa2')), N('Mas3', -(M3 * r('be') * r('sa3'))); N('Mx', M1 + q2 + q3); c2, c3 = N('Mc2', q2 * r('A2')), N('Mc3', q3 * r('A3')); N('Sc', c2 + c3); N('Sd', c2 * Ie + c3 * Ie3); N('Ke', r('mu5') + r('M2P1') * r('A2') + r('M3P2') * r('A3'))
    N('MMh', M1 * M2 + M1 * M3 + M2 * M3); N('E0h', M1 * M2 * r('D1') + M1 * M3 * r('D2') + M2 * M3 * r('D3') + r('mu5') * (M1 + M2 * (r('a2') * r('ep')) + M3 * (r('be') * r('ph')))); return T_
PRG = {}
def prg(cls, A=1, B=1):
    if (cls, A, B) not in PRG:
        if len(PRG) > 200: PRG.clear()
        PRG[cls, A, B] = build(cls, A, B)
    return PRG[cls, A, B]
OM = [1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3)]
UPX = ('mu5', 'x3', 'be', 'Om', 'Hk', 'K', 'd', 'm5', 'Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke', 'mY', 'YMh'); LOX = ('Hk', 'K', 'Om', 'm5')
def disc(f): c = f.c0(); return c, float(np.abs(f.c[0][1:]).sum() + 1.4143 * f.r)
def roots(t1, t2, sg):

    th = np.linspace(max(t1, 0) ** (1 / 3), t2 ** (1 / 3), 9); o = []
    for z in OM:
        q = th ** 2; G = (1 + q) * (q + z); A = np.sqrt(G.astype(complex)); A = np.where((A * np.conj(A[4])).real < 0, -A, A)
        aG, aZ = np.abs(G), np.abs(q * q - z)
        for s in (1, -1): g = s * G * A - sg * th ** 3; c = g[4]; o.append((complex(c), float(np.abs(g - c).max()) * 1.05 + 1e-12, float(aG.min()) * .9999, float(aG.max()) * 1.0001, float(aZ.min()) * .9999, float(aZ.max()) * 1.0001))
    return o
def rootwin(TT, neg, fl=None):
    A, ef, ee = TT.envs(); pr = prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    if fl is None:
        try: fl = E.frun(A, pr.ins, ef)
        except AssertionError as e: return -9., str(e)[:44]
    U, L = {}, {}
    for n in UPX:
        c, e = disc(fl[nm[n]]); U[n] = abs(c) + e; L[n] = abs(c) - e
        if n in LOX and L[n] <= 0: return -9., 'low %s %.2g' % (n, L[n] / max(abs(c), 1e-300))
    t1, t2 = max((TT.box[4] - TT.box[5]) / ONE, 0.), (TT.box[4] + TT.box[5]) / ONE; sg = SG[TT.cls][4]; th = t2 ** (1 / 3) * 1.0000001; tau = math.sqrt(t2) * 1.0000001; W, q = 1 + th ** 2, 1 - th ** 4; D = U['d']; sig = sg * (-1 if neg else 1); h1, h2 = t1 ** 1.5, t2 ** 1.5; hc, hr = (h1 + h2) / 2, (h2 - h1) / 2 * 1.0001
    if q <= 0: return -9., 't large'
    (a0, ra), (b0, rb), (x0, rx), (p0, rp) = disc(fl[nm['mY']]), disc(fl[nm['YMh']]), disc(fl[nm['An']]), disc(fl[nm['P1h']]); x0, rx = 12 * x0, 12 * rx
    def comb(a, ra, b, rb, g, rg): c = a * g - sig * hc * b; e = ra * (abs(g) + rg) + abs(a) * rg + hr * abs(b) + (hc + hr) * rb; return abs(c), e
    kU, kL = U['Hk'] / (L['m5'] * L['K']), L['Hk'] / (U['m5'] * U['K']); fU, fL = U['x3'] * kU / L['Om'] ** 2, kL / U['be'] ** 2 / U['Om'] ** 2; ki = 1 / (D * U['m5'] * U['K'] * U['Hk'] ** 2)
    m5, Sa, Sb, Mx, Sc, Sd, Ke = (U[n] / D for n in ('mu5', 'Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke')); k1, k2 = math.sqrt(t1), math.sqrt(t2) * 1.0000001; kc, kr = (k1 + k2) / 2, (k2 - k1) / 2 * 1.0001; sn = -1 if neg else 1; Ky = (abs(a0 + sn * kc * b0) + ra + kr * abs(b0) + k2 * rb) / D ** 2; S2 = 12 * m5 * (th ** 5 * Sa + Sb); S10 = 12 * (t2 * W * Mx * Ke + t2 * th ** 2 * Sc + Sd); S00 = 12 * Ky * Mx; C3 = 4 * t2 * tau ** 3 * (Sa * t2 * (2 * th ** 4 + 3 * th ** 2 + 1) + Sb * (th ** 4 + 3 * th ** 2 + 2)); best = (99., '')
    for k, (g, rg, gL, gU, zL, zU) in enumerate(roots(t1, t2, sg)):
        c, e = comb(a0, ra, b0, rb, g, rg); Bl, Bu = (c - e) / D ** 2, (c + e) / D ** 2; c2, e2 = comb(x0, rx, p0, rp, g, rg); Al = (c2 - e2) * ki
        if Bl <= 0: return -9., 'root%d bb %.2g' % (k, (c - e) / max(c, 1e-300))
        K2, K10, K00 = S2 * gU ** 2.5, S10 * gU ** 2, S00 * gU ** 2; L3 = zL * gL * Al - gU * C3
        if L3 <= 0: return -9., 'root%d a3 %.2g' % (k, L3 / max(c2 * ki, 1e-300))
        Kb = zU * Bu * fU / gL; KL = zL * Bl * fL / gU; f = lambda r: tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 - L3; gg = lambda r: tau ** 9 * (W * t2 ** 2 * r ** 4 + t2 * m5 * gU ** 1.5 * r ** 3) - KL ** 3
        def root(h, inc):
            lo, hi = -80., 80.
            for _ in range(70):
                m = (lo + hi) / 2
                if (h(10 ** m) > 0) == inc: hi = m
                else: lo = m
            return lo if inc else hi
        w = root(gg, True) - root(f, False)
        if w < best[0]: best = (w, 'root%d window %.2f' % (k, w))
    return best
def weights(TT, why):

    A, ef, _ = TT.envs(); pr = prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return H6.__dict__.get('w0') or [1., 1., 1.]
    w = np.zeros(3); f = why.split(); ns = [f[1]] if f[0] == 'low' else ['mY', 'YMh'] if 'bb' in why else ['An', 'P1h'] if 'a3' in why else ['mY', 'YMh', 'An', 'Hk', 'm5']
    for n in ns:
        g = fl[nm[n]]; c = np.abs(g.c[0]); s = abs(g.c0()); h3 = ((TT.box[4] + TT.box[5]) / ONE) ** 1.5
        if n == 'YMh': s = max(s, abs(fl[nm['mY']].c0()) / max(h3, 1e-9))
        if n == 'mY': s = max(s, abs(fl[nm['YMh']].c0()) * h3)
        if n == 'P1h': s = max(s, 12 * abs(fl[nm['An']].c0()) / max(h3, 1e-9))
        if n == 'An': s = max(s, abs(fl[nm['P1h']].c0()) * h3 / 12)
        w += np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)]) / max(1e-300, s)
    return list(w)
if __name__ == '__main__':
    T_ = build('mix1'); nm = {x: i for i, x in T_.names.items()}; print(len(T_.ins), {x: nm[x] for x in ('Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke', 'mY', 'YMh', 'An', 'P1h', 'sM', 'MMh', 'E0h')})
