import sys, os, math, cmath; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_hom_v8 as H8, ea_side_v1 as E
from ea_side_v1 import ONE
from p_prog_v1 import SG
def conj(f): return type(f)(f.A, np.conj(f.c), f.r) if hasattr(f, 'A') else _cj(f)
def _cj(f):
    import copy; g = copy.copy(f); g.c = np.conj(f.c); return g
def sector(f):

    c = f.c[0]; z = complex(c[0]); a = abs(z)
    if a == 0: return 0., 4.
    w = c[1:] * (z.conjugate() / a); r = 1.4143 * float(f.r); re, im = a - float(np.abs(w.real).sum()) - r, float(np.abs(w.imag).sum()) + r
    return cmath.phase(z), (math.atan(im / re) if re > 0 else 4.)
LAST = {}
def phwin(TT, neg, fl=None, split=False):
    A, ef, ee = TT.envs(); pr = H8.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    if fl is None:
        try: fl = E.frun(A, pr.ins, ef)
        except AssertionError as e: return -9., str(e)[:44]
    U, L = {}, {}
    for n in H8.UPX:
        c, e = H8.disc(fl[nm[n]]); U[n] = abs(c) + e; L[n] = abs(c) - e
        if n in H8.LOX and L[n] <= 0: return -9., 'low %s %.2g' % (n, L[n] / max(abs(c), 1e-300))
    if L['mu5'] <= 0 or L['d'] <= 0 or L['mY'] <= 0: return -9., 'low %s' % [n for n in ('mu5', 'd', 'mY') if L[n] <= 0][0]
    t1, t2 = max((TT.box[4] - TT.box[5]) / ONE, 0.), (TT.box[4] + TT.box[5]) / ONE; sg = SG[TT.cls][4]; th = t2 ** (1 / 3) * 1.0000001; tau = math.sqrt(t2) * 1.0000001; W, q = 1 + th ** 2, 1 - th ** 4; D = U['d']; sig = sg * (-1 if neg else 1); h1, h2 = t1 ** 1.5, t2 ** 1.5; hc, hr = (h1 + h2) / 2, (h2 - h1) / 2 * 1.0001
    if q <= 0: return -9., 't large'
    R = {n: fl[nm[n]] for n in ('x3', 'Hk', 'mY', 'm5', 'K', 'Om', 'd', 'mu5', 'YMh')}
    F = R['x3'] * R['Hk'] * R['mY'] * conj(R['m5'] * R['K'] * R['Om'] * R['Om']); M2 = R['d'] * R['mu5'] * R['mu5']; (aF, sF), (aM, sM) = sector(F), sector(M2); base, dl = 3 * aF - 2 * aM, 3 * sF + 2 * sM
    (a0, ra), (b0, rb), (x0, rx), (p0, rp) = H8.disc(R['mY']), H8.disc(R['YMh']), H8.disc(fl[nm['An']]), H8.disc(fl[nm['P1h']]); x0, rx = 12 * x0, 12 * rx
    def comb(a, ra, b, rb, g, rg): c = a * g - sig * hc * b; e = ra * (abs(g) + rg) + abs(a) * rg + hr * abs(b) + (hc + hr) * rb; return abs(c), e
    kU = U['Hk'] / (L['m5'] * L['K']); fU = U['x3'] * kU / L['Om'] ** 2; ki = 1 / (D * U['m5'] * U['K'] * U['Hk'] ** 2)
    m5, Sa, Sb, Mx, Sc, Sd, Ke = (U[n] / D for n in ('mu5', 'Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke')); k1, k2 = math.sqrt(t1), math.sqrt(t2) * 1.0000001; kc, kr = (k1 + k2) / 2, (k2 - k1) / 2 * 1.0001; sn = -1 if neg else 1; Ky = (abs(a0 + sn * kc * b0) + ra + kr * abs(b0) + k2 * rb) / D ** 2; S2 = 12 * m5 * (th ** 5 * Sa + Sb); S10 = 12 * (t2 * W * Mx * Ke + t2 * th ** 2 * Sc + Sd); S00 = 12 * Ky * Mx; C3 = 4 * t2 * tau ** 3 * (Sa * t2 * (2 * th ** 4 + 3 * th ** 2 + 1) + Sb * (th ** 4 + 3 * th ** 2 + 2)); best = (99., '')
    ths = np.linspace(t1 ** (1 / 3), t2 ** (1 / 3), 9); LAST.clear(); LAST.update(sF=sF, sM=sM); k = 0
    for ze in H8.OM:
        qq = ths ** 2; G = (1 + qq) * (qq + ze); Ax = np.sqrt(G.astype(complex)); Ax = np.where((Ax * np.conj(Ax[4])).real < 0, -Ax, Ax)
        for s in (1, -1):
            GA = s * G * Ax; g = GA - sg * ths ** 3; z4 = qq * qq - ze; gc = complex(g[4]); rg = float(np.abs(g - gc).max()) * 1.05 + 1e-12; gL, gU, zL, zU = float(np.abs(G).min()) * .9999, float(np.abs(G).max()) * 1.0001, float(np.abs(z4).min()) * .9999, float(np.abs(z4).max()) * 1.0001
            c, e = comb(a0, ra, b0, rb, gc, rg); Bu = (c + e) / D ** 2; c2, e2 = comb(x0, rx, p0, rp, gc, rg); Al = (c2 - e2) * ki
            K2, K10, K00 = S2 * gU ** 2.5, S10 * gU ** 2, S00 * gU ** 2; L3 = zL * gL * Al - gU * C3
            if L3 <= 0: return -9., 'root%d a3 %.2g' % (k, L3 / max(c2 * ki, 1e-300))
            Kb = zU * Bu * fU / gL; f = lambda r: tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 - L3; lo, hi = -60., 60.
            for _ in range(60):
                m = (lo + hi) / 2
                if f(10 ** m) > 0: lo = m
                else: hi = m
            rho = 10 ** hi * 1.02; eta = math.sqrt(U['d'] / L['d']) * W * t2 * rho / (L['mu5'] / D * gL ** 1.5)
            rot = z4 * g * np.conj(GA); an = np.angle(rot * np.conj(rot[4])); aR, sR = cmath.phase(complex(rot[4])), float(np.abs(an).max()) * 1.1 + 1e-9
            ec = -sig * hc * b0 / (a0 * gc); er = (hr * abs(b0) + (hc + hr) * rb) / (max(abs(a0) - ra, 1e-300) * max(abs(gc) - rg, 1e-300)) + abs(ec) * (ra / max(abs(a0) - ra, 1e-300) + rg / max(abs(gc) - rg, 1e-300)); E_ = 1 + ec
            if abs(E_) <= er: return -9., 'root%d E' % k
            aE, sE = cmath.phase(E_), math.asin(er / abs(E_)); psi = base + 3 * (aR + aE) + (0. if sn > 0 else math.pi) + math.pi; psi = abs(math.remainder(psi, 2 * math.pi)); D_ = dl + 3 * (sR + sE)
            if eta >= .9: return -5. - min(math.log10(eta), 3.), 'root%d eta %.2g' % (k, eta)
            w = psi - D_ - math.asin(eta); LAST[k] = (psi, dl, 3 * sR, 3 * sE, eta)
            if w < best[0]: best = (w, 'root%d phase %.3f - %.3f - %.3f' % (k, psi, D_, eta))
            k += 1
    return best
