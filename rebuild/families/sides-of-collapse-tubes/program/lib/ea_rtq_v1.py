import sys, os, math; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import ea_half_v1 as EH, ea_rtp_v1 as RP
from ea_rtx_v1 import add, sub, mul, drl, dsg, sq, lo, hi, okl, okh, up, dn, comm, TTd, rxk, q_
def commQ(X):
    if 'cq' in X: return X['cq']
    X['cq'] = None; c = comm(X); D, T = X['D'], X['T']
    if c is None or c['XL'] <= 0 or T[0] <= 0 or T[2] <= 0: return None
    y = dict(MxL=dn(lo(D[9]) / c['D0']), m5L=dn(lo(D[6]) / c['D0']), dL=lo(D[0]))
    if min(y.values()) <= 0: return None
    m = EH.rel(Q(math.sqrt(float(c['D0'] / y['dL']))) * Q(1000001, 1000000), True, 24); y['mu'] = m; y['aL'] = [dn(sq(X['R'][k][4], False)) for k in range(3)]
    if m ** 2 * y['dL'] < c['D0'] or min(y['aL']) <= 0: return None
    X['cq'] = y; return y
def rt(h, inc, a=-70., b=70.):
    for _ in range(64):
        m = (a + b) / 2
        if (h(10. ** m) > 0) == inc: b = m
        else: a = m
    return a if inc else b
def sideQ(X, neg):
    c = comm(X); y = commQ(X)
    if c is None or y is None: return None, 'low Q'
    D, T, D0 = X['D'], X['T'], c['D0']; tt = TTd(X, neg); yk = add(D[13], mul(dsg(neg, drl(T[2], T[3])), D[14])); Ky, KyL = up(hi(yk) / D0 ** 2), dn(lo(yk) / D0 ** 2)
    if KyL <= 0 or not okh(yk, Ky * D0 ** 2) or not okl(yk, KyL * D0 ** 2): return None, 'low Ky'
    den, deL = D0 * (c['mU'] * (c['KU'] * c['HU'] ** 2)), D0 * (c['mL'] * (c['KL'] * c['HL'] ** 2)); x12 = mul((Q(12), Q(0), Q(0)), D[15]); b2, a2 = mul(tt, D[14]), mul(tt, D[16]); rows, r2, w0 = [], [], 99.; t1, tH, h1, tau, th, W = T[0], T[1], T[2], T[3], T[6], 1 + T[5]
    for k in range(3):
        gL, gU, aU, zL, zU = X['R'][k][4:]; aL = y['aL'][k]
        for s in (0, 1):
            n = 2 * k + s; g = X['G'][k][s]; B, A = sub(mul(D[13], g), b2), sub(mul(x12, g), a2); l, h, m, M = lo(B), hi(B), lo(A), hi(A)
            if l <= 0 or m <= 0: return None, 'exact Q bb root%d' % n
            Bl, Bu, Al, Au = dn(l / D0 ** 2), up(h / D0 ** 2), dn(m / den), up(M / deL); f, _, L3, KL, z = rxk(c, X, neg, k, Ky, Bl, Bu, Al)
            if L3 <= 0 or KL <= 0: return None, 'exact Q L3 root%d' % n
            r = EH.rel(Q(10. ** (RP.rhob(z, L3) + .01)), True, 20)
            if not f(r) < 0: return None, 'exact Q rho root%d' % n
            C3 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) * c['Sa'] + (th ** 4 + 3 * th ** 2 + 2) * c['Sb']; L3U = zU * gU * Au + tH * (4 * gU * (tau ** 3 * C3)); K0L = 12 * gL ** 2 * (KyL * y['MxL']); Kb = zU * Bu * c['fU'] / gL; m5a = y['m5L'] * aL ** 3; k2 = up(W * tH * r * y['mu'] / m5a)
            if k2 >= Q(19, 20): return None, 'exact Q eta root%d' % n
            cU = tau ** 3 * z[0]; I = lambda x: cU * x ** 2 + z[1] * x + L3U * x ** 3 - KL * K0L; cf = [float(v) for v in (cU, z[1], L3U, KL * K0L)]; hiR = rt(lambda x: cf[0] * x * x + cf[1] * x + cf[2] * x ** 3 - cf[3], True); base = Kb ** 3 * y['mu'] ** 4 / (h1 ** 9 * t1 * m5a); loR = math.log10(float(base) / (.98 * (1 - float(k2)))) / 3
            if hiR - loR < .004: return None, 'exact Q window %.3f root%d' % (hiR - loR, n)
            rc = EH.rel(Q(10. ** ((hiR + loR) / 2)), True, 20); k1 = up(base / rc ** 3)
            if not (I(rc) < 0 and k1 + k2 < 1): return None, 'exact Q root%d' % n
            assert okl(B, Bl * D0 ** 2) and okh(B, Bu * D0 ** 2) and okl(A, Al * den) and okh(A, Au * deL); rows.append((Bl, Bu, Al, r)); r2.append((Au, rc, k1, k2)); w0 = min(w0, hiR - loR)
    return dict(Ky=Ky, KyL=KyL, rows=rows, rq=r2, win=w0), None
def lean_nq(X, SQ):
    c = X['cm']; z = [(Q(0),) * 4] * 6; return '{ %s,\n    Ky0 := %s, Ky1 := %s,\n    r := [%s] }' % (', '.join('%s := %s' % (n, q_(c[n])) for n in ('D0', 'HL', 'HU', 'KL', 'KU', 'mL', 'mU', 'OL', 'OU', 'XL', 'XU', 'fL', 'fU', 'm5', 'Sa', 'Sb', 'Mx', 'Ke', 'Sc', 'Sd')), *(q_(SQ[n]['Ky']) if n in SQ else '0' for n in (0, 1)), ', '.join('(%s)' % ', '.join(q_(x) for x in r) for n in (0, 1) for r in (SQ[n]['rows'] if n in SQ else z)))
def lean_nz(X, SQ):
    y = X['cq']; z = [(Q(0),) * 4] * 6; return '{ KyL0 := %s, KyL1 := %s, MxL := %s, m5L := %s, dL := %s, mu := %s, a0 := %s, a1 := %s, a2 := %s,\n    r := [%s] }' % (*(q_(SQ[n]['KyL']) if n in SQ else '0' for n in (0, 1)), *(q_(v) for v in (y['MxL'], y['m5L'], y['dL'], y['mu'], *y['aL'])), ', '.join('(%s)' % ', '.join(q_(x) for x in r) for n in (0, 1) for r in (SQ[n]['rq'] if n in SQ else z)))
