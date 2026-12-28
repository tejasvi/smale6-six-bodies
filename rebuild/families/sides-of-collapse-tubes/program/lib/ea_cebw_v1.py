import sys, os, math; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np
import ea_side_v1 as E, ea_half_v1 as EH, ea_hom_v6 as H6, ea_cebs_v3 as X3, ea_ceb_v1 as C
from ea_side_v1 import ONE, KR, IR, XT
OUT = ('M1', 'M2', 'M3', 'mu5', 'a2', 'be', 'x3', 'A2', 'A3', 'M2P1', 'M3P2', 'Om', 'Hk', 'K', 'd', 'm5', 'An', 'YMh', 'mY', 'P1h'); REG = (130, 126, 131, 134, 3, 41, 96, 97, 98, 159, 160, 298, 290, 192, 137, 355, 476, 485, 486)
HPW = [('K', 'hK'), ('Hk', 'hH'), ('An', 'hA'), ('mY', 'hm'), ('Om', 'hO'), ('m5', 'h6')]; FW = 'tH th tau m y28 p1 Om OmU M1 M2 M3 mu5 a2 be x3 A2 A3 N21 N32 mYU mYL YM H HL x3L w5 w5L rho'.split(); up, dn = X3.up, X3.dn
def okw(N):

    n = N; th, tH, tau, r = n['th'], n['tH'], n['tau'], n['rho']; W, q = 1 + th ** 2, 1 - th ** 4; Md = n['M1'] + n['M2'] * n['a2'] ** 3 + n['M3'] * n['be'] ** 3; Mx = n['M1'] + n['M2'] * n['a2'] + n['M3'] * n['be']; Ky = n['mYU'] + tau * n['YM']; KB = n['y28'] + tau * n['p1']
    X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + (th ** 4 + 3 * th ** 2 + 2); L3 = q ** 2 * (q ** 2 * (28 * n['m']) - tH * KB) - tH * (4 * W ** 2 * (tau ** 3 * Md * X1)); K2 = 12 * n['mu5'] * W ** 5 * (Md * (th ** 5 + 1)); Kb = (th ** 4 + 1) * ((W ** 3 + tH) * n['mYU'] + tH * tau * n['YM']) * n['x3'] * (n['w5'] * n['H']) / (q * n['Om'] ** 2)
    Ke = n['mu5'] + (n['N21'] * n['A2'] + n['N32'] * n['A3']); K10 = 12 * W ** 4 * (tH * W * Mx * Ke + (n['M2'] * n['a2'] * n['A2'] + n['M3'] * n['be'] * n['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * (Ky * Mx); hq = (q ** 2 - tH) * n['mYL'] - tH * tau * n['YM']; KL = q * hq * n['x3L'] * (n['w5L'] * n['HL']) / (W ** 2 * n['OmU'] ** 2)
    for nm, c in (('tH', 0 < tH), ('th', 0 <= th < 1), ('tau', 0 <= tau), ('thc', tH <= th ** 3), ('tauc', tH <= tau ** 2), ('mYL', 0 < n['mYL']), ('Om', 0 < n['Om']), ('hB', tH * KB <= q ** 2 * (28 * n['m'])), ('rho', 0 < r), ('pos', 0 <= n['HL'] and 0 <= n['w5L'] and 0 <= n['x3L']), ('hQ', 0 <= hq), ('hK', 0 <= KL),
                  ('fin', tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 < L3), ('fin1', tau ** 9 * (W * tH ** 2 * r ** 4 + tH * n['mu5'] * W ** 3 * r ** 3) < KL ** 3)):
        if not c: return nm
    return None
def conew(TT):
    A, ef, ee = TT.envs(); pr = H6.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}; assert tuple(nm[n] for n in OUT[:19]) == REG, [nm[n] for n in OUT]
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return None, str(e)[:44]
    U = {n: fl[nm[n]].mag() for n in H6.UP}; Lf, ph = {}, {}
    for n in H6.LO:
        v, ph[n] = EH.best(fl[nm[n]])
        if v <= 0: return None, 'low %s %.2g' % (n, v / max(abs(fl[nm[n]].c0()), 1e-300))
        Lf[n] = v
    w, ab = H6.window2(H6.numbers(U, Lf, (TT.box[4] + TT.box[5]) / ONE))
    if w is None: return None, ab
    if w < .02: return None, 'window %.2f' % w
    g, (A_, B_) = H6.unit(TT.cls, fl); pr = H6.prg(TT.cls, A_, B_); fl = E.frun(A, pr.ins, ef); r, D = E.exact(pr.ins, ee, fl, TT.TS)
    if r is None: return None, 'exact inverse %s' % D
    R = [int(XT.gmagN(IR, r[nm[n]])) for n in OUT]; u = {n: Q(x, ONE) for n, x in zip(OUT, R)}; Hh = {n: EH.hp(KR, IR, r[nm[n]], fl[nm[n]].c0(), EH.cint(ph[n])) for n, _ in HPW}; k = {n: EH.klow(Hh[n]) for n in Hh}
    if min(k.values()) <= 0: return None, 'exact half-plane %s unit 2^%d' % (min(k, key=k.get), g)
    tH = Q(TT.box[4] + TT.box[5], ONE); D0 = up(u['d']); kK, kH, k6 = k['K'], k['Hk'], k['m5']; den = D0 * (k6 * kK * kH ** 2)
    N = dict(tH=tH, th=E.th_of(tH), tau=Q(math.isqrt((tH.numerator << 80) // tH.denominator) + 1, 1 << 40), Om=k['Om'], OmU=up(u['Om']), y28=up(12 * u['An'] / den), p1=up(u['P1h'] / den), m=dn(12 * k['An'] / (28 * (u['K'] * u['Hk'] ** 2) * u['m5'] * D0)), N21=up(u['M2P1'] / D0), N32=up(u['M3P2'] / D0),
             mYU=up(u['mY'] / D0 ** 2), mYL=dn(k['mY'] / D0 ** 2), YM=up(u['YMh'] / D0 ** 2), H=up(u['Hk'] / (kK * D0 ** 2)), HL=dn(kH / (D0 ** 2 * u['K'])), w5=up(D0 ** 2 / k6), w5L=dn(D0 ** 2 / u['m5']), rho=EH.rel(Q(10. ** ((ab[0] + ab[1]) / 2)), True, 20))
    N.update({n: up(u[n] / D0) for n in ('M1', 'M2', 'M3', 'mu5')}); N.update({n: up(u[n]) for n in ('a2', 'be', 'x3', 'A2', 'A3')}); N['x3L'] = dn(1 / N['be'] ** 2); w = okw(N)
    if w: return None, 'exact %s unit 2^%d' % (w, g)
    return dict(kind='C', w=1, d=D, N=N, R=R, H=Hh, kK=kK, kH=kH, kA=k['An'], km=k['mY'], k6=k6, D0=D0, A=A_, B=B_, win=ab[1] - ab[0]), None
def lean_pw(d): return 'PxW', '{ d := %s,\n    N := { %s },\n    R := [%s],\n    %s,\n    kK := %s, kH := %s, kA := %s, km := %s, k6 := %s, D0 := %s, A := %s, B := %s }' % (X3.dd(d['d']), ', '.join('%s := %s' % (n, X3.qq(d['N'][n])) for n in FW), ', '.join(map(str, d['R'])), ', '.join('%s := %s' % (h, X3.hh(d['H'][n])) for n, h in HPW), *(X3.qq(d[n]) for n in ('kK', 'kH', 'kA', 'km', 'k6', 'D0')), d['A'], d['B'])
def weights(TT, why):

    A, ef, _ = TT.envs(); pr = H6.prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return C.weights(TT, why)
    w = np.zeros(3); f = why.split(); ns = [f[1]] if f[0] == 'low' else ['Hk', 'An', 'mY', 'P1h', 'YMh']
    for n in ns: g = fl[nm[n]]; c = np.abs(g.c[0]); w += np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)]) / max(1e-300, abs(g.c0()))
    return list(w)
