import sys, os, math; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np
import ea_hom_v4 as H4, ea_side_v1 as E, ea_half_v1 as EH, ea_cebs_v3 as X3
from ea_side_v1 import ONE, KR, IR, XT
from p_prog_v1 import R
up = lambda x: EH.rel(x, True, 26); dn = lambda x: EH.rel(x, False, 26); REG = dict(m5w=142, E0w=162, sMw=144, MMw=149)
def build(cls, A=1, B=1):
    T_ = H4.build(cls, A, B); n = T_.n2; T_.ins = T_.ins[:n]; T_.names = {i: x for i, x in T_.names.items() if i < n}; T_.order = [x for x in T_.order if x in set(T_.names.values())]; T_.memo = {k: i for k, i in T_.memo.items() if i < n}; nm = {x: i for i, x in T_.names.items()}; r = lambda x: R(T_, nm[x]); N = T_.nm
    M1, M2, M3, mu5, d, D1, D2, D3, a2, be, ep, ph = (r(x) for x in ('M1', 'M2', 'M3', 'mu5', 'd', 'D1', 'D2', 'D3', 'a2', 'be', 'ep', 'ph'))
    iD = N('iD', T_.inv(d)); w1, w2, w3, w5 = N('Mw1', M1 * iD), N('Mw2', M2 * iD), N('Mw3', M3 * iD), N('m5w', mu5 * iD); N('sMw', w1 + w2 + w3); N('MMw', w1 * w2 + w1 * w3 + w2 * w3); N('E0w', w1 * w2 * D1 + w1 * w3 * D2 + w2 * w3 * D3 + w5 * (w1 + w2 * (a2 * ep) + w3 * (be * ph))); return T_
PRG = {}
def prg(cls, A=1, B=1):
    if (cls, A, B) not in PRG:
        if len(PRG) > 200: PRG.clear()
        PRG[cls, A, B] = build(cls, A, B)
    return PRG[cls, A, B]
def fsizes(TT):

    c = TT.__dict__.get('_S')
    if c is not None and c[0] == (tuple(TT.box), id(TT.cen)): return c[1]
    TT._S = ((tuple(TT.box), id(TT.cen)), None); pr = prg(TT.cls); A, ef, ee = TT.envs(); t1, t2 = (TT.box[4] - TT.box[5]) / ONE, (TT.box[4] + TT.box[5]) / ONE; z = None
    if t1 <= 0: z = 't from 0'
    else:
        try: fl = E.frun(A, pr.ins, ef)
        except AssertionError as e: z = str(e)[:44]
    if z is None:
        ls, ps = EH.best(fl[REG['sMw']]); lm, pm = EH.best(fl[REG['MMw']]); h1 = math.sqrt(t1); u0, u1, u2 = (fl[REG[n]].mag() for n in ('m5w', 'E0w', 'sMw')); Bq = u0 / h1
        z = dict(Sl=ls - Bq, Su=u2 + Bq, E=u1, Bq=Bq, B3=u0 / h1 ** 3, sg=lm - Bq * u2, th1=t1 ** (1 / 3), th2=t2 ** (1 / 3), ls=ls, fl=fl, ps=ps, pm=pm)
    TT._S = (TT._S[0], z); return z
def light5(z, T0=1e4):
    k = ((1 + 1 / T0) / (T0 * z['Sl']) ** 2) ** (1 / 3); return (2 / 3 * (1 + z['th2'] ** 2) / z['th1'] * z['Bq'] + z['E'] * k) / (z['Sl'] * (1 - z['th2'] ** 2 / 3))
CG = np.logspace(-9, 6, 121)
def sizes(z):

    if z['sg'] <= 0: return 9e99, 0, 0, 0
    b = (9e99, 0, 0, 0); W = 1 + z['th2'] ** 2
    for T0 in np.logspace(-3, 6, 73):
        if light5(z, T0) >= .98: continue
        be = (W * (T0 * z['Su']) ** 4 + z['B3'] * W ** 3 * (T0 * z['Su']) ** 3) ** (1 / 3) * 1.001; ok = W * (CG * z['Su']) ** 4 * be + z['B3'] * W ** 3 * (CG * z['Su']) ** 3 < .999
        r = np.where(ok, (1 + CG * be) * z['Su'] * (z['E'] + z['th2'] ** 2 * be / (CG * z['Sl'])) ** 3 / z['sg'] ** 3, 9e99); i = int(np.argmin(r))
        if r[i] < b[0]: b = (float(r[i]), float(T0), float(CG[i]), float(be))
    return b
def fmargin(TT, mode):
    z = fsizes(TT)
    if isinstance(z, str): return 9e99, z
    if z['Sl'] <= 0: return 9e98 if z['ls'] <= 0 else 1e3, 'low sM %.2g' % (z['ls'] / max(z['Bq'], 1e-300))
    r = light5(z) if mode == 'H' else sizes(z)[0]; return r, 'sizes %.2g' % r
def root3(x, up_):
    k = 40; n = (x.numerator << 3 * k) // x.denominator; r = int(round(float(x) ** (1 / 3) * 2 ** k)) if n else 0
    while r ** 3 > n: r -= 1
    while (r + 1) ** 3 <= n: r += 1
    return Q(r + (2 if up_ else 0), 1 << k)
def okl(N, T0, k0): return N['Sl'] > 0 and N['E'] >= 0 and N['th1'] > 0 and N['th2'] >= 0 and k0 >= 0 and 1 + 1 / T0 <= k0 ** 3 * (T0 * N['Sl']) ** 2 and Q(2, 3) * ((1 + N['th2'] ** 2) / N['th1']) * N['Bq'] + N['E'] * k0 < N['Sl'] * (1 - N['th2'] ** 2 / 3)
def oks(N, T0, k0, b0, c0):
    W = 1 + N['th2'] ** 2; return T0 > 0 and okl(N, T0, k0) and N['Su'] >= 0 and N['sg'] >= 0 and b0 > 0 and c0 > 0 and W * (T0 * N['Su']) ** 4 + N['B3'] * W ** 3 * (T0 * N['Su']) ** 3 < b0 ** 3 and W * (c0 * N['Su']) ** 4 * b0 + N['B3'] * W ** 3 * (c0 * N['Su']) ** 3 < 1 and (1 + c0 * b0) * N['Su'] * (N['E'] + N['th2'] ** 2 * b0 / (c0 * N['Sl'])) ** 3 <= N['sg'] ** 3
def piece(TT, mode):
    m, why = fmargin(TT, mode)
    if m >= .98: return None, why
    z = fsizes(TT); pr = prg(TT.cls); A, ef, ee = TT.envs(); r, D = E.exact(pr.ins, ee, z['fl'], TT.TS)
    if r is None: return None, 'exact inverse %s' % D
    fl = z['fl']; Rd = [int(XT.gmagN(IR, r[REG[n]])) for n in ('m5w', 'E0w', 'sMw')]; u = [Q(x, ONE) for x in Rd]; hS = EH.hp(KR, IR, r[REG['sMw']], fl[REG['sMw']].c0(), EH.cint(z['ps'])); kS = EH.klow(hS); t1, t2 = Q(TT.box[4] - TT.box[5], ONE), Q(TT.box[4] + TT.box[5], ONE)
    h1 = Q(math.isqrt((t1.numerator << 80) // t1.denominator), 1 << 40); Bq = up(u[0] / h1); N = dict(h1=h1, th1=root3(t1, 0), th2=root3(t2, 1), Bq=Bq, B3=up(u[0] / h1 ** 3), Su=up(u[2] + Bq), E=up(u[1]), sg=Q(0)); hM, kM = hS, Q(1)
    if kS <= Bq: return None, 'exact sM'
    N['Sl'] = dn(kS - Bq); assert t2 <= N['th2'] ** 3 and N['th1'] ** 3 <= t1 and h1 ** 2 <= t1
    kk = lambda T0: up(Q(((1 + 1 / float(T0)) / (float(T0) * float(N['Sl'])) ** 2) ** (1 / 3) * (1 + 1e-7)))
    if mode == 'H':
        k0 = kk(10 ** 4)
        if not okl(N, Q(10 ** 4), k0): return None, 'exact light'
        num = dict(k0=k0)
    else:
        hM = EH.hp(KR, IR, r[REG['MMw']], fl[REG['MMw']].c0(), EH.cint(z['pm'])); kM = EH.klow(hM)
        if kM <= Bq * u[2]: return None, 'exact MM'
        N['sg'] = dn(kM - Bq * u[2]); zz = {n: float(N[n]) for n in ('Sl', 'Su', 'E', 'Bq', 'B3', 'sg', 'th1', 'th2')}; b = sizes(zz)
        if b[0] >= .999: return None, 'exact sizes %.3f' % b[0]
        T0, c0 = up(Q(b[1])), dn(Q(b[2])); W = 1 + zz['th2'] ** 2; b0 = up(Q((W * (float(T0) * zz['Su']) ** 4 + zz['B3'] * W ** 3 * (float(T0) * zz['Su']) ** 3) ** (1 / 3) * (1 + 1e-6))); k0 = kk(T0)
        if not oks(N, T0, k0, b0, c0): return None, 'exact five'
        num = dict(T0=T0, k0=k0, b0=b0, c0=c0)
    return dict(kind='C', z=mode, d=D, R=Rd, hS=hS, hM=hM, kS=kS, kM=kM, N=N, num=num, win=float(-math.log10(max(m, 1e-9)))), None
def lean_pz(d): return 'PzS', '{ d := %s,\n    R := [%s], hS := %s, hM := %s, kS := %s, kM := %s,\n    %s, A := 1, B := 1 }' % (X3.dd(d['d']), ', '.join(map(str, d['R'])), X3.hh(d['hS']), X3.hh(d['hM']), X3.qq(d['kS']), X3.qq(d['kM']), ', '.join('%s := %s' % (n, X3.qq(d['N'][n])) for n in ('h1', 'Sl', 'Su', 'E', 'Bq', 'B3', 'sg', 'th1', 'th2')))
def weights(TT):

    z = fsizes(TT)
    if isinstance(z, str): return [0., 0., 1.] if z.startswith('t from') else None
    A = TT.envs()[0]; w = np.zeros(3)
    for n, f in (('m5w', 2. / z['th1'] / math.sqrt(max((TT.box[4] - TT.box[5]) / ONE, 1e-30))), ('sMw', 1.)): g = z['fl'][REG[n]]; c = np.abs(g.c[0]); w += f * np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)])
    return list(w)
if __name__ == '__main__':
    T_ = build('mix1'); print('instructions', len(T_.ins), 'n0', T_.n0, 'n1', T_.n1, {x: i for i, x in T_.names.items() if i >= 120})
