import sys, os, math, cmath; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import numpy as np
import ea_hom_v8 as H8, ea_hom_v6 as H6, ea_side_v1 as E, ea_half_v1 as EH, ea_cebs_v3 as X3
from ea_side_v1 import ONE, KR, IR, XT
from p_prog_v1 import SG
REG = (137, 290, 192, 355, 298, 96, 134, 515, 520, 525, 528, 531, 533, 486, 485, 476, 511, 478, 535, 545); NMS = ('d', 'Hk', 'K', 'm5', 'Om', 'x3', 'mu5', 'Sa', 'Sb', 'Mx', 'Sc', 'Sd', 'Ke', 'mY', 'YMh', 'An', 'P1h', 'sM', 'MMh', 'E0h')
up = lambda x: EH.rel(x, True, 30); dn = lambda x: EH.rel(x, False, 30); S3 = Q(7800463371553962, 9007199254740992); E3 = Q(1, 1 << 52); ZE = ((Q(1), Q(0), Q(0)), (Q(-1, 2), S3, E3), (Q(-1, 2), -S3, E3)); SGN = {'mix1': False, 'mix2': True, 'mix3': True}

add = lambda a, b: (a[0] + b[0], a[1] + b[1], a[2] + b[2]); sub = lambda a, b: (a[0] - b[0], a[1] - b[1], a[2] + b[2])
mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0], (abs(a[0]) + abs(a[1])) * b[2] + (abs(b[0]) + abs(b[1])) * a[2] + a[2] * b[2])
drl = lambda l, u: ((l + u) / 2, Q(0), (u - l) / 2); dsg = lambda s, d: (-d[0], -d[1], d[2]) if s else d
def sq(x, up_, k=80):

    if x <= 0: return Q(0)
    n = (x.numerator << 2 * k) // x.denominator; r = math.isqrt(n); return Q(r + (1 if up_ else 0), 1 << k)
def cb(x, up_, k=44):
    n = (x.numerator << 3 * k) // x.denominator; r = int(round(float(x) ** (1 / 3) * 2 ** k)) if n else 0
    while r ** 3 > n: r -= 1
    while (r + 1) ** 3 <= n: r += 1
    return Q(r + (1 if up_ and r ** 3 * x.denominator != x.numerator << 3 * k else 0), 1 << k)
def lo(d):
    v = sq(d[0] ** 2 + d[1] ** 2, False) - d[2]; return dn(v) if v > 0 else Q(0)
def hi(d): return up(sq(d[0] ** 2 + d[1] ** 2, True) + d[2])
okl = lambda d, l: 0 <= l + d[2] and (l + d[2]) ** 2 <= d[0] ** 2 + d[1] ** 2; okh = lambda d, u: d[2] <= u and d[0] ** 2 + d[1] ** 2 <= (u - d[2]) ** 2
TNC = {}
def tn(cls, c2, h2):

    if (cls, c2, h2) in TNC: return TNC[cls, c2, h2]
    if len(TNC) > 4000: TNC.clear()
    t1, t2 = max(Q(c2 - h2, ONE), Q(0)), Q(c2 + h2, ONE); a1, a2 = sq(t1, False, 44), sq(t2, True, 44); q1, q2 = cb(t1 ** 2, False), cb(t2 ** 2, True); th = E.th_of(t2); T = (t1, t2, a1, a2, q1, q2, th); assert a1 ** 2 <= t1 and t2 <= a2 ** 2 and q1 ** 3 <= t1 ** 2 and t2 ** 2 <= q2 ** 3 and t2 <= th ** 3
    qq = drl(q1, q2); T3 = dsg(SGN[cls], drl(t1, t2)); R = []; G = []; ok = True
    for k in range(3):
        g = mul(add((Q(1), Q(0), Q(0)), qq), add(qq, ZE[k])); z = sub(mul(qq, qq), ZE[k]); A = cmath.sqrt(complex(float(g[0]), float(g[1]))); ax, ay = Q(round(A.real * 2 ** 44), 1 << 44), Q(round(A.imag * 2 ** 44), 1 << 44); a0 = dn(sq(ax * ax + ay * ay, False)); dd = abs(ax * ax - ay * ay - g[0]) + abs(2 * (ax * ay) - g[1]) + g[2]
        if a0 <= 0: ok = False; break
        ra = up(dd / a0); gL, gU = lo(g), hi(g); aU = up(sq(gU, True)); zL, zU = lo(z), hi(z); ok = ok and gL > 0 and okl(g, gL) and okh(g, gU) and okl(z, zL) and okh(z, zU) and gU <= aU ** 2 and dd <= ra * a0 and a0 ** 2 <= ax * ax + ay * ay; R.append((ax, ay, ra, a0, gL, gU, aU, zL, zU)); G.append([sub(mul(g, dsg(s, (ax, ay, ra))), T3) for s in (False, True)])
    TNC[cls, c2, h2] = (T, R, G) if ok else None; return TNC[cls, c2, h2]
UN = {}
def unit(cls, fl, top=57., cap=20):
    pr = H8.prg(cls); k = UN.get(cls)
    if k is None: k = UN[cls] = H6.degs(pr)
    m = [math.log2(max(f.mag(), 1e-300)) for f in fl]; g = 1e9
    for t in pr.ins:
        if t[0] == 'mul' and k[t[1]] + k[t[2]] > 0: g = min(g, (top - m[t[1]] - m[t[2]]) / (k[t[1]] + k[t[2]]))
    g = min(cap, math.floor(g)); return (1, 1 << g) if g >= 0 else (1 << -g, 1)
def run(TT):

    A, ef, ee = TT.envs(); pr = H8.prg(TT.cls)
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return str(e)[:44]
    R = tn(TT.cls, TT.box[4], TT.box[5])
    if R is None: return 'roots'
    A_, B_ = unit(TT.cls, fl); pr = H8.prg(TT.cls, A_, B_); fl = E.frun(A, pr.ins, ef); r, dt = E.exact(pr.ins, ee, fl, TT.TS)
    if r is None: return 'exact inverse %s' % dt
    o = []
    for i in REG:
        c = fl[i].c0(); a = abs(c); e = min(64, max(0, 44 - (math.frexp(a)[1] if a > 0 else -20))); re, im = int(round(c.real * 2. ** e)), int(round(c.imag * 2. ** e)); o.append((re, im, e, int(XT.gmagN(IR, XT.gsub(IR, r[i], XT.gcstD(IR, re, im, e))))))
    return dict(d=dt, A=A_, B=B_, o=o, D=[(Q(v[0], 1 << v[2]), Q(v[1], 1 << v[2]), Q(v[3], ONE)) for v in o], T=R[0], R=R[1], G=R[2], cls=TT.cls)
def comm(X):

    if 'cm' in X: return X['cm']
    D = X['D']; c = dict(D0=hi(D[0]), HL=lo(D[1]), HU=hi(D[1]), KL=lo(D[2]), KU=hi(D[2]), mL=lo(D[3]), mU=hi(D[3]), OL=lo(D[4]), OU=hi(D[4]), XL=lo(D[5]), XU=hi(D[5])); X['cm'] = None
    if min(c[n] for n in ('HL', 'KL', 'mL', 'OL')) <= 0: return None
    c.update(fL=dn(c['XL'] * c['HL'] / (c['mU'] * c['KU'] * c['OU'] ** 2)) if c['XL'] > 0 else Q(0), fU=up(c['XU'] * c['HU'] / (c['mL'] * c['KL'] * c['OL'] ** 2)))
    for n, i in (('m5', 6), ('Sa', 7), ('Sb', 8), ('Mx', 9), ('Sc', 10), ('Sd', 11), ('Ke', 12)): c[n] = up(hi(D[i]) / c['D0'])
    X['cm'] = c; return c
def TTd(X, neg): T = X['T']; return dsg(SGN[X['cls']] != neg, drl(T[0] * T[2], T[1] * T[3]))
def rxk(c, X, neg, k, Ky, Bl, Bu, Al):
    T, R = X['T'], X['R'][k]; tH, th, tau, W = T[1], T[6], T[3], 1 + T[5]; gL, gU, aU, zL, zU = R[4:]
    K2 = 12 * c['m5'] * gU ** 2 * aU * (th ** 5 * c['Sa'] + c['Sb']); K10 = 12 * gU ** 2 * (tH * W * c['Mx'] * c['Ke'] + tH * th ** 2 * c['Sc'] + c['Sd']); K00 = 12 * gU ** 2 * (Ky * c['Mx']); Kb = zU * Bu * c['fU'] / gL; KL = zL * Bl * c['fL'] / gU; C3 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) * c['Sa'] + (th ** 4 + 3 * th ** 2 + 2) * c['Sb']; L3 = zL * gL * Al - tH * (4 * gU * (tau ** 3 * C3))
    f = lambda r, q=1: tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 - L3; g = lambda r: tau ** 9 * (W * tH ** 2 * r ** 4 + tH * (c['m5'] * aU ** 3) * r ** 3) - KL ** 3; return f, g, L3, KL, (K2, Kb * K10, Kb * K00, tau, W, tH, c['m5'] * aU ** 3)
def rho(L3, KL, z):

    K2, K1, K0, tau, W, tH, m = map(float, z); L3, KL = float(L3), float(KL); f = lambda r: tau ** 3 * K2 / r + K1 / r ** 2 + K0 / r ** 3 - L3; g = lambda r: tau ** 9 * (W * tH ** 2 * r ** 4 + tH * m * r ** 3) - KL ** 3
    def root(h, inc):
        lo_, hi_ = -60., 60.
        for _ in range(60):
            v = (lo_ + hi_) / 2
            if (h(10. ** v) > 0) == inc: hi_ = v
            else: lo_ = v
        return lo_ if inc else hi_
    a, b = root(f, False), root(g, True); return b - a, (a + b) / 2
def sideA(X, neg):
    c = comm(X)
    if c is None: return None, 'low'
    D = X['D']; T = X['T']; D0 = c['D0']; tt = TTd(X, neg); y = add(D[13], mul(dsg(neg, drl(T[2], T[3])), D[14])); Ky = up(hi(y) / D0 ** 2); rows = []; w0 = 99.; den = D0 * (c['mU'] * (c['KU'] * c['HU'] ** 2)); x12 = mul((Q(12), Q(0), Q(0)), D[15]); b2, a2 = mul(tt, D[14]), mul(tt, D[16])
    if not okh(y, Ky * D0 ** 2): return None, 'Ky'
    for k in range(3):
        for s in (0, 1):
            g = X['G'][k][s]; B, A = sub(mul(D[13], g), b2), sub(mul(x12, g), a2); l, h, m = lo(B), hi(B), lo(A)
            if l <= 0: return None, 'exact bb root%d' % (2 * k + s)
            if m <= 0: return None, 'exact a3 root%d' % (2 * k + s)
            Bl, Bu, Al = dn(l / D0 ** 2), up(h / D0 ** 2), dn(m / den); f, gg, L3, KL, z = rxk(c, X, neg, k, Ky, Bl, Bu, Al)
            if L3 <= 0 or KL <= 0: return None, 'exact L3 root%d' % (2 * k + s)
            w, mid = rho(L3, KL, z)
            if w <= .003: return None, 'exact window %.3f root%d' % (w, 2 * k + s)
            r = EH.rel(Q(10. ** mid), True, 20)
            if not (f(r) < 0 and gg(r) < 0): return None, 'exact cone root%d' % (2 * k + s)
            assert okl(B, Bl * D0 ** 2) and okh(B, Bu * D0 ** 2) and okl(A, Al * den); rows.append((Bl, Bu, Al, r)); w0 = min(w0, w)
    return dict(Ky=Ky, rows=rows, win=w0), None
CG = np.logspace(-14, 14, 561)
def bestc(B0, Sl, Su, E0, Sg, U3, W):
    x = CG * Su; ok = W * x ** 4 * B0 + U3 * x ** 3 < .995; r = np.where(ok, (1 + CG * B0) * Su * (E0 + B0 / (CG * Sl)) ** 3 / Sg ** 3, 9e99); i = int(np.argmin(r)); return float(r[i]), float(CG[i])
def sideC(X, neg):
    c = comm(X)
    if c is None: return None, 'low'
    D, T, R = X['D'], X['T'], X['R']; t1, t2, h1, h2, q1, q2, th = T; dL, dU = lo(D[0]), c['D0']
    if dL <= 0 or t1 <= 0 or h1 <= 0: return None, 'd or t from 0'
    tau = dsg(neg, drl(h1, h2)); S4 = add(mul(tau, D[17]), D[6]); G = add(mul(tau, D[18]), mul(D[6], D[17])); s4l, s4u, sgl, e0, u5 = lo(S4), hi(S4), lo(G), hi(D[19]), hi(D[6]); tt = TTd(X, neg); b2 = mul(tt, D[14]); Bz = [sub(mul(D[13], X['G'][k][s]), b2) for k in range(3) for s in (0, 1)]; Bu = max(map(hi, Bz)); gL, zU, aU = min(r[4] for r in R), max(r[8] for r in R), max(r[6] for r in R)
    if s4l <= 0 or sgl <= 0: return None, 'S4 or Sg'
    B0 = up(zU * Bu * (c['XU'] * c['HU']) / (h1 * gL * dL ** 2 * (c['mL'] * c['KL'] * c['OL'] ** 2))); Sl, Su, Eb, Sg, U3 = dn(t1 * s4l / dU), up(t2 * s4u / dL), up(h2 ** 5 * e0 / dL ** 2), dn(h1 ** 5 * sgl / dU ** 2), up(t2 * u5 * aU ** 3 / dL); r, cc = bestc(*(float(v) for v in (B0, Sl, Su, Eb, Sg, U3)), float((1 + q2) * t2))
    if r >= .999: return None, 'exact small %.2f' % r
    cc = EH.rel(Q(cc), False, 20); ok = (1 + q2) * t2 * (cc * Su) ** 4 * B0 + U3 * (cc * Su) ** 3 < 1 and (1 + cc * B0) * Su * (Eb + B0 / (cc * Sl)) ** 3 <= Sg ** 3 and all(okh(b, Bu) for b in Bz) and okl(S4, s4l) and okh(S4, s4u) and okl(G, sgl) and okl(D[0], dL)
    if not ok: return None, 'exact small'
    return dict(HL=c['HL'], HU=c['HU'], KL=c['KL'], mL=c['mL'], OL=c['OL'], XU=c['XU'], dL=dL, dU=dU, s4l=s4l, s4u=s4u, e0=e0, sgl=sgl, u5=u5, Bu=Bu, gL=gL, zU=zU, aU=aU, B0=B0, Sl=Sl, Su=Su, Eb=Eb, Sg=Sg, U3=U3, c=cc, win=-math.log10(max(r, 1e-9))), None
def smallwin(TT, neg):

    A, ef, ee = TT.envs(); pr = H8.prg(TT.cls)
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return 9e9
    t1, t2 = (TT.box[4] - TT.box[5]) / ONE, (TT.box[4] + TT.box[5]) / ONE
    if t1 <= 0: return 9e9
    D = {n: H8.disc(fl[i]) for n, i in zip(NMS, REG)}; U = {n: abs(c) + e for n, (c, e) in D.items()}; L = {n: abs(c) - e for n, (c, e) in D.items()}
    if min(L[n] for n in ('d', 'Hk', 'K', 'm5', 'Om')) <= 0: return 9e9
    h1, h2 = math.sqrt(t1), math.sqrt(t2); sn = -1 if neg else 1; hc, hr = sn * (h1 + h2) / 2, (h2 - h1) / 2; sg = SG[TT.cls][4]; S4 = hc * D['sM'][0] + D['mu5'][0]; eS = hr * U['sM'] + abs(hc) * D['sM'][1] + D['mu5'][1]; G = hc * D['MMh'][0] + D['mu5'][0] * D['sM'][0]; eG = hr * U['MMh'] + abs(hc) * D['MMh'][1] + D['mu5'][1] * U['sM'] + U['mu5'] * D['sM'][1]
    if abs(S4) <= eS or abs(G) <= eG: return 9e9
    k1, k2 = t1 * h1, t2 * h2; kc, kr = sg * sn * (k1 + k2) / 2, (k2 - k1) / 2; Bu = 0.; gL, zU, aU = 9., 0., 0.
    for g, rg, a, b, c, d in H8.roots(t1, t2, sg): Bu = max(Bu, abs(D['mY'][0] * g - kc * D['YMh'][0]) + D['mY'][1] * (abs(g) + rg) + abs(D['mY'][0]) * rg + kr * U['YMh'] + abs(kc) * D['YMh'][1]); gL = min(gL, a); zU = max(zU, d); aU = max(aU, math.sqrt(b))
    B0 = zU * Bu * U['x3'] * U['Hk'] / (h1 * gL * L['d'] ** 2 * L['m5'] * L['K'] * L['Om'] ** 2); q2 = t2 ** (2 / 3)
    return bestc(B0, t1 * (abs(S4) - eS) / U['d'], t2 * (abs(S4) + eS) / L['d'], h2 ** 5 * U['E0h'] / L['d'] ** 2, h1 ** 5 * (abs(G) - eG) / U['d'] ** 2, t2 * U['mu5'] * aU ** 3 / L['d'], (1 + q2) * t2)[0]
q_ = lambda x: '%d / %d' % (x.numerator, x.denominator) if x.denominator != 1 else '%d' % x.numerator; z_ = lambda v: str(v) if v >= 0 else '(%d)' % v
tup = lambda v: '⟨%s⟩' % ', '.join(q_(x) for x in v)
def lean_pz(X): return '{ d := %s,\n    A := %d, B := %d,\n    o := [%s],\n    T := %s,\n    R0 := %s, R1 := %s, R2 := %s }' % (X3.dd(X['d']), X['A'], X['B'], ', '.join('(%s, %s, %d, %d)' % (z_(a), z_(b), e, r) for a, b, e, r in X['o']), tup(X['T']), *(tup(r) for r in X['R']))
def lean_na(X, SA):
    c = X['cm']; z = [(Q(0),) * 4] * 6; return '{ %s,\n    Ky0 := %s, Ky1 := %s,\n    r := [%s] }' % (', '.join('%s := %s' % (n, q_(c[n])) for n in ('D0', 'HL', 'HU', 'KL', 'KU', 'mL', 'mU', 'OL', 'OU', 'XL', 'XU', 'fL', 'fU', 'm5', 'Sa', 'Sb', 'Mx', 'Ke', 'Sc', 'Sd')), *(q_(SA[n]['Ky']) if n in SA else '0' for n in (0, 1)), ', '.join('(%s)' % ', '.join(q_(x) for x in r) for n in (0, 1) for r in (SA[n]['rows'] if n in SA else z)))
def lean_nc(n): return '{ %s }' % ', '.join('%s := %s' % (k, q_(n[k])) for k in ('HL', 'HU', 'KL', 'mL', 'OL', 'XU', 'dL', 'dU', 's4l', 's4u', 'e0', 'sgl', 'u5', 'Bu', 'gL', 'zU', 'aU', 'B0', 'Sl', 'Su', 'Eb', 'Sg', 'U3', 'c'))
if __name__ == '__main__':
    pr = H8.prg('mix1'); nm = {n: i for i, n in pr.names.items()}; assert tuple(nm[n] for n in NMS) == REG; print('registers ok', len(pr.ins)); print(tn('mix2', int(.005 * ONE), int(.0001 * ONE))[1][1][:3])
