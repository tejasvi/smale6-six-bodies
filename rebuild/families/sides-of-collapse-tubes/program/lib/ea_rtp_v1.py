import sys, os, math, cmath; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from fractions import Fraction as Q
import ea_rtx_v1 as RX, ea_hom_v8 as H8, ea_side_v1 as E, ea_half_v1 as EH, ea_cebs_v3 as X3
from ea_side_v1 import ONE, KR, IR, XT
from ea_rtx_v1 import add, sub, mul, drl, dsg, sq, lo, hi, okl, okh, up, dn, ZE, SGN, comm, TTd, rxk, q_, z_
EXT = [('mul', 96, 290), ('mul', 546, 486), ('mul', 355, 192), ('mul', 298, 298), ('mul', 548, 549), ('mul', 134, 134), ('mul', 137, 551)]
SRG = (547, 550, 552); I0 = (Q(1), Q(0), Q(0))
def run(TT):
    A, ef, ee = TT.envs(); pr = H8.prg(TT.cls); assert len(pr.ins) == 546
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return str(e)[:44]
    R = RX.tn(TT.cls, TT.box[4], TT.box[5])
    if R is None: return 'roots'
    A_, B_ = RX.unit(TT.cls, fl); pr = H8.prg(TT.cls, A_, B_); ins = list(pr.ins) + EXT; fl = E.frun(A, ins, ef); r, dt = E.exact(ins, ee, fl, TT.TS)
    if r is None: return 'exact inverse %s' % dt
    o = []
    for i in RX.REG:
        c = fl[i].c0(); a = abs(c); e = min(64, max(0, 44 - (math.frexp(a)[1] if a > 0 else -20))); re, im = int(round(c.real * 2. ** e)), int(round(c.imag * 2. ** e)); o.append((re, im, e, int(XT.gmagN(IR, XT.gsub(IR, r[i], XT.gcstD(IR, re, im, e))))))
    X = dict(d=dt, A=A_, B=B_, o=o, D=[(Q(v[0], 1 << v[2]), Q(v[1], 1 << v[2]), Q(v[3], ONE)) for v in o], T=R[0], R=R[1], G=R[2], cls=TT.cls)
    X['S'] = [strip(r[i], fl[i].c0()) for i in SRG]; return X
def strip(X, k0):

    a = abs(k0)
    if a == 0: return None
    u = k0.conjugate() / a; cr, ci = int(round(u.real * 16384)), int(round(u.imag * 16384)); v = complex(cr, ci) * k0; e = min(64, max(0, 44 - math.frexp(abs(v))[1])); o = []
    for c in ((cr, ci), (-ci, cr)):
        M = int(round((complex(*c) * k0).real * 2. ** e)); o += [M, int(EH.reN(KR, IR, XT.gsub(IR, XT.gkmul(IR, X, *c), XT.gcstD(IR, M, 0, e))))]
    lo_, hi_ = Q(o[0], 1 << e) - Q(o[1], ONE), Q(abs(o[2]), 1 << e) + Q(o[3], ONE)
    if lo_ <= 0: return None
    return (cr, ci, *o, e, EH.rel(hi_ / lo_, True, 24))
def slope(d):

    n = d[0] ** 2 + d[1] ** 2 - d[2] ** 2
    if n <= 0: return None
    s = EH.rel(Q(float(d[2]) / math.sqrt(float(n))) * Q(1000001, 1000000) + Q(1, 1 << 60), True, 24); return s if d[2] ** 2 * (1 + s ** 2) <= s ** 2 * (d[0] ** 2 + d[1] ** 2) else None
sqm = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0], p[2] * q[2] - p[3] * q[3], p[2] * q[3] + p[3] * q[2]); sqc = lambda p: (p[0], -p[1], p[2], p[3]); sqn = lambda s, p: (-p[0], -p[1], p[2], p[3]) if s else p
def commY(X):
    if 'cy' in X: return X['cy']
    X['cy'] = None; c = comm(X)
    if c is None or c['XL'] <= 0 or None in X['S']: return None
    D, T = X['D'], X['T']; y = dict(lY=lo(D[13]), m5L=dn(lo(D[6]) / c['D0']), dL=lo(D[0]))
    if min(y.values()) <= 0: return None
    m = EH.rel(Q(math.sqrt(float(c['D0'] / y['dL']))) * Q(1000001, 1000000), True, 24); y['mu'] = m
    if m ** 2 * y['dL'] < c['D0']: return None
    qq = drl(T[4], T[5]); y['z'] = [sub(mul(qq, qq), ZE[k]) for k in range(3)]; s = [slope(d) for d in y['z']]
    if None in s: return None
    y['sz'] = max(s); y['aL'] = [dn(sq(X['R'][k][4], False)) for k in range(3)]; y['g'] = [mul(add(I0, qq), add(qq, ZE[k])) for k in range(3)]; y['q'] = [(Q(h[0]), Q(-h[1]), Q(1), h[7]) for h in X['S']]
    if min(y['aL']) <= 0: return None
    y['NM'] = sqm(y['q'][0], sqc(y['q'][1])); y['DD'] = sqm(y['q'][2], y['q'][2]); X['cy'] = y; return y
def rhob(z, L3):

    K2, K1, K0, tau = map(float, z[:4]); L3 = float(L3); f = lambda r: tau ** 3 * K2 / r + K1 / r ** 2 + K0 / r ** 3 - L3; a, b = -60., 60.
    for _ in range(70):
        m = (a + b) / 2
        if f(10. ** m) > 0: a = m
        else: b = m
    return b
def sideP(X, neg):
    c = comm(X)
    if c is None: return None, 'low'
    y = commY(X)
    if y is None: return None, 'sector'
    D, T, D0 = X['D'], X['T'], c['D0']; tt = TTd(X, neg); T3 = dsg(SGN[X['cls']], drl(T[0], T[1])); yk = add(D[13], mul(dsg(neg, drl(T[2], T[3])), D[14])); Ky = up(hi(yk) / D0 ** 2); den = D0 * (c['mU'] * (c['KU'] * c['HU'] ** 2)); x12 = mul((Q(12), Q(0), Q(0)), D[15]); b2, a2 = mul(tt, D[14]), mul(tt, D[16]); num = add(mul(T3, D[13]), b2); rows, rw2, w0 = [], [], 99.
    if not okh(yk, Ky * D0 ** 2): return None, 'Ky'
    if y['NM'][2] <= 0 or y['DD'][2] <= 0: return None, 'exact sectors'
    for k in range(3):
        for s in (0, 1):
            n = 2 * k + s; g = X['G'][k][s]; B, A = sub(mul(D[13], g), b2), sub(mul(x12, g), a2); h, m = hi(B), lo(A)
            if m <= 0: return None, 'exact a3 root%d' % n
            Bu, Al = up(h / D0 ** 2), dn(m / den); f, _, L3, _, z = rxk(c, X, neg, k, Ky, Q(0), Bu, Al)
            if L3 <= 0: return None, 'exact L3 root%d' % n
            r = EH.rel(Q(10. ** (rhob(z, L3) + .01)), True, 20)
            if not f(r) < 0: return None, 'exact rho root%d' % n
            aL = y['aL'][k]; gL = X['R'][k][4]; eta = up((1 + T[5]) * T[1] * r * y['mu'] / (y['m5L'] * aL ** 3))
            if eta >= Q(9, 10): return None, 'exact eta root%d %.2g' % (n, eta)
            se = EH.rel(Q(float(eta) / math.sqrt(1 - float(eta) ** 2)) * Q(1000001, 1000000), True, 24); ax, ay, ra = X['R'][k][:3]; GA = mul(y['g'][k], dsg(bool(s), (ax, ay, ra))); q0 = complex(float(num[0]), float(num[1])) / (complex(float(D[13][0]), float(D[13][1])) * complex(float(GA[0]), float(GA[1]))); ex, ey = Q(round(q0.real * 2 ** 24), 1 << 24), Q(round(q0.imag * 2 ** 24), 1 << 24)
            dE = sub(num, mul((ex, ey, Q(0)), mul(D[13], GA))); er = up(hi(dE) / (y['lY'] * (gL * aL))); sE = slope((1 - ex, -ey, er))
            if sE is None or eta ** 2 * (1 + se ** 2) > se ** 2 or not okh(dE, er * (y['lY'] * (gL * aL))): return None, 'exact E root%d' % n
            zz = y['z'][k]; ZE_ = sqm((zz[0], zz[1], Q(1), y['sz']), (1 - ex, -ey, Q(1), sE)); S = sqm(y['NM'], ZE_); S2 = sqm(S, S); S3_ = sqm(S2, S); V = sqm(S3_, sqc(y['DD']))
            if min(ZE_[2], S[2], S2[2], S3_[2], V[2], V[2] - V[3] * se) <= 0: return None, 'exact wide root%d' % n
            W = sqn(not neg, V)
            if not (W[0] <= 0 or (W[2] * se + W[3]) * W[0] < (W[2] - W[3] * se) * abs(W[1])): return None, 'exact phase root%d' % n
            assert okh(B, Bu * D0 ** 2) and okl(A, Al * den); w0 = min(w0, abs(math.atan2(float(W[1]), float(W[0]))) - math.atan2(float(W[3]), float(W[2])) - math.atan(float(se))); rows.append((Q(0), Bu, Al, r)); rw2.append((eta, se, ex, ey, er, sE))
    return dict(Ky=Ky, rows=rows, rw2=rw2, win=w0), None
def lean_nb(X, SP):

    c = dict(X['cm'], fL=Q(0)); z = [(Q(0),) * 4] * 6; return '{ %s,\n    Ky0 := %s, Ky1 := %s,\n    r := [%s] }' % (', '.join('%s := %s' % (n, q_(c[n])) for n in ('D0', 'HL', 'HU', 'KL', 'KU', 'mL', 'mU', 'OL', 'OU', 'XL', 'XU', 'fL', 'fU', 'm5', 'Sa', 'Sb', 'Mx', 'Ke', 'Sc', 'Sd')), *(q_(SP[n]['Ky']) if n in SP else '0' for n in (0, 1)), ', '.join('(%s)' % ', '.join(q_(x) for x in r) for n in (0, 1) for r in (SP[n]['rows'] if n in SP else z)))
def lean_ny(X, SP):
    y = X['cy']; z = [(Q(0),) * 6] * 6; hs = lambda h: '⟨%s, %s, %s, %d, %s, %d, %d, %s⟩' % (z_(h[0]), z_(h[1]), z_(h[2]), h[3], z_(h[4]), h[5], h[6], q_(h[7])); return '{ N := %s,\n    M := %s,\n    D := %s,\n    %s,\n    r := [%s] }' % (*(hs(h) for h in X['S']), ', '.join('%s := %s' % (n, q_(v)) for n, v in (('lY', y['lY']), ('m5L', y['m5L']), ('dL', y['dL']), ('mu', y['mu']), ('sz', y['sz']), ('a0', y['aL'][0]), ('a1', y['aL'][1]), ('a2', y['aL'][2]))), ', '.join('(%s)' % ', '.join(q_(x) for x in r) for n in (0, 1) for r in (SP[n]['rw2'] if n in SP else z)))
def smallwin(TT, neg, fl):

    from ea_rtx_v1 import NMS, REG, bestc; from p_prog_v1 import SG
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
