import sys, os, inspect
TWD = os.path.dirname(os.path.abspath(__file__)) + '/frz'; sys.path.insert(0, TWD); sys.dont_write_bytecode = True
from c0_lean1 import *
import c0_lean1 as L1
import c0_trip as TP
from c0_trip import Tr, tadd, tsub, tmul, tsq, tcb, oadd, osub, omul, star, cj, W3, rr

_src = inspect.getsource(TP.chain); _i = _src.index('def chain('); _src = _src[_i:]
_j = _src.rindex('return dict('); _src = _src[:_j] + 'return dict(T1=T1, e=e, tx2=tx2, tx3=tx3, tz2=tz2, tz3=tz3, c12=c12, c13=c13, tq=tq, Dq=Dq, ' + _src[_j + len('return dict('):].replace('tz3=tz3', 'tz3_=tz3').replace('Dx3=Dx3', 'Dx3_=Dx3')
_loc = dict(TP.__dict__); exec(_src, _loc); chain2 = _loc['chain']
tre = lambda f: Tr(f, f)
def omul2(x, y): return None if x is None or y is None else x * y
class No(Exception): pass
def zero(e): return M(MQ(tuple(e), gq([0] * 10, [0] * 10, 0)))
def cbz(q, k=None):

    f = L1._cb(q)
    if f is None: raise No('cube root %s' % (q.x.e,))
    if k is not None:
        z = complex(f.x.g.a[0], f.x.g.b[0]); w3 = cmath.exp(2j * math.pi / 3); d = [abs(z * w3 ** j - w3 ** k * (z * w3 ** j).conjugate()) for j in range(3)]; j = d.index(min(d))
        if j: f = f * cconst(w3 ** j)
    g = f.x.g; Z0 = M(MQ(f.x.e, gq(list(g.a), list(g.b), 0))); F = ((Z0 * Z0) * Z0) - q; lw = lowA(Z0)
    if lw <= 0 or F.x.e != q.x.e or any(3 * a != b for a, b in zip(f.x.e, q.x.e)): raise No('cube root radius')
    return M(MQ(f.x.e, gq(list(g.a), list(g.b), math.ceil(Fr(4, 3) * upA(F) * Dn / lw ** 2 * Fr(101, 100)) + 5)))
_os = inspect.getsource(L1.own1); assert _os.count("R = P2 * inv(Cq); own1.O = O") == 1
_os = _os.replace('def own1(st, e, B, r):', 'def own2(st, e, B, r, ref):').replace("R = P2 * inv(Cq); own1.O = O", "R = P2 * inv(Cq); O = refIx(O, O[0] * O[0], (O[0] * O[0]) * inv(R * R), inv(U), Cd * inv(U), ref) if ref else O; own2.O = O"); import refx; _l3 = dict(L1.__dict__); _l3['refIx'] = refx.refIx; exec(_os, _l3); own2 = _l3['own2']
e3 = lambda q: tuple(v - v % 3 for v in q.x.e)
def rup(x, d=4):

    x = Fr(x)
    if x == 0: return Fr(0)
    k = math.floor(math.log10(float(x))) - d + 1; s = Fr(10) ** k; v = Fr(math.ceil(x / s)) * s; return v
def rdn(x, d=4):
    x = Fr(x)
    if x <= 0: return Fr(0)
    k = math.floor(math.log10(float(x))) - d + 1; s = Fr(10) ** k; return Fr(math.floor(x / s)) * s
def ubq(X, m): b = X.bdQ(tuple(m.x.e)); return None if b is None else b * upA(m)
def lbq(X, m): return X.loR(tuple(m.x.e)) * max(lowA(m), Fr(0))
def phase(X, O0, Cd, td, E, rho2, rho3):

    c = chain2(X, O0, Cd, td, E, rho2, rho3); k = c['k']; T1_, e = c['T1'], c['e']; one = W(1); R5, R2, R3 = tre(c['r5']), tre(rho2), tre(rho3); x2, x3, z2, z3, c12, c13 = c['tx2'], c['tx3'], c['tz2'], c['tz3'], c['c12'], c['c13']
    J = tadd(tadd(R5, tmul(tmul(R2, c12), tsub(T1_, x2))), tmul(tmul(R3, c13), tsub(T1_, x3))); Mm = tadd(tadd(tadd(T1_, R2), R3), R5); z23 = tmul(z2, z3); h2 = tmul(tsub(tmul(z2, e), T1_), z3); h3 = tmul(tsub(tmul(z3, e), T1_), z2); ze = tmul(z23, e)
    n1 = tadd(tadd(tmul(tmul(R2, c12), h2), tmul(tmul(R3, c13), h3)), tmul(R5, ze)); n2 = tadd(tadd(tmul(R2, h2), tmul(R3, h3)), tmul(R5, ze)); D = tsub(tmul(Mm, n1), tmul(J, n2)); eS = Tr(one, -one, W(2))
    a2 = inv(O0); a2_ = -cj(a2); Ra = Tr(rho2 * a2, rho2 * a2_, -((rho2 * c['Dq']) * (a2 * a2_))); F = tadd(tmul(tsub(ze, z2), eS), tmul(Ra, tsub(z3, z2))); x23 = tmul(x2, x3); S = tadd(tmul(tsub(x2, x23), eS), tmul(Ra, tsub(x2, x3)))
    ij, ij_ = inv(J.f), inv(J.g); g = -(ij * ij_); Ij = Tr(ij, ij_, omul(J.a, g), omul(J.b, g)); Rj = tmul(R5, Ij); N3 = tmul(Rj, Rj); return dict(c=c, k=k, J=J, M=Mm, z23=z23, D=D, F=F, x23=x23, S=S, N3=N3)
def phase2(P, Mu):
    k = P['k']; n = P['N3']; m_ = star(Mu, k); i = inv((Mu * Mu + Mu * m_) + m_ * m_); tM = Tr(Mu, m_, omul(n.a, i), omul(n.b, i)); G = tsub(tmul(P['x23'], P['F']), tmul(tmul(P['z23'], tM), P['S'])); A = tmul(P['D'], P['x23']); B = tmul(P['J'], G); tq = P['c']['tq']
    c0 = osub(omul(A.a, B.g), omul(B.a, A.g)); c1 = osub(omul(A.b, B.g), omul(B.b, A.g)); oX = osub(omul2(c0, tq.b), omul2(c1, tq.a)); Bi = [P['J'].f * (P['x23'].f * P['F'].f - (M(MQ((0, 0, 0), LL.ZEF[j])) * (P['z23'].f * Mu)) * P['S'].f) for j in range(3)]
    wab = []
    for j in range(3): w = A.f * cj(Bi[j]); wab.append(w + cj(w))
    return dict(A=A, B=B, oX=oX, sb=tq.b, Bi=Bi, wab=wab, P1=(P['J'].f * P['z23'].f) * P['x23'].f)
ade3 = lambda a, b, k=1: tuple(x + k * y for x, y in zip(a, b))
def letters(A):

    a2, a3 = A['a2'], A['a3']; r2, r3, r5, j = A['r2'], A['r3'], A['r5'], A['j']; ML = (r2 * (A['c12'] * A['P12'] - W(3) * (A['h12'] * A['z2'])) + r3 * (A['c13'] * A['P13'] - W(3) * (A['h13'] * A['x3']))) + r5 * A['P15']; a32 = a3 * a3; oa = A['o3'] * a32; e2 = ((r2 * ((a2 * a2) * a2)) * a32) * A['x23']
    return dict(m1u=A['m1'], r5u=r5, a2=a2, a3=a3, iQ=inv(A['Q']), C0=A['C0'], YP=A['Y1'] + A['y3'], rD=(r2 * a2) * A['Dy'], A3=A['A3'], a32=a32, oa=oa, e2=e2, oe=oa + e2, r2=r2, z2=A['z2'], r3=r3, x3=A['x3'], e1=ML + (j + j) * A['P15'], l1=A['Ms'] * ML + (j + j) * (r2 * A['P12'] + r3 * A['P13']), Ms=A['Ms'])
import c0_w8 as V8
def energyX(E, O, U, Cd, td, sd, cls, Ts):

    HG = V8.HG; K_ = HG.KT; E2 = K_.EV(E.l, E.h, V8.convG(E.F1), V8.convG(E.F2), V8.convG(E.F3), V8.convG(E.G3)); o = [V8.conv(z) for z in O]; u, c, t = V8.conv(U), V8.conv(Cd), V8.conv(td); add, tm, mmul, madd, dy = HG.add, HG.tm, HG.mmul, HG.madd, HG.dy
    try: n = dict(HG.base_nodes(E2, o, u, c, t, sd, cls)); kf = V8._kK(E2, u, n)
    except HG.Fail as e: return None, 'block ' + str(e)
    n['A'] = mmul(n['bm5'], n['Y1']); n['Yc'] = n['Ycom']; n['Sig'] = mmul(madd(E2, madd(E2, madd(E2, n['rho2'], n['rho3']), mmul(n['rho2'], n['rho3'])), mmul(n['R5'], madd(E2, madd(E2, n['one'], n['rho2']), n['rho3']))), mmul(n['bm1'], n['bm1'])); m = add(n['R5'].e, tm(-1, n['Sf'].e)); R1 = K_.uQ(n['R5'].g) / K_.lQ(n['Sf'].g); why = {}
    for T0 in Ts:
        best = None
        for kn in (Fr(5, 4), Fr(3, 2), 2, Fr(9, 8), 3, Fr(17, 16), 4, 6):
            kt = dy(Fr(40, 57) * R1 / Fr(56, 57) * kn, True, 8); x1 = Fr(56, 57) - Fr(40, 57) * R1 / kt; t_ = kt ** 3 * K_.hiQ(E2, *tm(3, m)); s_ = Fr(1, 16)
            while t_ ** 2 <= (s_ / 2) ** 3 and s_ > Fr(1, 2 ** 12): s_ /= 2
            for j in range(2, 28):
                t0 = Fr(3 if j % 2 else 2, 2 ** (j // 2 + 1)); h2 = HG.cr(t0 * R1 ** 2); x2 = 1 - kt ** 2 * t0 - h2; x0 = min(x1, x2)
                if x0 <= Fr(1, 64): continue
                x = dy(x0 * Fr(63, 64), False, 8)
                try: r = HG.chkG(E2, n, kf, o[0], T0, kt, t0, x, h2, s_, m, False)
                except HG.Fail as e: why[str(e)[:8]] = why.get(str(e)[:8], 0) + 1; continue
                if best is None or r < best[0]: best = (r, dict(md='H', z=False, kt=str(kt), t0=str(t0), x=str(x), h2=str(h2), s=str(s_), r=float(r)))
        if best: return 'H', T0, ('leaf', best[1], list(m))
    return None, 'energy %s' % why
LNK = 'm1l m1u r5l r5u a2 a3 iQ C0 YP rD A3 a32 oa e2 oe r2 z2 r3 x3 e1 l1 Ms'.split()
def etaQ(n, T1, M1, rho1, nu1, L0):
    al = 1 + n['a2'] ** 3; qh = n['r2'] * n['a2'] ** 5 * n['z2'] ** 2 + n['r3'] * n['a3'] ** 3 * n['x3']; kA = Fr(107, 100) * (al ** 2 * n['iQ'] ** 2 * (9 * qh + al * (n['iQ'] * n['C0'])) / 27); kB1 = Fr(12, 10) * (n['r5u'] * n['m1u']) * (9 + 3 * al * n['iQ'] * n['e1']); kB2 = n['m1u'] * (9 * n['Ms'] + 3 * al * n['iQ'] * n['l1'])
    f1 = Fr(211, 100) * n['YP'] + (n['A3'] + n['rD']) / 19; s1 = Fr(211, 100) * n['a32'] + (n['oa'] + n['e2']) / 19
    return Fr(33, 10) * rho1 * nu1 ** 2 * n['oe'] + Fr(102, 100) * T1 * (f1 + nu1 ** 2 * s1) + Fr(102, 100) * (M1 ** 2 * T1 ** 2 * kA + M1 * (Fr(115, 1000) / L0) * (T1 * kB1 + T1 ** 2 * kB2))
def chkX1(own, A, KM=8.):

    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own; M.E = E; Q = Ex(E); P = phase(X, O0, Cd, td, E, rho2, rho3); e0 = e3(P['N3'].f); Mu = cbz(P['N3'].f + zero(e0), P['k']); F = phase2(P, Mu)
    if ubq(Q, O0) is None or ubq(Q, O0) > Fr(9, 10): raise No('y0')
    if F['oX'] is None or F['sb'] is None or lowA(F['oX']) <= 0: raise No('phase %.3g' % (rr(F['oX']) if F['oX'] is not None else 9.))
    LF = letters(A); n = {}
    for k in LNK:
        if k in LF:
            v = ubq(Q, LF[k])
            if v is None: raise No('letter ' + k)
            n[k] = rup(v)
    n['m1l'], n['r5l'] = rdn(lbq(Q, A['m1'])), rdn(lbq(Q, A['r5']))
    if n['m1l'] <= 0 or n['r5l'] <= 0: raise No('lower bound of m1 or r5')
    T1 = rup(Fr(E.h[2], two30) ** 3); Af = F['A'].f; eA = Af.x.e; S = P['M'].f; uA = upA(Af); eB = F['Bi'][0].x.e; lB = min(lowA(z) for z in F['Bi'])
    if lB <= 0: raise No('B %.3g' % max(rr(z) for z in F['Bi']))
    if any(z.x.e != eB for z in F['Bi']): raise No('exponents of B')
    xi = ade3(ade3(eA, eB, -1), S.x.e, -1)
    if xi[2] != 0: raise No('exponent of theta')
    cx = rup(Fr(KM) * 2 * uA / lB / upA(S), 3); m1 = upA(S) * cx; b = Q.bdQ(ade3(eA, eB, -1)); M1 = rup(m1 * b); rho1 = rup(Fr(108, 100) * M1 * T1 ** 2 / n['r5l'])
    if rho1 > Fr(1, 10): raise No('rho1')
    L0 = rdn(Fr((.9 * float(n['r5l'] * n['m1l'])) ** (1 / 3) * .999), 4); nu1 = rup(Fr((1.1 * float(n['r5u'] * n['m1u'])) ** (1 / 3) * 1.001), 4); assert L0 ** 3 <= Fr(9, 10) * n['r5l'] * n['m1l'] and Fr(11, 10) * n['r5u'] * n['m1u'] <= nu1 ** 3
    eta = etaQ(n, T1, M1, rho1, nu1, L0); eP = F['P1'].x.e; uP = upA(F['P1']); mg = []; oX, sb = F['oX'], F['sb']
    cs = [Q.loR(ade3(ade3(oX.x.e, sb.x.e, -1), ade3(eA, eB), -1)) * (lowA(oX) / upA(sb))] + [lowA(F['wab'][i]) if F['wab'][i].x.e == ade3(eA, eB) else Fr(0) for i in (1, 2)]
    for i in range(3):
        bb = Q.bdQ(ade3(eP, eB, -1)); e_ = T1 * upA(F['Bi'][i]) + uP * bb * eta; lhs = e_ * (m1 * e_ + 2 * uA); mg.append(float(cs[i] / lhs))
        if not lhs < cs[i]: raise No('inequality %d: %.3g' % (i, mg[-1]))
    return dict(k=P['k'], Mu=Mu, e=e0, n=n, N=dict(T1=T1, M1=M1, rho1=rho1, nu1=nu1, L0=L0, cx=cx, xi=xi[0], xj=xi[1]), mg=mg, rrX=rr(oX), X1=((xi[0], xi[1], 5), cx, float(cx)), Mm=F)
_ws = inspect.getsource(L1.Lab1.walk); _ws = 'def walkX(s, lo0, need=.006):' + _ws.split(':', 1)[1]; assert _ws.count('lo = None; wins = []') == 1; _ws = _ws.replace('lo = None; wins = []', 'lo = lo0; wins = []'); _ws = '\n'.join(l[4:] if l.startswith('    ') else l for l in _ws.split('\n')); _l2 = dict(L1.__dict__); exec(_ws, _l2); walkX = _l2['walkX']
def pieceX1(st, e, B, r, KM=8., k4=(3, 4, 5, 6, 8, 11, 16, 24, 40, 80, 200), win=True, ref=3):

    try: own1(st, e, B, r); Ow = own1.O; own = own2(st, e, B, r, ref)
    except EN.Fail as x: return dict(ok=False, why='block %s' % x)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own; env = C.block2(X, rho2, rho3, R5, Jm); cands = []
    for f, b in ('31', '21', '32', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail: continue
        cands.append((max(rad(n['Q'])[0], rad(n['C0'])[0]), f, b, n, P_))
    if not cands: return dict(ok=False, why='no network')
    cands = nets(env); why = ''
    for _, f, b, n, P_ in cands[:1]:
        A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_)
        try: x = chkX1(own, A, KM)
        except No as q: why = 'X ' + str(q); continue
        except (EN.Fail, AssertionError, ZeroDivisionError) as q: why = 'X fail %s' % q; continue
        if not win: return dict(ok=True, fb=f + b, x=x, why='')
        ph = Fr(E.hiN(*e[0]), two30); en = energyX(E, own2.O, U, Cd, td, st[4], st[5], [Fr(max(1, math.ceil(float(ph) * m * 256)), 256) for m in k4]); M.E = E
        if en[0] != 'H': return dict(ok=False, why=en[1], x=x)
        T0 = en[1]
        ep, ep3, chs = C.CL['mix2']; M.E = E
        try: LB = LL.Lab(E, td)
        except EN.Fail as q: return dict(ok=False, why='theta')
        z = A['r5'] * A['m1']; q = z * z; eM = e3(q); MF = cbz(q + zero(eM)); lits = {}; mg = 9.; (sb, sc), = chs; ok = True
        for zi in range(3):
            for pos in (True, False):
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); la = Lab1(Z, A, L, E, T0, LB.Th, MF)
                except EN.Fail as q: ok = False; why = 'inverse %s' % q; break
                g, m, ws, t = walkX(la, x['X1'])
                if not g: ok = False; why = 'z%d%s %s' % (zi, '+' if pos else '-', t); break
                lits[zi, pos] = ws; mg = min(mg, m)
            if not ok: break
        if ok: return dict(ok=True, fb=f + b, T0=T0, en=en[2], MF=MF, eM=eM, lits=lits, marg=mg, nw=sum(len(v) for v in lits.values()), x=x, why='')
    return dict(ok=False, why=why)
def nets(env):

    c = []
    for f, b in ('31', '21', '32', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail: continue
        c.append((max(sum(rad(n['Q'])), sum(rad(n['C0']))), f, b, n, P_))
    c.sort(key=lambda z: z[0]); return c
def pieceW1(st, e, B, r, ref=3, T0s=None, k4=(3, 4, 5, 6, 8, 11, 16, 24, 40, 80, 200)):

    try: own1(st, e, B, r); own = own2(st, e, B, r, ref)
    except EN.Fail as x: return dict(ok=False, why='block %s' % x)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own; env = C.block2(X, rho2, rho3, R5, Jm); cands = nets(env)
    if not cands: return dict(ok=False, why='no network')
    ph = Fr(E.hiN(*e[0]), two30); en = energyX(E, own2.O, U, Cd, td, st[4], st[5], T0s or [Fr(max(1, math.ceil(float(ph) * m * 256)), 256) for m in k4]); M.E = E
    if en[0] != 'H': return dict(ok=False, why=en[1])
    T0 = en[1]; why = ''
    for _, f, b, n, P_ in cands[:1]:
        A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; M.E = E
        try: LB = LL.Lab(E, td)
        except EN.Fail as x: return dict(ok=False, why='theta')
        try: z = A['r5'] * A['m1']; q = z * z; eM = e3(q); MF = cbz(q + zero(eM))
        except No as x: return dict(ok=False, why=str(x))
        lits = {}; mg = 9.; (sb, sc), = chs; ok = True
        for zi in range(3):
            for pos in (False, True):
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); la = Lab1(Z, A, L, E, T0, LB.Th, MF)
                except EN.Fail as x: ok = False; why = 'inverse %s' % x; break
                g, m, ws, t = la.walk()
                if not g: ok = False; why = 'z%d%s %s' % (zi, '+' if pos else '-', t); break
                lits[zi, pos] = ws; mg = min(mg, m)
            if not ok: break
        if ok: return dict(ok=True, fb=f + b, T0=T0, en=en[2], MF=MF, eM=eM, lits=lits, marg=mg, nw=sum(len(v) for v in lits.values()), why='')
    return dict(ok=False, why=why)
def chkD2(st, e, B, r, ref=3):

    try: own1(st, e, B, r); X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own2(st, e, B, r, ref); q = chainL(X, O0, Cd, td, E, rho2, rho3)
    except (EN.Fail, AssertionError) as x: return False, None, 9.
    return q['ok'], q['k'], q['rr']
E_ = CHX['PL']; LST = {}
i30 = lambda x: round(x * two30)
