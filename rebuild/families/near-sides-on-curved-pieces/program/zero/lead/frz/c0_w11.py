import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import c0_w8 as V8
from c0_w8 import *
CH.update(U1=dict(p0=(1, 0, 1), p1=(0, 3, 0), th=(0, 0, 2)), U2=dict(p0=(0, 1, 0), p1=(3, 0, 3), th=(0, 2, 8)))
c3 = lambda z: (z * z) * z
nrm = lambda m: (m.x.g.U() + m.x.g.r) / Dn
def low(m): g = m.x.g; return math.hypot(g.a[0], g.b[0]) / Dn - (g.linL() + g.linQ() + g.r) / Dn
def supE(E):
    h = [z / 2 ** 30 for z in E.h]; l = [z / 2 ** 30 for z in E.l]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r
    return sup
sb_ = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3))
def reldir(ms):

    best = (-9., None)
    for d in DIRS:
        m = min(hp(z.x.g, d) for z in ms)
        if m > best[0]: best = (m, d)
    return best
def label(Z, A, E, td, Th, en, U2):

    M.E = E; sup = supE(E); b, V3, V4, T2, T3 = Z['b'], -Z['V3'], -Z['V4'], Z['T2'], Z['T3']; b3 = c3(b); a = reldir([b3, -V3, -V4])
    if a[0] > .02: return ('A', a[0])
    a2j = Z['al2'] * A['j']; R0 = (W(9) * (Z['Yr'] * U2)) * a2j; R1 = (W(9) * (Z['fY'] * Z['Wt'])) * a2j; T0, T1 = b * R0, b * R1; dd = (-9., None); eX = sb_((1, V3.x.e), (-1, V4.x.e)); l4, l2 = low(V4), low(T2)
    if l4 > 0 and l2 > 0:
        r34 = nrm(V3) / l4; t32 = nrm(T3) / l2 * sup(sb_((1, T3.x.e), (1, eX), (-1, T2.x.e))); d2 = [(d, hp(b3.x.g, d), hp((-V4).x.g, d)) for d in DIRS]; d1 = [(d, min(hp(T0.x.g, d), hp(T1.x.g, d)), hp(T2.x.g, d)) for d in DIRS]
        s34 = 1.
        for k in (1.15, 1.25, 1.35, 1.5, 1.7, 2., 2.4):
            X = r34 * k
            f2 = max((min(q[1], q[2] - 1 / k) for q in d2), default=-9); f1 = max((min(q[1], q[2] - t32 * X) for q in d1), default=-9); m = min(f1, f2)
            if m > dd[0]: dd = (m, 'k %.3g f1 %.2f f2 %.2f' % (k, f1, f2))
        if dd[0] > .01: return ('D', dd[0])
    ct = (-9., '')
    if en[0] == 'H':
        l3 = low(V3)
        if l3 > 0 and l2 > 0:
            eT = tuple(2 * z for z in Th.x.e); cX = float(en[1]) * nrm(Th) ** 2; e0 = nrm(V4) * cX / l3 * sup(sb_((1, V4.x.e), (1, eT), (-1, V3.x.e))); tau = nrm(T3) * cX / l2 * sup(sb_((1, T3.x.e), (1, eT), (-1, T2.x.e)))
            if e0 < 1 and tau < .5:
                er = [e0] * 4 + [(1 + tau) ** 3 - 1]; Ps = [V3 * c3(R0), (V3 * (R0 * R0)) * R1, (V3 * R0) * (R1 * R1), V3 * c3(R1), c3(T2)]; mc = max(min(hp(P.x.g, d) - e for P, e in zip(Ps, er)) for d in DIRS); ct = (mc, 'e0 %.2g tau %.2g' % (e0, tau))
                if mc > .01: return ('C', mc)
            else: ct = (-1 - e0, 'e0 %.2g tau %.2g' % (e0, tau))
    else: ct = (-9., 'no energy ' + str(en[1]))
    return (None, max(a[0], dd[0], ct[0]), 'A %.2f D %.2f %s C %.2f %s | b3 %.2g V3 %.2g V4 %.2g T2 %.2g T3 %.2g R0 %.2g R1 %.2g' % (a[0], dd[0], dd[1], ct[0], ct[1], *[sum(rad(z)) for z in (b3, V3, V4, T2, T3, R0, R1)]))
def width(st, sp, S):

    t = 0.
    for e, (c, h) in ((sp['p0'], st[3][0]), (sp['p1'], st[3][1])):
        lo, hi = mrange(e, S); t += float(hi - lo) / float((Fr(c) + Fr(h)) / 2 ** 64)
    return t
def test9(st, sp, S, ref=0, Ts=None, all_=False):
    try: r0 = own0(st, sp, S, 0)
    except EN.Fail as e: return dict(ok=False, kind='-', why='block %.3g' % getattr(e, 'rel', -1), meas=9. + min(6., math.log2(1 + width(st, sp, S) * 4)))
    if r0 is None: return dict(ok=True, kind='empty', ways='', why='', meas=0.)
    X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = r0; Ow = own0.O; ph = min(mrange(sp['p0'], S)[1], (Fr(st[3][0][0]) + Fr(st[3][0][1])) / 2 ** 64); E00 = (E, Ow, U, Cd, td); sg = lambda g: any(HG.reNeg(a, c, convG(g)) for a, c in ((0, 1), (0, -1), (1, 0)))
    if sg(R5.x.g): return dict(ok=True, kind='S', ways='', why='', meas=0.)
    if ref:
        try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own0(st, sp, S, ref)
        except EN.Fail as e: return dict(ok=False, kind='-', why='ref block', meas=9.)
        if sg(R5.x.g): return dict(ok=True, kind='S', ways='', why='', meas=0.)
    env = C.block2(X, rho2, rho3, R5, Jm); best = None; wb = None
    if sg(env['r5'].x.g): return dict(ok=True, kind='S2', ways='', why='', meas=0.)
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail as e: r_ = getattr(e, 'rel', 50.); wb = r_ if wb is None else min(wb, r_); continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: return dict(ok=False, kind='-', why='no network %.3g' % (wb or -1), meas=6. + min(3., math.log2(1 + (wb or 8.))))
    _, f, b, n, P_ = best
    if Ts is None: Ts = [Fr(max(1, math.ceil(float(ph) * k * 256)), 256) for k in (4, 5, 6.5, 9)]
    en = [None]
    def EN_():
        if en[0] is None: en[0] = energy(*E00, st[4], st[5], Ts, W(3) * n['Q']); M.E = E
        return en[0]
    A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; M.E = E
    if not mok(A['r5'].x): return dict(ok=False, kind='-', why='m5 %.3g' % sum(rad(A['r5'])), meas=6. + min(3., math.log2(1 + sum(rad(A['r5'])))))
    ways = []; why = []; mg = 9.; one = W(1); U2 = W(2) * inv(one - M(KT.IQ) * td)
    try: LB = LL.Lab(E, td)
    except EN.Fail as e: return dict(ok=False, kind='-', why='theta', meas=7.)
    for sb, sc in chs:
        for zi in range(3):
            for pos in (True, False):
                nm = 'z%d%s' % (zi, '+' if pos else '-')
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L))
                except EN.Fail as e:
                    ways.append('x'); why.append(nm + ' inverse %.3g' % getattr(e, 'rel', -1)); mg = min(mg, -5.)
                    if not all_: return dict(ok=False, kind='L', ways=''.join(ways), why=why[0], meas=6., fb=f + b)
                    continue
                r = label(Z, A, E, td, LB.Th, ('N', ''), U2)
                if r[0] is None: r = label(Z, A, E, td, LB.Th, EN_(), U2)
                mg = min(mg, r[1]); ways.append(r[0] or 'x')
                if r[0] is None:
                    why.append(nm + ' ' + r[2])
                    if not all_: return dict(ok=False, kind='L', ways=''.join(ways), why=why[0], meas=min(5., 1 - r[1]), fb=f + b, T0=str(EN_()[1]))
    ok = 'x' not in ways; e_ = en[0]; return dict(ok=ok, kind='L', T0=str(e_[1]) if e_ and e_[0] == 'H' and 'C' in ways else None, lit=e_[2] if e_ and e_[0] == 'H' and 'C' in ways else None, ways=''.join(ways), why='; '.join(why), meas=0. if ok else min(5., 1 - mg), marg=mg, fb=f + b)
