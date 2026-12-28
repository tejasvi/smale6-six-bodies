from portable import cube as CUBE_, near as NEAR_
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np
A = '@ROOT@/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ed_twin_v1 as ED
import irb_v2 as IRB
sys.argv = AV; EC, EB, E10, E8, E7, S, G, T, Z, X1 = ED.EC, ED.EB, ED.E10, ED.E8, ED.E7, ED.S, ED.G, ED.T, ED.Z, ED.E10.X1; EM, LW, NEVER1, q, zz, il = ED.EM, ED.LW, ED.NEVER1, E10.q, E10.zz, E10.il
J = json.load(open(next(p for p in (os.environ.get('PROGJSONIL'), os.path.join(HERE, 'prog_PrgP.json'), A + 'p17/szb/ep/prog_PrgP.json') if p and os.path.exists(p)))); NM = J['names']
PG = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else EB.tr(s['x'], sg)) for s in J['steps']] for sg in (1, -1)}
RF = ['nq', 'cl', 'Ut', 'Z0', 'Z1', 'Z2', 'Z3', 'nD', 'SD', 'dt', 'D53']; no0 = lambda r: r[0] > 0 or r[1] < 0 or r[2] > 0 or r[3] < 0; RT = ['K0', 'k1', 'zl', 'ul', 'vl', 'g3', 'gp', 'gm', 'bt0', 'bt1']; RS = ['U0', 'U1', 'U2', 'U3', 'V0', 'V1', 'V2', 'V3', 'ap0', 'ap1', 'ap2', 'am0', 'am1', 'am2', 'bl0', 'bl1', 'bb0', 'bb1', 'bb2', 'bg0', 'bg1', 'bg2']
m, sub, neg, reB, reLo, sqB, dy, DIR, DC, DD = X1.mulB, X1.subB, X1.negB, X1.reB, X1.reLo, X1.sqB, X1.dy, X1.DIR, X1.DC, X1.DD; addB = lambda a, b: tuple(x + y for x, y in zip(a, b)); one = reB(1, 1)


zB = reB(0, 0)


def shq(Rs, a):
    o = []
    for j in range(len(Rs)):
        s = Rs[j]
        for i in range(j + 1, len(Rs)): c = math.comb(i, j) * a ** (i - j); s = addB(s, m(reB(c, c), Rs[i]))
        o.append(s)
    return o


ladd = lambda P, Q: [addB(P[i] if i < len(P) else zB, Q[i] if i < len(Q) else zB) for i in range(max(len(P), len(Q)))]
lmul = lambda q, P: [m(q, x) for x in P]
negs = lambda Rs: [neg(x) for x in Rs]


WR = [None]


def lab(r0, r1, T1, R, n, a=Fr(0)):
    g = lambda s, k: shq([R['%s%d' % (s, q)] for q in range(k)], a); Y = X1.YOf(T1, r0, r1, n); w1 = sub(R['cl'], m(R['Ut'], Y)); e = m(m(X1.COf(r0, r1, n), reB(Fr(1, 3), Fr(1, 3))), w1); e3 = m(m(e, e), e); W = lmul(e3, g('Z', 4)); WR[0] = lmul(m(m(w1, w1), w1), g('Z', 4)) if n < 2 else None
    if 'U0' not in R: return Y, W, None
    om = EB.omB(r0, r1, n); ov = m(om, w1); GG = ladd(g('ap', 3), negs(lmul(EB.rzB(r0, r1, n), g('am', 3))))
    return Y, W, (lmul(ov, g('U', 4)), lmul(ov, g('V', 4)), lmul(Y, GG), ladd(lmul(reB(1 + r0, 1 + r1), GG), negs(lmul(om, g('bg', 3)))), lmul(om, ladd(lmul(w1, g('bl', 2)), lmul(sub(one, Y), g('bb', 3)))))


plo = lambda c, d, Rs, dl: reLo(c, d, Rs[0]) + sum(min(reLo(c, d, x), 0) * dl ** (j + 1) for j, x in enumerate(Rs[1:]))
lo = lambda R: np.minimum(DC * float(R[0]), DC * float(R[1])) + np.minimum(-DD * float(R[2]), -DD * float(R[3]))
los = lambda Rs, dl: lo(Rs[0]) + sum(np.minimum(lo(x), 0) * float(dl) ** (j + 1) for j, x in enumerate(Rs[1:]))
mg = lambda R: math.hypot(max(abs(float(R[0])), abs(float(R[1]))), max(abs(float(R[2])), abs(float(R[3]))))
mgs = lambda Rs, dl: max(1e-300, sum(mg(x) * float(dl) ** q for q, x in enumerate(Rs)))


def okF(r0, a, b, Y, W, c, d): w, y = plo(c, d, W, b - a), reLo(c, d, Y); return c > 0 and w > 0 and (y >= 0 or b * 27 * y ** 4 < 256 * w * (c * (1 + r0)) ** 3)


def ok1(r1, b, w1, y1, c1, ta):
    return ta > 0 and w1 > 0 and (y1 + min(c1, 0) * (1 + r1) * ta >= 0 or w1 + b * ta ** 3 * (min(y1, 0) + min(c1, 0) * (1 + r1) * ta) > 0)


def okG(r1, a, b, Y, W, Q, c1, d1, tt, c3, d3, U, c4, d4, first_=None):
    t0, t1, t2, Gm, G2 = Q; dl = b - a
    return (tt > 0 and first_ if first_ is not None else ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, tt)) and c3 >= 0 and reLo(c3, d3, Y) > 0 and U >= 0 and plo(c3, d3, W, dl) + U * reLo(c3, d3, Y) >= 0 and plo(c4, d4, negs(t1), dl) >= 0 and plo(c4, d4, t0, dl) + U / tt * min(plo(c4, d4, negs(t2), dl), 0) + U * (min(plo(c4, d4, negs(Gm), dl), 0) + b * min(plo(c4, d4, G2, dl), 0)) > 0


def okH(r0, r1, a, b, Y, W, Q, c1, d1, ta, c5, d5, tb, c4, d4, first_=None):
    t0, t1, t2, Gm, G2 = Q; dl = b - a; k = c5 * (1 + r0) * tb + reLo(c5, d5, Y); f = lambda q, u, v: q * u if q >= 0 else q * v
    return tb > 0 and a > 0 and (ta > 0 and first_ if first_ is not None else ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, ta)) and c5 >= 0 and k > 0 and plo(c5, d5, W, dl) + a * tb ** 3 * k > 0 and (tb <= ta or plo(c4, d4, t0, dl) + f(plo(c4, d4, negs(t1), dl), ta, tb) + f(plo(c4, d4, negs(t2), dl), a * ta ** 2, b * tb ** 2) + f(plo(c4, d4, negs(Gm), dl), a * ta ** 3, b * tb ** 3) + f(plo(c4, d4, G2, dl), a ** 2 * ta ** 3, b ** 2 * tb ** 3) > 0)


def first(w, y, r1, b):
    f1 = float(1 + r1); cm = np.minimum(DC, 0); fb = float(b)
    with np.errstate(all='ignore'):
        A1 = np.where((w > 0) & (y >= 0), np.where(cm < 0, y / (np.maximum(-cm, 1e-300) * f1), 1e12), 0.); lo_, hi = np.full_like(w, 1e-12), np.full_like(w, 1e12)
        for _ in range(90): md = np.sqrt(lo_ * hi); g = (w > 0) & (w * .999 + fb * CUBE_(md) * (np.minimum(y, 0) + cm * f1 * md) > 0); lo_, hi = np.where(g, md, lo_), np.where(g, hi, md)
    return np.where(w > 0, np.maximum(A1, np.where(lo_ > 1.1e-12, lo_, 0)), -1.) * .9999


def last(w, y, r0, a):
    f0 = float(1 + r0); fa = float(a)
    with np.errstate(all='ignore'):
        lo_, hi = np.full_like(w, 1e-12), np.full_like(w, 1e13)
        for _ in range(95): md = np.sqrt(lo_ * hi); k = DC * f0 * md + y; g = (DC >= 0) & (k > 1e-12 * abs(y)) & (w * np.where(w < 0, 1.001, 1) + fa * CUBE_(md) * k > 0); lo_, hi = np.where(g, lo_, md), np.where(g, md, hi)
    return np.where(hi < 1e12, hi * 1.000001, 1e300)


NOT = os.environ.get('NOT') == '1'; UP = Fr(2 ** 15 + 1, 2 ** 15)
mg2 = lambda R: max(R[0] ** 2, R[1] ** 2) + max(R[2] ** 2, R[3] ** 2)


WHY_ = ['']


def up(x): return dy(float(x) * (1 + 1e-9) + 1e-200, 40, True)


def tco(r0, r1, a, b, T1, R, n):
    Y = X1.YOf(T1, r0, r1, n); w1 = sub(R['cl'], m(R['Ut'], Y)); e = m(m(X1.COf(r0, r1, n), reB(Fr(1, 3), Fr(1, 3))), w1); om = EB.omB(r0, r1, n); ov = m(om, w1)
    return m(m(m(e, e), e), R['zl']), m(ov, R['ul']), m(ov, R['vl']), sub(R['gp'], m(EB.rzB(r0, r1, n), R['gm'])), m(m(om, R['g3']), addB(R['bt0'], m(reB(a, b), R['bt1'])))


def G2B(Q, dl): o = Q[4][0]; [o := addB(o, m(reB(0, dl ** (j + 1)), x)) for j, x in enumerate(Q[4][1:])]; return o


def okT(r1, b, Y, V, g2, c, d, y0, z1, e0, e1, c2, d2, m1, m0, y1, m2, m4, ta):
    om0, A0, A1, sg, B = V; k = (1 + r1) * ta
    C_ = [(lambda: ta > 0)(), (lambda: y0 > 0)(), (lambda: min(z1, e0, e1, m1, m0, m2, m4) >= 0)(), (lambda: c * c + d * d <= 1)(), (lambda: c2 * c2 + d2 * d2 <= 1)(), (lambda: reLo(c, d, Y) + min(c, 0) * k >= y0)(), (lambda: mg2(om0) <= (z1 * y0) ** 2)(), (lambda: z1 * b ** 2 <= e0 ** 3)(), (lambda: z1 ** 2 * b <= e1 ** 3)(), (lambda: mg2(A1) <= m1 ** 2)(), (lambda: mg2(sg) <= m0 ** 2)(), (lambda: y1 >= k)(), (lambda: mg2(Y) <= (y1 - k) ** 2)(), (lambda: mg2(B) <= m2 ** 2)(), (lambda: mg2(g2) <= m4 ** 2)(), (lambda: reLo(c2, d2, A0) > ta * m1 + m0 * e0 * ta * y1 + m2 * e1 * ta + b * z1 * m4)()]; WHY_[0] = 'T' + ','.join(str(q) for q, x in enumerate(C_) if not x); return all(C_)


def findT(r1, b, Y, V, g2, cap=1e12):
    om0, A0, A1, sg, B = V; f1, fb = float(1 + r1), float(b); y = lo(Y); cm = np.minimum(DC, 0); u = lo(A0); l = int(np.argmax(u)); M0, M1, MS, MB, MG, MY = (math.sqrt(float(mg2(x))) for x in (om0, A1, sg, B, g2, Y))
    if u[l] <= 0: return None, 'T: A0 %.2f' % (float(u[l]) / max(1e-300, math.sqrt(float(mg2(A0)))))
    def h(t):
        k = y + cm * f1 * t; i = int(np.argmax(k))
        if k[i] <= 0: return None
        z1 = M0 / k[i]; e0, e1 = (z1 * fb ** 2) ** (1 / 3), (z1 ** 2 * fb) ** (1 / 3); q_ = (t * M1, MS * e0 * t * (MY + f1 * t), MB * e1 * t, fb * z1 * MG); return (i, k[i], z1, e0, e1, q_) if sum(q_) < .998 * u[l] else None
    a_, b_ = 1e-9, cap
    if h(a_) is None: k = y + cm * f1 * a_; i = int(np.argmax(k)); return None, 'T: y0 %.3g A0 %.3g om0 %.3g A1 %.3g sg %.3g B %.3g G2 %.3g' % (k[i], u[l], M0, M1, MS, MB, MG)
    if h(b_) is not None: a_ = b_
    else:
        for _ in range(70): c_ = math.sqrt(a_ * b_); a_, b_ = (c_, b_) if h(c_) is not None else (a_, c_)
    ta = dy(a_ * .998, 40); i, k, z1, e0, e1, q_ = h(float(ta)); sc = lambda v: tuple(x / max(Fr(1), v[0] ** 2 + v[1] ** 2) for x in v)
    c, d = sc(DIR[i]); c2, d2 = sc(DIR[l]); y0 = dy(float(reLo(c, d, Y) + min(c, 0) * (1 + r1) * ta) * (1 - 1e-9), 40); z1 = up(M0 / float(y0)); e0, e1 = up(float(z1 * b ** 2) ** (1 / 3)), up(float(z1 ** 2 * b) ** (1 / 3)); z = (c, d, y0, z1, e0, e1, c2, d2, up(M1), up(MS), up(MY + float((1 + r1) * ta)), up(MB), up(MG))
    return ((z, ta), None) if okT(r1, b, Y, V, g2, *z, ta) else (None, 'T: not exact (%s) at ta %.3g' % (WHY_[0], float(ta)))


def midE(a, b, ta, tb, V, g2, KB):
    om0, A0, A1, sg, B = V; nB = reB(a, b); return addB(m(m(m(KB, KB), KB), sub(A0, m(reB(ta, tb), A1))), m(m(nB, reB(ta ** 3, tb ** 3)), addB(m(B, KB), m(nB, g2))))


def okV(r0, r1, a, b, Y, V, g2, KB, hd, cK, dK, k, kU, mo, tc, tb, c4, d4):
    om0, A0, A1, sg, B = V; m1, m0, m2, m4, ta = hd[8], hd[9], hd[11], hd[12], hd[13]; y = mg2(Y); f = lambda t, r: (1 + r) * t
    yu = hd[10] - (1 + r1) * ta; v2 = tb <= ta or (ta <= tc <= tb and (tc == ta or a * ta ** 3 * (reLo(hd[0], hd[1], Y) + min(hd[0], 0) * (1 + r1) * tc) > mo * kU ** 3) and c4 * c4 + d4 * d4 <= 1 and reLo(c4, d4, midE(a, b, tc, tb, V, g2, KB)) * tc > m0 * mo * kU ** 5)
    C_ = [(a > 0), (k > 0), (tb > 0), (tb <= max(ta, tb)), (okT(r1, b, Y, V, g2, *hd)), (cK * cK + dK * dK <= 1), (reLo(cK, dK, KB) >= k), (mg2(KB) <= kU ** 2), (mg2(om0) <= mo ** 2), (yu >= 0 and yu * yu >= y), ((1 + r0) * tb >= yu), (tb ** 3 * ((1 + r0) * tb - yu) * a > mo * kU ** 3), (v2)]; WHY_[0] = 'V' + ','.join(str(q) for q, x in enumerate(C_) if not x) + ' ' + WHY_[0]; return all(C_)


def testV(r0, r1, a, b, Y, V, g2, KB):
    if a <= 0: return None, 'V: n from 0'
    u = lo(KB); i = int(np.argmax(u))
    if u[i] <= 0: return None, 'V: K %.2f' % (float(u[i]) / max(1e-300, math.sqrt(float(mg2(KB)))))
    tT, wT = findT(r1, b, Y, V, g2, 1e6)
    if tT is None: return None, 'V: ' + wT
    hd = tT[0] + (tT[1],); ta = tT[1]; sc = lambda v: tuple(x / max(Fr(1), v[0] ** 2 + v[1] ** 2) for x in v); cK, dK = sc(DIR[i]); k = dy(float(reLo(cK, dK, KB)) * (1 - 1e-9), 40); kU, mo = up(math.sqrt(float(mg2(KB)))), up(math.sqrt(float(mg2(V[0])))); yu = float(hd[10] - (1 + r1) * ta); f0 = float(1 + r0); rhs = float(mo) * float(kU) ** 3 / float(a)
    lo_, hi = yu / f0, max(2 * yu / f0, 1.) + (rhs / f0) ** .25 * 2
    for _ in range(80): md = (lo_ + hi) / 2; lo_, hi = (lo_, md) if md ** 3 * (f0 * md - yu) > rhs * 1.000001 else (md, hi)
    tb = max(ta, dy(hi * (1 + 1e-7), 60, True)); tc = ta
    if tb > ta:
        cm = float(min(hd[0], 0) * (1 + r1)); ry = float(reLo(hd[0], hd[1], Y)); nd = rhs * 1.00001 / float(ta) ** 3
        if cm < 0 and (ry - nd) / -cm > float(ta): tc = max(ta, dy((ry - nd) / -cm * (1 - 1e-7), 60))
    E_ = midE(a, b, tc, tb, V, g2, KB); w = lo(E_); l = int(np.argmax(w)); c4, d4 = sc(DIR[l]); z = (cK, dK, k, kU, mo, tc, tb, c4, d4)
    if okV(r0, r1, a, b, Y, V, g2, KB, hd, *z): return ('V',) + hd + z, None
    return None, 'V: (' + WHY_[0] + ') E %.2f small %.2g k/n %.2g ta %.3g tc %.4g tb %.4g' % (w[l] / math.sqrt(float(mg2(E_))), float(hd[9] * mo * kU ** 5 / tc) / math.sqrt(float(mg2(E_))), float(k) / float(b), float(ta), float(tc), float(tb))


NOV = os.environ.get('NOV') == '1'


def testGH(r0, r1, a, b, Y, W, Q, V=None):
    dl = b - a; w, y = los(W, dl), lo(Y); t0, t1, t2, Gm, G2 = Q; g = lambda Rs: los(Rs, dl); fst = first(w, y, r1, b); i = int(np.argmax(fst))
    tT, wT = findT(r1, b, Y, V, G2B(Q, dl)) if V is not None and not NOT else (None, '')
    if fst[i] <= 1e-11 and tT is None: return None, 'first piece (W %.2f) %s' % (np.max(w / mgs(W, dl)), wT)
    t_ = dy(NEAR_(min(fst[i], 1e12)), 60) if fst[i] > 1e-11 else Fr(0); useT = tT is not None and tT[1] > t_; t_ = tT[1] if useT else t_; hd = tT[0] + (t_,) if useT else tuple(DIR[i]) + (t_,); ot = okT if useT else None; b0, b1, b2, b3, b4 = g(t0), g(negs(t1)), g(negs(t2)), g(negs(Gm)), g(G2); why = ''
    with np.errstate(all='ignore'): u = np.where((DC >= 0) & (y > 0), np.maximum(-w, 0) / np.maximum(y, 1e-300), 1e300); j = int(np.argmin(u))
    if a > 0:
        lst = last(w, y, r0, a); k = int(np.argmin(lst))
        if lst[k] < 1e12:
            tb_ = dy(NEAR_(lst[k]), 60, True); ta, tB, fa, fb = float(t_), float(tb_), float(a), float(b); f = lambda q, x, z: np.where(q >= 0, q * x, q * z); s = b0 + f(b1, ta, tB) + f(b2, fa * ta ** 2, fb * tB ** 2) + f(b3, fa * ta ** 3, fb * tB ** 3) + f(b4, fa ** 2 * ta ** 3, fb ** 2 * tB ** 3); l = int(np.argmax(s))
            if s[l] > 0 or tB <= ta:
                z = tuple(DIR[k]) + (tb_,) + tuple(DIR[l])
                if okH(r0, r1, a, b, Y, W, Q, None if useT else hd[0], None if useT else hd[1], t_, *z, first_=okT(r1, b, Y, V, G2B(Q, dl), *hd) if useT else None): return ('HT' if useT else 'H',) + hd + z, None
            sz = mgs(t0, dl) + mgs(t1, dl) * tB + mgs(t2, dl) * fb * tB ** 2 + mgs(Gm, dl) * fb * tB ** 3 + mgs(G2, dl) * fb ** 2 * tB ** 3; why += 'H %.3f at %.3g .. %.3g' % (np.max(s) / sz, ta, tB)
    if u[j] < 1e300:
        U = dy(u[j] * 1.001 + 1e-60, 90, True); s = b0 + float(U / t_) * np.minimum(b2, 0) + float(U) * (np.minimum(b3, 0) + float(b) * np.minimum(b4, 0)); s = np.where(b1 >= 0, s, -1.); l = int(np.argmax(s))
        if s[l] > 0:
            z = tuple(DIR[j]) + (U,) + tuple(DIR[l])
            if okG(r1, a, b, Y, W, Q, None if useT else hd[0], None if useT else hd[1], t_, *z, first_=okT(r1, b, Y, V, G2B(Q, dl), *hd) if useT else None): return ('GT' if useT else 'G',) + hd + z, None
        why += ' G4 t0 & -t1 %.2f' % np.max(np.minimum(b0 / mgs(t0, dl), b1 / mgs(t1, dl)))
    return None, why + (' ta %.3g%s %s' % (float(t_), 'T' if useT else '', wT or ''))


def label1(r0, r1, a, b, T1, R, n):
    Y, W, Q = lab(r0, r1, T1, R, n, a); dl = b - a; w, y = los(W, dl), lo(Y); k = DC * float(1 + r0); sz = mgs(W, dl)
    if WR[0] is not None:
        for e in (1, -1):
            if plo(Fr(0), Fr(e), WR[0], dl) > 0: return ('R', Fr(e)), Y, W, Q
    with np.errstate(all='ignore'): v = np.where((DC > 0) & (w > 0) & ((y >= 0) | (float(b) * 27 * y ** 4 * 1.0001 < 256 * w * k ** 3)), w / sz, -1.)
    i = int(np.argmax(v))
    if v[i] > 0 and okF(r0, a, b, Y, W, *DIR[i]): return ('F',) + tuple(DIR[i]), Y, W, Q
    for e in (1, -1):
        if plo(Fr(0), Fr(e), W, dl) > 0:
            for kk in range(8, 72, 8):
                if okF(r0, a, b, Y, W, Fr(1, 2 ** kk), Fr(e)): return ('F', Fr(1, 2 ** kk), Fr(e)), Y, W, Q
    if Q is None: return None, 'F (W %.2f)' % (np.max(w) / sz), Y, W
    VV = tco(r0, r1, a, b, T1, R, n) if 'zl' in R else None; wV = ''
    if VV is not None and not NOV:
        g, wV = testV(r0, r1, a, b, Y, VV, G2B(Q, b - a), addB(R['K0'], m(reB(a, b), R['k1'])))
        if g is not None: return g, Y, W, Q
    g, why = testGH(r0, r1, a, b, Y, W, Q, VV); why = (wV or '') + ' | ' + (why or ''); return (g, Y, W, Q) if g is not None else (None, 'W %.2f; %s' % (np.max(w) / sz, why), Y, W)


MAXP = int(os.environ.get('MAXPIECES', '40'))
PP, M_, A_, N_ = IRB.PP, IRB.ml, IRB.ad, IRB.ng; re_ = lambda a: (a[0], a[1], 0, 0); im_ = lambda a: (a[2], a[3], 0, 0); cst = lambda k: (k * PP, k * PP, 0, 0); LASTP = [None]


def horn(Rs, a, dl):
    r = (0, 0, 0, 0)
    for G_ in reversed(shq(Rs, a)): r = A_(IRB.toP(G_), M_((0, dl, 0, 0), r))
    return r


def testPH(a, b, T1, R, n):
    if a <= 0 or n < 2 or 'am0' not in R: return None
    r = Fr(1); g = lambda s, k: [R['%s%d' % (s, q)] for q in range(k)]; dl = IRB.ce(int((b - a) * PP * PP) + PP); Y = X1.YOf(T1, r, r, n); w1 = sub(R['cl'], m(R['Ut'], Y)); e = IRB.toP(m(m(X1.COf(r, r, n), reB(Fr(1, 3), Fr(1, 3))), w1)); W = M_(M_(M_(e, e), e), horn(g('Z', 4), a, dl)); s2 = max(W[1], -W[0]) ** 2 + max(W[3], -W[2]) ** 2
    x1 = (math.sqrt(float(Fr(s2, PP * PP)) / 8) / float(a)) ** (1 / 3) * (1 + 1e-6) + 1e-60
    if x1 > 4: LASTP[0] = 'X1 %.2g' % x1; return None
    x1 = dy(x1, 40, True)
    if not 8 * (a * x1 ** 3) ** 2 > Fr(s2, PP * PP): return None
    Z_, AM, BG, BL, BB = IRB.toP(EB.rzB(r, r, n)), horn(g('am', 3), a, dl), horn(g('bg', 3), a, dl), horn(g('bl', 2), a, dl), horn(g('bb', 3), a, dl); N = (int(a * PP), int(b * PP) + 1, 0, 0); X = (0, int(x1 * PP), 0, 0); cl, Ut = IRB.toP(R['cl']), IRB.toP(R['Ut'])
    q = re_(M_(IRB.cI(Z_), AM)); Ga = A_(q, q); T_ = A_(im_(Z_), im_(Z_)); Aa = A_(A_(Ga, Ga), N_(M_(T_, A_(im_(BG), M_(N, A_(M_(re_(cl), im_(BL)), im_(BB))))))); G_ = A_(Ga, M_(X, M_(M_(T_, N), A_(M_(re_(Ut), im_(BL)), im_(BB)))))
    P_ = A_(M_(M_(G_, G_), A_(M_(cst(24), Aa), N_(M_(cst(16), G_)))), M_(M_(M_(X, X), M_(Aa, Aa)), A_(M_(cst(6), G_), N_(Aa)))); LASTP[0] = 'X1 %.2g Phi %.3g..%.3g' % (float(x1), float(Fr(P_[0], PP)), float(Fr(P_[1], PP)))
    return ('R', x1) if P_[0] > 0 or P_[1] < 0 else None


def testP0(a, b, T1, R, n):
    if n < 2 or 'am0' not in R: return None
    r = Fr(1); g = lambda s, k: [R['%s%d' % (s, q)] for q in range(k)]; dl = IRB.ce(int((b - a) * PP * PP) + PP); Y = X1.YOf(T1, r, r, n); w1 = sub(R['cl'], m(R['Ut'], Y)); e = IRB.toP(m(m(X1.COf(r, r, n), reB(Fr(1, 3), Fr(1, 3))), w1)); W = M_(M_(M_(e, e), e), horn(g('Z', 4), a, dl)); s2 = Fr(max(W[1], -W[0]) ** 2 + max(W[3], -W[2]) ** 2, PP * PP); eta = (float(b) ** 6 * float(s2) / 4) ** .125 * (1 + 1e-6) + 1e-70
    if eta > 1e3: LASTP[0] = 'eta %.2g' % eta; return None
    eta = dy(eta, 60, True)
    if not b ** 6 * s2 <= 4 * eta ** 8: return None
    Z_, AM, BG, BL, BB = IRB.toP(EB.rzB(r, r, n)), horn(g('am', 3), a, dl), horn(g('bg', 3), a, dl), horn(g('bl', 2), a, dl), horn(g('bb', 3), a, dl); N = (int(a * PP), int(b * PP) + 1, 0, 0); H_ = (0, int(eta * PP) + 1, 0, 0); cl, Ut = IRB.toP(R['cl']), IRB.toP(R['Ut'])
    q = re_(M_(IRB.cI(Z_), AM)); Ga = A_(q, q); T_ = A_(im_(Z_), im_(Z_)); Aa = A_(A_(Ga, Ga), N_(M_(T_, A_(im_(BG), M_(N, A_(M_(re_(cl), im_(BL)), im_(BB))))))); G_ = A_(Ga, M_(H_, M_(T_, A_(M_(re_(Ut), im_(BL)), im_(BB)))))
    U_ = A_(M_(cst(24), Aa), N_(M_(cst(16), G_))); V_ = A_(M_(cst(6), G_), N_(Aa)); ok = (G_[0] > 0 or G_[1] < 0) and ((U_[0] > 0 and V_[0] >= 0) or (U_[1] < 0 and V_[1] <= 0)); LASTP[0] = 'P0 %s eta %.2g gam %.3g..%.3g G %.3g..%.3g A %.3g..%.3g' % ((ok, float(eta)) + tuple(float(Fr(x, PP)) for x in Ga[:2] + G_[:2] + Aa[:2]))
    if ok: return ('R', eta)
    if 'zl' not in R or not (V_[0] >= 0 or V_[1] <= 0): return None
    Vt = tco(r, r, a, b, T1, R, n); Q = lab(r, r, T1, R, n, a)[2]; tT, wT = findT(r, b, Y, Vt, G2B(Q, b - a))
    if tT is None: LASTP[0] += ' ' + str(wT); return None
    hd, ta = tT; x = int(ta * PP); x = (x, x, 0, 0); P_ = A_(M_(M_(G_, G_), U_), M_(M_(M_(x, x), M_(Aa, Aa)), V_)); ok = (P_[0] > 0 and V_[0] >= 0) or (P_[1] < 0 and V_[1] <= 0); LASTP[0] += ' T ta %.3g Phi(ta) %.3g..%.3g %s' % (float(ta), float(Fr(P_[0], PP)), float(Fr(P_[1], PP)), ok)
    return ('GT',) + tuple(hd) + (ta, Fr(0), Fr(0), eta, Fr(0), Fr(0)) if ok else None


def label(r0, r1, n0, n1, T1, R, n):
    o = []; st = [(n0, n1)]; why = ''
    while st:
        a, b = st.pop(); g = testPH(a, b, T1, R, n) or testP0(a, b, T1, R, n); x = (g,) if g else label1(r0, r1, a, b, T1, R, n)
        if x[0]: o.append((b, x[0])); continue
        if len(o) + len(st) + 2 > MAXP or b - a < Fr(1, 2 ** 60): return None, '%d pieces, at %.1e .. %.1e: %s (%s)' % (len(o), float(a), float(b), x[1], LASTP[0]), x[2], x[3]
        c = b / 8 if a == 0 else dy(math.sqrt(float(a) * float(b)), 70) if b > 2 * a else (a + b) / 2; c = c if a < c < b else (a + b) / 2; st.append((c, b)); st.append((a, c))
    return tuple(o), None, None, None


NOROT = os.environ.get('NOROT') == '1'


def nrange(K, O, rg, reg, ex):
    t = E7.E_tget(O, rg, reg); d = [T.digits(K, t[0]), T.digits(K, t[1])]; e = [int(t[0].e), int(t[1].e)]; k0 = next(k for k in d[0] if not any(k)); c = [d[0][k0], d[1][k0]]; ab = [(d[0][k], d[1][k]) for k in d[0] if k != k0]; sc = Fr(2) ** (-ex) / Fr(2 ** K.S); Q_ = 2 ** 20
    fa, fb = np.array([float(a) for a, _ in ab]), np.array([float(b) for _, b in ab]); cand = [0.] + [x for x in (fa[i] / fb[i] for i in range(len(fa)) if fb[i]) if abs(x) < 1e6]
    f = lambda t_, s_: s_ * (float(c[0]) - t_ * float(c[1])) + np.sum(np.abs(fa - t_ * fb)) + e[0] + abs(t_) * e[1]
    o = []
    for s_ in (1, -1):
        tb = min(cand, key=lambda x: f(x, s_)); p = round(tb * Q_); v = Q_ * s_ * c[0] - s_ * p * c[1] + sum(abs(Q_ * a - p * b) for a, b in ab) + Q_ * e[0] + abs(p) * e[1]; o.append((s_ * Fr(v, Q_) * sc, Fr(p, Q_)))
    return o[1][0], o[0][0], o[1][1], o[0][1]


LASTN = [None]; LASTD = [None]; N0 = [0]; BEL = [0]; IRN = ['A', 'B', 'e', 'f', 'i2', 'i3', 'y2', 'y3', 'd12', 'd13', 'd23']; NM.update(A=0, B=1, e=4, f=5)


def two(K, O, st, ref, rg, kins, pl, pu):
    s2 = [dict(slot=184 + i, kind='ce', x=['mul', ['cst', 2 ** 80, p * 2 ** 60], ['var', 67]]) for i, p in enumerate((pl, pu))]; Z.EL.run_pt(s2, ref); gr = Z.GR.grade_lean(st + s2, 9, ref, ix={i: 0 for i in range(9)}); k2, regof = Z.KC.compile_prog(gr['gsteps'], 9); n = len(kins); assert k2[:n] == kins
    rg = list(rg)
    for x in k2[n:]: rg.append(Z.TW.MK.base_step(O, rg[:9], rg, tuple(x)))
    return gr, rg, regof


def detw(K, O, rg, regof, gr, R, nq):
    def wid(R_): IRB.WID[0] = 0.; IRB.irB0(*[R_[n] for n in ('i2', 'i3', 'e', 'f', 'd12', 'd13', 'd23', 'y2', 'y3')], R_['A'][0], R_['A'][1], R_['B'][0], R_['B'][1], max(Fr(nq[1]), Fr(1, 2 ** 200))); return IRB.WID[0]
    o = []
    f0 = wid(R)
    for ax in range(3):
        R_ = {}
        for n in IRN:
            l = E7.lin3(K, O, rg, regof[NM[n]])[1 + ax]; c0 = E7.lin3(K, O, rg, regof[NM[n]])[0]; r = R[n]; mr, mi = (r[0] + r[1]) / 2, (r[2] + r[3]) / 2; sc = (abs(complex(float(mr), float(mi))) / abs(c0)) if c0 else 0.; a, b = Fr(abs(l.real) * sc), Fr(abs(l.imag) * sc); hr, hi = max((r[1] - r[0]) / 2 - a, Fr(0)), max((r[3] - r[2]) / 2 - b, Fr(0)); R_[n] = (mr - hr, mr + hr, mi - hi, mi + hi)
        o.append(max(0., f0 - wid(R_)) + 1e-30)
    return o


def onerun(K, O, e9, sg, sb, on):
    st = PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None
    wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))
    if not f: inv = {v: k for k, v in (regof.items() if isinstance(regof, dict) else enumerate(regof))}; return 'division %s' % next((n for n, k in NM.items() if k == inv.get(ff[2])), '?'), 'division', wt(ff[2]), None, None
    first = sb is None; R, H = {}, {}
    for n in RF + (RS + RT if on else []) + (['os', 'ra'] if first else []) + IRN: k = NM[n]; r, H[k] = E8.rect(K, O, gr, regof, rg, k); R[n] = tuple(Fr(x) for x in r)
    D = dict(exl=[int(v) for v in gr['exlist']], shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H], slots=list(H))
    if first:
        r = R['os']
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if not (no0(R['nD']) and no0(R['SD']) and no0(R['dt']) and no0(R['D53'])): return 'division nD / SD / dt / D53 row', 'division', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
    nq = R['nq']; r0, r1 = sb[0] ** 2, sb[1] ** 2
    if not NOROT:
        a_, b_, tL_, tU_ = nrange(K, O, rg, regof[NM['nq']], int(gr['exlist'][NM['nq']])); gr2, rg2, ro2 = two(K, O, st, ref, rg, kins, int(tL_ * 2 ** 20), int(tU_ * 2 ** 20)); w1_, h1_ = E8.rect(K, O, gr2, ro2, rg2, 184); w2_, h2_ = E8.rect(K, O, gr2, ro2, rg2, 185); a_, b_ = Fr(w1_[0]), Fr(w2_[1]); D.update(exl=[int(v) for v in gr2['exlist']], shs=[int(x) for x in gr2['shs']], rows=D['rows'] + [(int(ro2[k_]),) + tuple(int(x) for x in h_) for k_, h_ in ((184, h1_), (185, h2_))], slots=D['slots'] + [184, 185]); LASTN[0] = tuple(float(x) for x in (nq[0], nq[1], a_, b_, tL_, tU_)); nq = (max(nq[0], a_), min(nq[1], b_)) + nq[2:]
        if nq[0] > nq[1]: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb, rot=(tL_, tU_)), R
        D['rot'] = (tL_, tU_)
    if nq[2] > 0 or nq[3] < 0 or nq[1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    IA_ = (R['i2'], R['i3'], R['e'], R['f'], R['d12'], R['d13'], R['d23'], R['y2'], R['y3'], R['A'][0], R['A'][1], R['B'][0], R['B'][1]); ok_, wd_ = IRB.irB(*IA_, 1 / Fr(nq[1]), 1 / Fr(nq[0])) if nq[0] > 0 else (False, 'n from %.2g' % float(nq[0]))
    if not ok_: ok_, w0_ = IRB.irB0(*IA_, Fr(nq[1])); wd_ += ' | ' + w0_; N0[0] += bool(ok_)
    LASTD[0] = wd_
    if not ok_: return 'real masses: ' + wd_, 'det', detw(K, O, rg, regof, gr, R, nq), None, R
    if sb[1] < 1: BEL[0] += 1; return None, 'below', None, dict(D, kind='EF', T=dict(yl=0, yh=0, xl=0, xh=0, wl=0, wh=0), d=[], sb=sb), R
    r0 = r1 = Fr(1); T1 = X1.rootsT(r0, r1)
    if not X1.rtOK(T1, r0, r1): return 'roots', 'roots', None, None, R
    d = [(), ()]
    for n in range(2, 6):
        t = label(r0, r1, max(Fr(0), nq[0]), nq[1], T1, R, n)
        if t[0] is None: return 'label %d %s' % (n, t[1]), 'label', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
        d.append(t[0])
    return None, 'EF', None, dict(D, kind='EF', T=T1, d=d, sb=sb), R


TV = ('GT', 'HT', 'V')


def runtextV(D):
    tt = any(t_[0] in TV for L_ in D.get('d', []) for _, t_ in L_); no = {NM[k] for k in RT}; exn = D['slots']; rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r, k in zip(D['rows'], exn) if tt or k not in no); pl, pu = (int(x * 2 ** 20) for x in D.get('rot', (0, 0)))
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, tt := false, pl := %s, pu := %s, d := [] }' % (il(D['exl']), il(D['shs']), rows, zz(pl), zz(pu))
    return '{ exL := %s, shs := %s, rows := %s, T := { %s }, tt := %s, pl := %s, pu := %s, d := [%s] }' % (il(D['exl']), il(D['shs']), rows, ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), 'true' if tt else 'false', zz(pl), zz(pu), ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q(e_), t[0], ' '.join('(%s)' % q(x) for x in t[1:])) for e_, t in L_) for L_ in D['d']))


def runtext(D):
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, d := [] }' % (il(D['exl']), il(D['shs']), rows)
    return '{ exL := %s, shs := %s, rows := %s, T := { %s }, d := [%s] }' % (il(D['exl']), il(D['shs']), rows, ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q(e_), t[0], ' '.join('(%s)' % q(x) for x in t[1:])) for e_, t in L_) for L_ in D['d']))


def leaf1(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None, True)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab_ = [int(x) for x in LW.lawLbl(R['ra'], EM.ryof(R['ra'], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, True, D)]; new = any(t_[0] == 'R' for L_ in D.get('d', []) for _, t_ in L_)
    for ch in lab_:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: return None, 'law %d' % ch, [.1, .1, 1]
        if any(k == ch & 5 for k, _, _ in subs): continue
        f9 = list(e9)
        if ch & 4: f9[2] = T.cneg(f9[2])
        if ch & 1: f9[3] = T.cneg(f9[3])
        on_ = not (ch & 4); why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh), on_)
        if why is not None and not on_ and why.startswith('label'): w1_ = why; on_ = new = True; why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh), True); why = why and why + ' (first equation alone: %s)' % w1_[:60]
        if why is not None: return None, 'choice %d: %s' % (ch, why), w or [1, 1, 1]
        new = new or any(t_[0] == 'R' for L_ in D2.get('d', []) for _, t_ in L_); subs.append((ch & 5, on_, D2)); how += '+%d%s' % (ch & 5, 'q' if on_ and ch & 4 else '')
    if not NOROT: return ['V', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s, %s)' % (k, 'true' if o_ else 'false', runtextV(D)) for k, o_, D in subs))], how + ' ' + ' '.join(''.join(z_[1][0] for z_ in L_) for L_ in D.get('d', [])), None
    return ['Q' if new else 'P', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join(('(%d, %s, %s)' % (k, 'true' if o_ else 'false', runtext(D)) if new else '(%d, %s)' % (k, runtext(D))) for k, o_, D in subs))], how + ' ' + ' '.join(''.join(z_[1][0] for z_ in L_) for L_ in D.get('d', [])) + (' T' if any(t_[0] in ('GT', 'HT', 'V') for _, _, D_ in subs for L_ in D_.get('d', []) for _, t_ in L_) else ''), None



def leaf(KM, K, O, env, path, sg):
    global NOT, NOV, NOROT, MAXP
    NOT = NOV = NOROT = False; MAXP = 40; r = leaf1(KM, K, O, env, path, sg); return (['L', r[0][1]],) + tuple(r[1:]) if r[0] else (None, str(r[1])[:260], r[2])


def leaf_all(KM, K, O, env, path, sg):
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    return leaf(KM, K, O, env, path, sg)
