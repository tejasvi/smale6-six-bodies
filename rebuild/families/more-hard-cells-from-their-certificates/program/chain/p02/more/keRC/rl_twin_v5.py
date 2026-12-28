from portable import cube as CUBE_, near as NEAR_
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np
A = '@ROOT@/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ed_twin_v1 as ED
sys.argv = AV; EC, EB, E10, E8, E7, S, G, T, Z, X1 = ED.EC, ED.EB, ED.E10, ED.E8, ED.E7, ED.S, ED.G, ED.T, ED.Z, ED.E10.X1; EM, LW, NEVER1, q, zz, il = ED.EM, ED.LW, ED.NEVER1, E10.q, E10.zz, E10.il
J = json.load(open(next(p for p in (os.environ.get('PROGJSONP'), os.path.join(HERE, 'prog_PrgP.json'), A + 'p17/szb/ep/prog_PrgP.json') if p and os.path.exists(p)))); NM = J['names']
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


def okGS(r0, r1, a, b, Y, W, Q, c1, d1, tt, c3, d3, U, c4, d4, first_=None):
    t0, t1, t2, Gm, G2 = Q; dl = b - a; y3 = reLo(c3, d3, Y) + c3 * (1 + r0) * tt; l1 = plo(c4, d4, negs(t1), dl)
    return (tt > 0 and first_ if first_ is not None else ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, tt)) and c3 >= 0 and y3 > 0 and U >= 0 and plo(c3, d3, W, dl) + U * y3 >= 0 and l1 >= 0 and plo(c4, d4, t0, dl) + tt * l1 + U / tt * min(plo(c4, d4, negs(t2), dl), 0) + U * (min(plo(c4, d4, negs(Gm), dl), 0) + b * min(plo(c4, d4, G2, dl), 0)) > 0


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


NOV = os.environ.get('NOV') == '1'; NOGS = os.environ.get('NOGS') == '1'; GSN = [0]; NOX31 = os.environ.get('NOX31') == '1'; X31 = [0]


def testGH(r0, r1, a, b, Y, W, Q, V=None, gs=False):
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
    if gs and not NOGS and t_ > 0:
        yy = y + np.maximum(DC, 0) * float((1 + r0) * t_)
        with np.errstate(all='ignore'): u = np.where((DC >= 0) & (yy > 0), np.maximum(-w, 0) / np.maximum(yy, 1e-300), 1e300); j = int(np.argmin(u))
        if u[j] < 1e300:
            U = dy(u[j] * 1.001 + 1e-60, 90, True); s = b0 + float(t_) * b1 + float(U / t_) * np.minimum(b2, 0) + float(U) * (np.minimum(b3, 0) + float(b) * np.minimum(b4, 0)); s = np.where(b1 >= 0, s, -1.); l = int(np.argmax(s))
            if s[l] > 0:
                z = tuple(DIR[j]) + (U,) + tuple(DIR[l])
                if okGS(r0, r1, a, b, Y, W, Q, None if useT else hd[0], None if useT else hd[1], t_, *z, first_=okT(r1, b, Y, V, G2B(Q, dl), *hd) if useT else None): GSN[0] += 1; return ('GT' if useT else 'G',) + hd + z, None
            why += ' GS ta %.2g U %.2g s %.2f' % (float(t_), float(U), np.max(s) / max(1e-300, mgs(t0, dl) + float(t_) * mgs(t1, dl)))
    return None, why + (' ta %.3g%s %s' % (float(t_), 'T' if useT else '', wT or ''))


def label0(r0, r1, a, b, T1, R, n):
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
    VV = tco(r0, r1, a, b, T1, R, n) if 'ul' in R else None; wV = ''
    if VV is not None and not NOV:
        g, wV = testV(r0, r1, a, b, Y, VV, G2B(Q, b - a), addB(R['K0'], m(reB(a, b), R['k1'])))
        if g is not None: return g, Y, W, Q
    g, why = testGH(r0, r1, a, b, Y, W, Q, VV); why = (wV or '') + ' | ' + (why or ''); return (g, Y, W, Q) if g is not None else (None, 'W %.2f; %s' % (np.max(w) / sz, why), Y, W)


NOFAC = os.environ.get('NOFAC') == '1'; FAC = [False]; FACN = [0]


NOO = os.environ.get('NOO') == '1'; ON = [0]


def rowsO(r0, r1, a, b, T1, R, n):
    Y = X1.YOf(T1, r0, r1, n); w1 = sub(R['cl'], m(R['Ut'], Y)); nB = reB(a, b); KB = addB(R['K0'], m(nB, R['k1'])); K2 = m(KB, KB); K3 = m(K2, KB); A0, A1 = m(w1, R['ul']), m(w1, R['vl']); w3 = m(m(w1, w1), w1); B = m(R['g3'], addB(R['bt0'], m(nB, R['bt1'])))
    g = ladd(lmul(w1, shq([R['bl0'], R['bl1']], a)), lmul(sub(one, Y), shq([R['bb%d' % q] for q in range(3)], a))); G_ = G2B((None,) * 4 + (g,), b - a); sg = sub(R['gp'], m(EB.rzB(r0, r1, n), R['gm']))
    return Y, m(K3, A0), m(K3, A1), addB(m(B, KB), m(nB, G_)), m(sg, K2), m(K3, m(w3, R['zl'])), A0, A1, B, G_, KB


def okO(r0, r1, a, b, X_, y0, O, c2, d2, m1, mL, y1, m2, c, M, tc, tb, c4, d4):
    Y, Q0, Q1, Q2, L, W, A0, A1, B, G_, KB = X_; T_ = O * c
    C_ = [a > 0, y0 > 0, c >= 0, c2 * c2 + d2 * d2 <= 1, 1 - r0 ** 2 <= O, r1 ** 2 - 1 <= O, M <= a * y0 * c ** 3, y1 - (1 + r1) * T_ >= 0 and mg2(Y) <= (y1 - (1 + r1) * T_) ** 2, mg2(W) <= (1728 * M) ** 2, mg2(Q1) <= m1 ** 2, mg2(Q2) <= m2 ** 2, mg2(L) <= mL ** 2,
          reLo(c2, d2, Q0) > T_ * m1 + b * T_ ** 3 * m2 + mL * b * c ** 2 * O * y1,
          y0 <= Y[0] or (tc > 0 and (1 + r1) * tc <= -Y[1] - y0 and y0 - Y[0] <= (1 + r0) * tb and c4 * c4 + d4 * d4 <= 1 and tc * reLo(c4, d4, midE(a, b, tc, tb, (None, A0, A1, None, B), G_, KB)) > mL * O ** 2 * M)]
    WHY_[0] = 'O' + ','.join(str(q) for q, x in enumerate(C_) if not x); return all(C_)


def testO(r0, r1, a, b, T1, R, n):
    if NOO or n > 1 or a <= 0 or 'ul' not in R: return None, ''
    X_ = rowsO(r0, r1, a, b, T1, R, n); Y, Q0, Q1, Q2, L, W, A0, A1, B, G_, KB = X_; h = lambda r: math.sqrt(float(mg2(r))); fa, fb = float(a), float(b); O = up(max(1 - r0 ** 2, r1 ** 2 - 1)); fO = float(O); M = h(W) / 1728; m1, m2, mL = h(Q1), h(Q2), h(L); f0, f1 = float(1 + r0), float(1 + r1); u = lo(Q0); i = int(np.argmax(u)); q0 = h(Q0)
    if u[i] <= 0: return None, 'O: Q0 %.2f' % (float(u[i]) / max(1e-300, q0))
    ya, yb = sorted(abs(float(x)) for x in Y[:2]); best = None
    for y0 in ([ya * (1 - 1e-9)] if n == 0 else [ya * 2. ** -k for k in range(1, 30)]):
        c = (M / (fa * y0)) ** (1 / 3) * (1 + 1e-6); t = fO * c; y1 = yb + f1 * t; qa = (u[i] - (t * m1 + fb * t ** 3 * m2 + mL * fb * c * c * fO * y1)) / q0
        if n == 0: qb = 1.
        else:
            tc, tb = (ya - y0) / f1, (yb + y0) / f0
            if tc <= 0: continue
            e = midE(a, b, Fr(tc), Fr(tb), (None, A0, A1, None, B), G_, KB); v = lo(e); j = int(np.argmax(v)); qb = (v[j] - mL * fO ** 2 * M / tc) / (q0 + tb * m1 + fb * tb ** 3 * m2)
        if best is None or min(qa, qb) > min(best[0], best[1]): best = (qa, qb, y0)
    if best is None or min(best[:2]) <= 0: return None, 'O: A %.3f B %.3f' % (best[0], best[1]) if best else 'O: -'
    sc = lambda v: tuple(x / max(Fr(1), v[0] ** 2 + v[1] ** 2) for x in v); dn = lambda x: dy(x * (1 - 1e-9), 60); y0 = dn(best[2]); M_, m1_, m2_, mL_ = up(M), up(m1), up(m2), up(mL); c = up((float(M_) / (fa * float(y0))) ** (1 / 3) * (1 + 1e-7)); y1 = up(yb + f1 * float(O * c)); c2, d2 = sc(DIR[i])
    if n == 0: tc = tb = c4 = d4 = Fr(0)
    else: tc, tb = dn((ya - float(y0)) / f1), up((yb + float(y0)) / f0); j = int(np.argmax(lo(midE(a, b, tc, tb, (None, A0, A1, None, B), G_, KB)))); c4, d4 = sc(DIR[j])
    if not okO(r0, r1, a, b, X_, y0, O, c2, d2, m1_, mL_, y1, m2_, c, M_, tc, tb, c4, d4): return None, 'O: not exact ' + WHY_[0] + ' A %.3f B %.3f' % best[:2]
    ON[0] += 1; z = Fr(0); return ('V', z, z, y0, z, O, z, c2, d2, m1_, mL_, y1, m2_, z, z, z, z, z, c, M_, tc, tb, c4, d4), None


def label1(r0, r1, a, b, T1, R, n):
    x = label1z(r0, r1, a, b, T1, R, n)
    if x[0] is not None: return x
    g, w = testO(r0, r1, a, b, T1, R, n)
    return (g, None, None, None) if g is not None else (None, str(x[1]) + (' || ' + w if w else ''), x[2], x[3])


def label1z(r0, r1, a, b, T1, R, n):
    x = label0(r0, r1, a, b, T1, R, n)
    if x[0] is not None or NOFAC or 'ul' not in R or NOT: return x
    V = tco(r0, r1, a, b, T1, R, n); om0, A0, A1, sg, B = V; Y, W, Q = lab(r0, r1, T1, R, n, a); dl = b - a; KB = addB(R['K0'], m(reB(a, b), R['k1'])); K2 = m(KB, KB); K3 = m(K2, KB); g2 = G2B(Q, dl)
    W1 = [m(om0, K3)]; Q1 = ([m(A0, K3)], [m(A1, K3)], [m(Y, m(sg, K2))], [sub(m(reB(1 + r0, 1 + r1), m(sg, K2)), m(B, KB))], [g2]); w1 = sub(R['cl'], m(R['Ut'], Y)); wr = [m(m(m(m(w1, w1), w1), R['zl']), K3)] if n < 2 else None
    w, y = los(W1, dl), lo(Y); k = DC * float(1 + r0); sz = mgs(W1, dl)
    if wr is not None:
        for e in (1, -1):
            if plo(Fr(0), Fr(e), wr, dl) > 0: FAC[0] = True; FACN[0] += 1; return ('R', Fr(e)), Y, W1, Q1
    with np.errstate(all='ignore'): v = np.where((DC > 0) & (w > 0) & ((y >= 0) | (float(b) * 27 * y ** 4 * 1.0001 < 256 * w * k ** 3)), w / sz, -1.)
    i = int(np.argmax(v))
    if v[i] > 0 and okF(r0, a, b, Y, W1, *DIR[i]): FAC[0] = True; FACN[0] += 1; return ('F',) + tuple(DIR[i]), Y, W1, Q1
    g, why = testGH(r0, r1, a, b, Y, W1, Q1, V, True)
    if g is not None: FAC[0] = True; FACN[0] += 1; return g, Y, W1, Q1
    return None, str(x[1]) + ' || factor form W %.2f; %s' % (np.max(w) / sz, why), x[2], x[3]


MAXP = int(os.environ.get('MAXPIECES', '40'))


def label(r0, r1, n0, n1, T1, R, n):
    o = []; st = [(n0, n1)]; why = ''
    while st:
        a, b = st.pop(); x = label1(r0, r1, a, b, T1, R, n)
        if x[0]: o.append((b, x[0])); continue
        if len(o) + len(st) + 2 > MAXP or b - a < Fr(1, 2 ** 60): return None, '%d pieces, at %.1e .. %.1e: %s' % (len(o), float(a), float(b), x[1]), x[2], x[3]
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


LASTN = [None]


def two(K, O, st, ref, rg, kins, pl, pu):
    s2 = [dict(slot=184 + i, kind='ce', x=['mul', ['cst', 2 ** 80, p * 2 ** 60], ['var', 67]]) for i, p in enumerate((pl, pu))]; Z.EL.run_pt(s2, ref); gr = Z.GR.grade_lean(st + s2, 9, ref, ix={i: 0 for i in range(9)}); k2, regof = Z.KC.compile_prog(gr['gsteps'], 9); n = len(kins); assert k2[:n] == kins
    rg = list(rg)
    for x in k2[n:]: rg.append(Z.TW.MK.base_step(O, rg[:9], rg, tuple(x)))
    return gr, rg, regof


IRN = ['A', 'B', 'e', 'f', 'i2', 'i3', 'd12', 'd13', 'd23', 'y2', 'y3', 'zl', 'K0', 'k1', 'g3', 'bt0', 'bt1', 'bb0', 'bb1', 'bb2', 'it', 'E3', 'F3', 'c12', 'c13', 'c23', 'la', 'vl', 'gp', 'gm', 'bl0', 'bl1']; LASTR = ['']; ANYR = [False]
sys.path[:0] = ['@ROOT@/p17/more/keEG']; import irb_v2 as IRB


def realtest(R, nq, r0, r1, T1):
    P_, Q_, S_ = R['d12'], R['d13'], R['d23']; iv, toP, cI, ml, ad, sb = IRB.iv, IRB.toP, IRB.cI, IRB.ml, IRB.ad, IRB.sb
    if not (IRB.sg(P_) and IRB.sg(Q_) and IRB.sg(S_)): return False, 'real part of a distance'
    z = R['zl']
    if not (z[2] > 0 or z[3] < 0): return False, 'Im zl %.2g..%.2g' % (float(z[2]), float(z[3]))
    n = toP((max(Fr(0), nq[0]), nq[1], 0, 0)); K_ = ad(toP(R['K0']), ml(n, toP(R['k1'])))
    if not IRB.no0(K_): return False, 'K'
    bb = ad(toP(R['bb0']), ml(n, ad(toP(R['bb1']), ml(n, toP(R['bb2']))))); gb = ml(ml(toP(R['g3']), ad(toP(R['bt0']), ml(n, toP(R['bt1'])))), K_)
    for k in (0, 1):
        t = ad(gb, ml(n, ml(sb(IRB.ON, toP(X1.YOf(T1, r0, r1, k))), bb)))
        if not IRB.no0(t): return False, 'label %d: g3 K BT + n (1 - Y) bb %.3g..%.3g %+.3g..%+.3gi' % ((k,) + tuple(float(Fr(x, IRB.PP)) for x in t))
    s = {k: toP(v) for k, v in dict(X=R['i2'], Z=R['i3'], e=R['e'], f=R['f'], P=P_, Q=Q_, R=S_, Y2=R['y2'], Y3=R['y3']).items()}; s.update({k + "'": cI(v) for k, v in list(s.items())}); s.update(A=toP((R['A'][0], R['A'][1], 0, 0)), B=toP((R['B'][0], R['B'][1], 0, 0)), l=toP((max(Fr(0), nq[0]), nq[1], 0, 0)), iP=toP(iv(P_)), iQ=toP(iv(Q_)), iR=toP(iv(S_)))
    d = IRB.Ev(s).ev(['det3n', 'o', 's'], {}); return IRB.no0(d), 'n2 det %.3g..%.3g %+.3g..%+.3gi' % tuple(float(Fr(x, IRB.PP)) for x in d)


def coltest(R, nq, r0, r1, T1, k):
    P, ml, ad, sb, ng, toP, no = IRB.PP, IRB.ml, IRB.ad, IRB.sb, IRB.ng, IRB.toP, IRB.no0; t = lambda n: toP(R[n]); rr = lambda a, b: toP((a, b, 0, 0)); N = rr(max(Fr(0), nq[0]), nq[1]); K_ = ad(t('K0'), ml(N, t('k1'))); x2, x3, c12, c13, c23, la = t('i2'), t('i3'), t('c12'), t('c13'), t('c23'), t('la'); ax, bx = ml(t('A'), x2), ml(t('B'), x3)
    hh = ng(ad(ml(c23, ad(ml(ax, c12), ml(bx, c13))), ml(c12, c13))); cc = ad(ng(ad(c23, ad(ml(ml(ax, t('E3')), c13), ml(ml(bx, t('F3')), c12)))), hh); lp = ml(la, ml(x3, sb(c23, c12))); u3 = sb(t('y3'), x3)
    if not (lp[0] > 0 or lp[1] < 0): return None, 'la x3 (c23 - c12) %.2g..%.2g' % (lp[0] / P, lp[1] / P)
    M1 = dyu(Fr(max(abs(u3[0]), abs(u3[1])), min(abs(lp[0]), abs(lp[1])))); Yk, Ck, Om, Rz = toP(X1.YOf(T1, r0, r1, k)), toP(m(X1.COf(r0, r1, k), reB(Fr(1, 3), Fr(1, 3)))), toP(EB.omB(r0, r1, k)), toP(EB.rzB(r0, r1, k))
    w = sb(cc, ml(hh, Yk)); e = ml(Ck, w); e3 = ml(ml(e, e), e); K2 = ml(K_, K_); K3 = ml(K2, K_); V = ml(ml(N, N), ml(ml(t('zl'), K3), e3)); ow = ml(Om, w); ul = ml(ml(rr(2, 2), t('it')), ml(la, cc)); a0 = ml(ml(ow, ul), K3); a1 = ml(ml(ow, t('vl')), K3); gg = ml(sb(t('gp'), ml(Rz, t('gm'))), K2); a2 = ml(Yk, gg)
    BT = ad(t('bt0'), ml(N, t('bt1'))); BL = ad(t('bl0'), ml(N, t('bl1'))); BB = ad(t('bb0'), ml(N, ad(t('bb1'), ml(N, t('bb2'))))); G = sb(sb(ml(rr(1 + r0, 1 + r1), gg), ml(Om, ml(ml(t('g3'), BT), K_))), ml(N, ml(Om, ad(ml(rr(-M1, M1), ml(w, BL)), ml(sb(IRB.ON, Yk), BB)))))
    if Yk[2] > 0: sy, yl, yh = 1, Yk[2], Yk[3]
    elif Yk[3] < 0: sy, yl, yh = -1, -Yk[3], -Yk[2]
    else: return None, 'Im Y'
    o, wd = [], ''
    for g in (1, -1):
        sV, s1 = (V, a1) if g > 0 else (ng(V), ng(a1)); tl, th = (-sV[3], -sV[2]) if sy > 0 else (sV[2], sV[3])
        if th <= 0: o.append((Fr(0), Fr(0))); wd += 's'; continue
        x1 = dyu(Fr((th / yl) ** (1 / 3) * (1 + 1e-9))); x0 = dyd(Fr((tl / yh) ** (1 / 3) * (1 - 1e-9))) if tl > 0 else Fr(0)
        if not (th <= x1 ** 3 * yl and x0 ** 3 * yh <= max(tl, 0)): return None, 'root'
        X = rr(x0, x1); X2 = ml(X, X); X3 = ml(X2, X); Rb = ad(sV, ml(X3, Yk)); n0 = max(Fr(0), nq[0])
        if Rb[0] >= 0 or Rb[1] * n0 < -P * (1 + r1) * M1 * x1 ** 4: o.append((x0, x1)); wd += 'r'; continue
        Z = sb(ml(N, sb(sb(ml(N, a0), ml(X, s1)), ml(X2, a2))), ml(rr(0, M1), ml(X3, G)))
        if not no(Z): f_ = lambda v: float(Fr(v, P)); return None, 'sign %+d xi %.3g..%.3g real %.2g..%.2g E2 %.2g..%.2g %+.2g..%+.2gi mu %.1e' % (g, float(x0), float(x1), f_(Rb[0]), f_(Rb[1]), f_(Z[0]), f_(Z[1]), f_(Z[2]), f_(Z[3]), float(M1))
        o.append((x0, x1)); wd += 'q'
    return ((M1, ('F',) + o[0]), (Fr(0), ('F',) + o[1])), wd


dyu = lambda x: Fr(-((-x.numerator * 2 ** 80) // x.denominator), 2 ** 80); dyd = lambda x: Fr((x.numerator * 2 ** 80) // x.denominator, 2 ** 80); CLC = [0, 0, '']; NOCL = [False]; CLO = [False]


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
    T1 = X1.rootsT(r0, r1)
    if not X1.rtOK(T1, r0, r1): return 'roots', 'roots', None, None, R
    d = []; FAC[0] = False; rl_, rw_ = realtest(R, nq, r0, r1, T1); LASTR[0] = rw_; ANYR[0] = ANYR[0] or rl_
    for n in range(6):
        if rl_ and n < 2: d.append(()); continue
        if rl_ and not NOCL[0]:
            cx_, cw_ = coltest(R, nq, r0, r1, T1, n); CLC[0] += cx_ is not None; CLC[1] += cx_ is None; CLC[2] = '' if cx_ is not None else 'L%d ' % n + cw_
            if cx_ is not None: d.append(cx_); continue
            if CLO[0]: return 'label %d col %s' % (n, cw_), 'label', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
        t = label(r0, r1, max(Fr(0), nq[0]), nq[1], T1, R, n)
        if t[0] is None: return 'label %d %s%s' % (n, 'real: %s; ' % rw_[:60] if n < 2 else '', t[1]), 'label', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
        d.append(t[0])
    return None, 'EF' + ('f' if FAC[0] else '') + (' real' if rl_ else ''), None, dict(D, kind='EF', T=T1, d=d, sb=sb, fac=FAC[0], real=rl_), R


TV = ('GT', 'HT', 'V')


def runtextV(D):
    tt = D.get('fac', False) or any(t_[0] in TV for L_ in D.get('d', []) for _, t_ in L_); no = {NM[k] for k in RT if k not in IRN}; exn = D['slots']; rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r, k in zip(D['rows'], exn) if tt or k not in no); pl, pu = (int(x * 2 ** 20) for x in D.get('rot', (0, 0)))
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, tt := false, pl := %s, pu := %s, d := [] }' % (il(D['exl']), il(D['shs']), rows, zz(pl), zz(pu))
    return '{ exL := %s, shs := %s, rows := %s, T := { %s }, tt := %s, pl := %s, pu := %s, d := [%s] }' % (il(D['exl']), il(D['shs']), rows, ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), 'true' if tt else 'false', zz(pl), zz(pu), ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q(e_), t[0], ' '.join('(%s)' % q(x) for x in t[1:])) for e_, t in L_) for L_ in D['d']))


def runtext(D):
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, d := [] }' % (il(D['exl']), il(D['shs']), rows)
    return '{ exL := %s, shs := %s, rows := %s, T := { %s }, d := [%s] }' % (il(D['exl']), il(D['shs']), rows, ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q(e_), t[0], ' '.join('(%s)' % q(x) for x in t[1:])) for e_, t in L_) for L_ in D['d']))


def leaf1(KM, K, O, env, path, sg):
    ANYR[0] = False; e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None, True)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab_ = [int(x) for x in LW.lawLbl(R['ra'], EM.ryof(R['ra'], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, True, D)]; new = any(t_[0] == 'R' for L_ in D.get('d', []) for _, t_ in L_)
    for ch in lab_:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch == 31 and D.get('kind') == 'nuNo' and not NOX31: X31[0] += 1; continue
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
    global NOT, NOV, NOROT, MAXP, NOGS, NOX31, NOFAC, NOO
    NOT = NOV = NOROT = NOGS = NOX31 = NOFAC = NOO = True; MAXP = 16; r = leaf1(KM, K, O, env, path, sg)
    if r[0]: return r
    NOT = NOV = NOROT = NOGS = NOX31 = NOFAC = NOO = False; MAXP = 40; r2 = leaf1(KM, K, O, env, path, sg); return r2 if r2[0] else (None, str(r2[1])[:260], r2[2])


def leaf_all(KM, K, O, env, path, sg):
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    return leaf(KM, K, O, env, path, sg)
