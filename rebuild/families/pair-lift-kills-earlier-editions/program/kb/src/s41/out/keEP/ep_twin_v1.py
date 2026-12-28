""
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np
A = '@KIT@/kb/src/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ed_twin_v1 as ED  # noqa: E402
sys.argv = AV; EC, EB, E10, E8, E7, S, G, T, Z, X1 = ED.EC, ED.EB, ED.E10, ED.E8, ED.E7, ED.S, ED.G, ED.T, ED.Z, ED.E10.X1; EM, LW, NEVER1, q, zz, il = ED.EM, ED.LW, ED.NEVER1, E10.q, E10.zz, E10.il
J = json.load(open(next(p for p in (os.environ.get('PROGJSONP'), os.path.join(HERE, 'prog_PrgP.json'), A + 's41/szb/ep/prog_PrgP.json') if p and os.path.exists(p)))); NM = J['names']
PG = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else EB.tr(s['x'], sg)) for s in J['steps']] for sg in (1, -1)}
RF = ['nq', 'cl', 'Ut', 'Z0', 'Z1', 'Z2', 'Z3', 'nD', 'SD', 'dt', 'D53']; no0 = lambda r: r[0] > 0 or r[1] < 0 or r[2] > 0 or r[3] < 0; RS = ['U0', 'U1', 'U2', 'U3', 'V0', 'V1', 'V2', 'V3', 'ap0', 'ap1', 'ap2', 'am0', 'am1', 'am2', 'bl0', 'bl1', 'bb0', 'bb1', 'bb2', 'bg0', 'bg1', 'bg2']
m, sub, neg, reB, reLo, sqB, dy, DIR, DC, DD = X1.mulB, X1.subB, X1.negB, X1.reB, X1.reLo, X1.sqB, X1.dy, X1.DIR, X1.DC, X1.DD; addB = lambda a, b: tuple(x + y for x, y in zip(a, b)); one = reB(1, 1)  # noqa: E731


zB = reB(0, 0)


def shq(Rs, a):
    """coefficients of the polynomial shifted to a"""
    o = []
    for j in range(len(Rs)):
        s = Rs[j]
        for i in range(j + 1, len(Rs)): c = math.comb(i, j) * a ** (i - j); s = addB(s, m(reB(c, c), Rs[i]))
        o.append(s)
    return o


ladd = lambda P, Q: [addB(P[i] if i < len(P) else zB, Q[i] if i < len(Q) else zB) for i in range(max(len(P), len(Q)))]  # noqa: E731
lmul = lambda q, P: [m(q, x) for x in P]  # noqa: E731
negs = lambda Rs: [neg(x) for x in Rs]  # noqa: E731


def lab(r0, r1, T1, R, n, a=Fr(0)):
    """label n, polynomials shifted to a: Y, W, and (t0, t1, t2, Gam, G2) or None (lists of rectangles)"""
    g = lambda s, k: shq([R['%s%d' % (s, q)] for q in range(k)], a); Y = X1.YOf(T1, r0, r1, n); w1 = sub(R['cl'], m(R['Ut'], Y)); e = m(m(X1.COf(r0, r1, n), reB(Fr(1, 3), Fr(1, 3))), w1); e3 = m(m(e, e), e); W = lmul(e3, g('Z', 4))  # noqa: E731
    if 'U0' not in R: return Y, W, None
    om = EB.omB(r0, r1, n); ov = m(om, w1); GG = ladd(g('ap', 3), negs(lmul(EB.rzB(r0, r1, n), g('am', 3))))
    return Y, W, (lmul(ov, g('U', 4)), lmul(ov, g('V', 4)), lmul(Y, GG), ladd(lmul(reB(1 + r0, 1 + r1), GG), negs(lmul(om, g('bg', 3)))), lmul(om, ladd(lmul(w1, g('bl', 2)), lmul(sub(one, Y), g('bb', 3)))))


plo = lambda c, d, Rs, dl: reLo(c, d, Rs[0]) + sum(min(reLo(c, d, x), 0) * dl ** (j + 1) for j, x in enumerate(Rs[1:]))  # noqa: E731
lo = lambda R: np.minimum(DC * float(R[0]), DC * float(R[1])) + np.minimum(-DD * float(R[2]), -DD * float(R[3]))  # noqa: E731
los = lambda Rs, dl: lo(Rs[0]) + sum(np.minimum(lo(x), 0) * float(dl) ** (j + 1) for j, x in enumerate(Rs[1:]))  # noqa: E731
mg = lambda R: math.hypot(max(abs(float(R[0])), abs(float(R[1]))), max(abs(float(R[2])), abs(float(R[3]))))  # noqa: E731
mgs = lambda Rs, dl: max(1e-300, sum(mg(x) * float(dl) ** q for q, x in enumerate(Rs)))  # noqa: E731


def okF(r0, a, b, Y, W, c, d): w, y = plo(c, d, W, b - a), reLo(c, d, Y); return c > 0 and w > 0 and (y >= 0 or b * 27 * y ** 4 < 256 * w * (c * (1 + r0)) ** 3)


def ok1(r1, b, w1, y1, c1, ta):
    """x <= ta n: the first equation can not hold in a direction with W >= w1, Y >= y1"""
    return ta > 0 and w1 > 0 and (y1 + min(c1, 0) * (1 + r1) * ta >= 0 or w1 + b * ta ** 3 * (min(y1, 0) + min(c1, 0) * (1 + r1) * ta) > 0)


def okG(r1, a, b, Y, W, Q, c1, d1, tt, c3, d3, U, c4, d4):
    t0, t1, t2, Gm, G2 = Q; dl = b - a
    return ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, tt) and c3 >= 0 and reLo(c3, d3, Y) > 0 and U >= 0 and plo(c3, d3, W, dl) + U * reLo(c3, d3, Y) >= 0 and plo(c4, d4, negs(t1), dl) >= 0 and plo(c4, d4, t0, dl) + U / tt * min(plo(c4, d4, negs(t2), dl), 0) + U * (min(plo(c4, d4, negs(Gm), dl), 0) + b * min(plo(c4, d4, G2, dl), 0)) > 0


def okH(r0, r1, a, b, Y, W, Q, c1, d1, ta, c5, d5, tb, c4, d4):
    t0, t1, t2, Gm, G2 = Q; dl = b - a; k = c5 * (1 + r0) * tb + reLo(c5, d5, Y); f = lambda q, u, v: q * u if q >= 0 else q * v  # noqa: E731
    return tb > 0 and a > 0 and ok1(r1, b, plo(c1, d1, W, dl), reLo(c1, d1, Y), c1, ta) and c5 >= 0 and k > 0 and plo(c5, d5, W, dl) + a * tb ** 3 * k > 0 and (tb <= ta or plo(c4, d4, t0, dl) + f(plo(c4, d4, negs(t1), dl), ta, tb) + f(plo(c4, d4, negs(t2), dl), a * ta ** 2, b * tb ** 2) + f(plo(c4, d4, negs(Gm), dl), a * ta ** 3, b * tb ** 3) + f(plo(c4, d4, G2, dl), a ** 2 * ta ** 3, b ** 2 * tb ** 3) > 0)


def first(w, y, r1, b):
    """largest ta of the first piece for every direction"""
    f1 = float(1 + r1); cm = np.minimum(DC, 0); fb = float(b)
    with np.errstate(all='ignore'):
        A1 = np.where((w > 0) & (y >= 0), np.where(cm < 0, y / (np.maximum(-cm, 1e-300) * f1), 1e12), 0.); lo_, hi = np.full_like(w, 1e-12), np.full_like(w, 1e12)
        for _ in range(90): md = np.sqrt(lo_ * hi); g = (w > 0) & (w * .999 + fb * md ** 3 * (np.minimum(y, 0) + cm * f1 * md) > 0); lo_, hi = np.where(g, md, lo_), np.where(g, hi, md)
    return np.where(w > 0, np.maximum(A1, np.where(lo_ > 1.1e-12, lo_, 0)), -1.) * .9999


def last(w, y, r0, a):
    """smallest tb of the last piece for every direction (c >= 0)"""
    f0 = float(1 + r0); fa = float(a)
    with np.errstate(all='ignore'):
        lo_, hi = np.full_like(w, 1e-12), np.full_like(w, 1e13)
        for _ in range(95): md = np.sqrt(lo_ * hi); k = DC * f0 * md + y; g = (DC >= 0) & (k > 1e-12 * abs(y)) & (w * np.where(w < 0, 1.001, 1) + fa * md ** 3 * k > 0); lo_, hi = np.where(g, lo_, md), np.where(g, md, hi)
    return np.where(hi < 1e12, hi * 1.000001, 1e300)


def testGH(r0, r1, a, b, Y, W, Q):
    dl = b - a; w, y = los(W, dl), lo(Y); t0, t1, t2, Gm, G2 = Q; g = lambda Rs: los(Rs, dl); fst = first(w, y, r1, b); i = int(np.argmax(fst))  # noqa: E731
    if fst[i] <= 1e-11: return None, 'first piece (W %.2f)' % np.max(w / mgs(W, dl))
    t_ = dy(min(fst[i], 1e12), 60); b0, b1, b2, b3, b4 = g(t0), g(negs(t1)), g(negs(t2)), g(negs(Gm)), g(G2); why = ''
    with np.errstate(all='ignore'): u = np.where((DC >= 0) & (y > 0), np.maximum(-w, 0) / np.maximum(y, 1e-300), 1e300); j = int(np.argmin(u))
    if a > 0:
        lst = last(w, y, r0, a); k = int(np.argmin(lst))
        if lst[k] < 1e12:
            tb_ = dy(lst[k], 60, True); ta, tB, fa, fb = float(t_), float(tb_), float(a), float(b); f = lambda q, x, z: np.where(q >= 0, q * x, q * z); s = b0 + f(b1, ta, tB) + f(b2, fa * ta ** 2, fb * tB ** 2) + f(b3, fa * ta ** 3, fb * tB ** 3) + f(b4, fa ** 2 * ta ** 3, fb ** 2 * tB ** 3); l = int(np.argmax(s))  # noqa: E731
            if s[l] > 0 or tB <= ta:
                z = tuple(DIR[i]) + (t_,) + tuple(DIR[k]) + (tb_,) + tuple(DIR[l])
                if okH(r0, r1, a, b, Y, W, Q, *z): return ('H',) + z, None
            sz = mgs(t0, dl) + mgs(t1, dl) * tB + mgs(t2, dl) * fb * tB ** 2 + mgs(Gm, dl) * fb * tB ** 3 + mgs(G2, dl) * fb ** 2 * tB ** 3; why += 'H %.3f at %.3g .. %.3g' % (np.max(s) / sz, ta, tB)
    if u[j] < 1e300:
        U = dy(u[j] * 1.001 + 1e-60, 90, True); s = b0 + float(U / t_) * np.minimum(b2, 0) + float(U) * (np.minimum(b3, 0) + float(b) * np.minimum(b4, 0)); s = np.where(b1 >= 0, s, -1.); l = int(np.argmax(s))
        if s[l] > 0:
            z = tuple(DIR[i]) + (t_,) + tuple(DIR[j]) + (U,) + tuple(DIR[l])
            if okG(r1, a, b, Y, W, Q, *z): return ('G',) + z, None
        why += ' G4 t0 & -t1 %.2f' % np.max(np.minimum(b0 / mgs(t0, dl), b1 / mgs(t1, dl)))
    return None, why


def label1(r0, r1, a, b, T1, R, n):
    """test of label n on the piece a <= m5/m1 <= b or None and a word"""
    Y, W, Q = lab(r0, r1, T1, R, n, a); dl = b - a; w, y = los(W, dl), lo(Y); k = DC * float(1 + r0); sz = mgs(W, dl)
    with np.errstate(all='ignore'): v = np.where((DC > 0) & (w > 0) & ((y >= 0) | (float(b) * 27 * y ** 4 * 1.0001 < 256 * w * k ** 3)), w / sz, -1.)
    i = int(np.argmax(v))
    if v[i] > 0 and okF(r0, a, b, Y, W, *DIR[i]): return ('F',) + tuple(DIR[i]), Y, W, Q
    for e in (1, -1):
        if plo(Fr(0), Fr(e), W, dl) > 0:
            for kk in range(8, 72, 8):
                if okF(r0, a, b, Y, W, Fr(1, 2 ** kk), Fr(e)): return ('F', Fr(1, 2 ** kk), Fr(e)), Y, W, Q
    if Q is None: return None, 'F (W %.2f)' % (np.max(w) / sz), Y, W
    g, why = testGH(r0, r1, a, b, Y, W, Q); return (g, Y, W, Q) if g is not None else (None, 'W %.2f; %s' % (np.max(w) / sz, why), Y, W)


MAXP = int(os.environ.get('MAXPIECES', '16'))


def label(r0, r1, n0, n1, T1, R, n):
    """pieces [(end, test), ..] of label n or None and a word"""
    o = []; st = [(n0, n1)]; why = ''
    while st:
        a, b = st.pop(); x = label1(r0, r1, a, b, T1, R, n)
        if x[0]: o.append((b, x[0])); continue
        if len(o) + len(st) + 2 > MAXP or b - a < Fr(1, 2 ** 60): return None, '%d pieces, at %.1e .. %.1e: %s' % (len(o), float(a), float(b), x[1]), x[2], x[3]
        c = b / 8 if a == 0 else dy(math.sqrt(float(a) * float(b)), 70) if b > 2 * a else (a + b) / 2; c = c if a < c < b else (a + b) / 2; st.append((c, b)); st.append((a, c))
    return tuple(o), None, None, None


def onerun(K, O, e9, sg, sb, on):
    st = PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None  # noqa: BLE001
    wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))  # noqa: E731
    if not f: inv = {v: k for k, v in (regof.items() if isinstance(regof, dict) else enumerate(regof))}; return 'division %s' % next((n for n, k in NM.items() if k == inv.get(ff[2])), '?'), 'division', wt(ff[2]), None, None
    first = sb is None; R, H = {}, {}
    for n in RF + (RS if on else []) + (['os', 'ra'] if first else []): k = NM[n]; r, H[k] = E8.rect(K, O, gr, regof, rg, k); R[n] = tuple(Fr(x) for x in r)
    D = dict(exl=[int(v) for v in gr['exlist']], shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H])
    if first:
        r = R['os']
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if not (no0(R['nD']) and no0(R['SD']) and no0(R['dt']) and no0(R['D53'])): return 'division nD / SD / dt / D53 row', 'division', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
    nq = R['nq']; r0, r1 = sb[0] ** 2, sb[1] ** 2
    if nq[2] > 0 or nq[3] < 0 or nq[1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    T1 = X1.rootsT(r0, r1)
    if not X1.rtOK(T1, r0, r1): return 'roots', 'roots', None, None, R
    d = []
    for n in range(6):
        t = label(r0, r1, max(Fr(0), nq[0]), nq[1], T1, R, n)
        if t[0] is None: return 'label %d %s' % (n, t[1]), 'label', wt(regof[NM['ap2']]) if on else wt(regof[NM['Z3']]), None, R
        d.append(t[0])
    return None, 'EF', None, dict(D, kind='EF', T=T1, d=d, sb=sb), R


def runtext(D):
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, d := [] }' % (il(D['exl']), il(D['shs']), rows)
    return '{ exL := %s, shs := %s, rows := %s, T := { %s }, d := [%s] }' % (il(D['exl']), il(D['shs']), rows, ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q(e_), t[0], ' '.join('(%s)' % q(x) for x in t[1:])) for e_, t in L_) for L_ in D['d']))


def leaf(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None, True)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab_ = [int(x) for x in LW.lawLbl(R['ra'], EM.ryof(R['ra'], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, D)]
    for ch in lab_:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: return None, 'law %d' % ch, [.1, .1, 1]
        if any(k == ch & 5 for k, _ in subs): continue
        f9 = list(e9)
        if ch & 4: f9[2] = T.cneg(f9[2])
        if ch & 1: f9[3] = T.cneg(f9[3])
        why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh), not (ch & 4))
        if why is not None: return None, 'choice %d: %s' % (ch, why), w or [1, 1, 1]
        subs.append((ch & 5, D2)); how += '+%d' % (ch & 5)
    return ['P', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s)' % (k, runtext(D)) for k, D in subs))], how + ' ' + ' '.join(''.join(z_[1][0] for z_ in L_) for L_ in D.get('d', [])), None



def leaf_all(KM, K, O, env, path, sg):
    """S (sizes, CS1SZ.keS3), then P (SZB.keEP)"""
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    return leaf(KM, K, O, env, path, sg)
