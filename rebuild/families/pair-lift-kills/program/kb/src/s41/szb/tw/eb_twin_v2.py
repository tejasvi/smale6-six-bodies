""
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np
A = '@KIT@/kb/src/'; HERE = os.path.dirname(os.path.abspath(__file__)); EA = os.environ.get('EA_TWIN', A + 's40/x1/ea'); sys.path.insert(0, EA); AV = sys.argv; sys.argv = ['x']
import ea_twin_v11 as E10  # noqa: E402   (v11 = v10 + larger radii of the rows, Z.KG3.hd_of patched for both programs)
sys.argv = AV; E8, E7, X1, S, G, T, Z = E10.E8, E10.E7, E10.X1, E10.S, E10.G, E10.T, E10.Z; EM, LW, NEVER1 = E10.EM, E10.LW, E10.NEVER1; q, zz, il = E10.q, E10.zz, E10.il
PJ = next(p for p in (os.environ.get('PROGJSON2'), os.path.join(HERE, 'prog_PrgV2.json'), A + 's41/szb/prog_PrgV2.json') if p and os.path.exists(p)); J = json.load(open(PJ)); NM = J['names']; SC = S.SC


def tr(t, sg):
    k = t[0]
    if k == 'var': return ['var', t[1]]
    if k == 'cst': f = lambda c: sg * SC if c == 'c' else 0 if c == 0 else c[1] * SC; return ['cst', f(t[1]), f(t[2])]  # noqa: E731,E702
    return [k] + [tr(x, sg) for x in t[1:]]


PG = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else tr(s['x'], sg)) for s in J['steps']] for sg in (1, -1)}
RP = [0, 1, 29, 31, 32, 50, 82, 107, 108, 109]; RQ = [173, 183, 184, 185, 186, 187, 188, 189]; assert [NM[n] for n in ('Zc', 'a0', 'a1', 'a2p', 'a2m', 'b1', 'b2', 'b3')] == RQ and len(J['steps']) == 181
m, sub, neg, reB, cj, reLo = X1.mulB, X1.subB, X1.negB, X1.reB, X1.cjB, X1.reLo; add = lambda a, b: tuple(x + y for x, y in zip(a, b)); q0, q1 = X1.q0, X1.q1  # noqa: E731


def omB(r0, r1, n):
    w = (1 + r0 ** 2 / 2, 1 + r1 ** 2 / 2, -(q1 * r1 ** 2), -(q0 * r0 ** 2)); return reB(1 - r1 ** 2, 1 - r0 ** 2) if n // 2 == 0 else w if n // 2 == 1 else cj(w)


def rzB(r0, r1, n):
    w = (-r1 / 2, -r0 / 2, q0 * r0, q1 * r1); return reB(r0, r1) if n // 2 == 0 else w if n // 2 == 1 else cj(w)


def TQ(X, T1, U, R, n):
    """SZB.LabV4.TQ, same order of the products"""
    r0, r1 = X['r0'], X['r1']; Y = X1.YOf(T1, r0, r1, n); om = omB(r0, r1, n); V = sub(R[173], m(U, Y)); S_ = sub(R[185], m(rzB(r0, r1, n), R[186])); oV = m(om, V)
    return [m(oV, R[183]), neg(m(oV, R[184])), neg(m(Y, S_)), sub(m(om, add(sub(m(V, R[187]), m(Y, R[188])), R[189])), m(m(reB(X['n0'], X['n1']), reB(1 + r0, 1 + r1)), S_))]


mon = lambda l, a, b, j: l * a ** j if l >= 0 else l * b ** j  # noqa: E731
def ebP(Q, a, b, c, d): return sum(mon(reLo(c, d, t), a, b, j) for j, t in enumerate(Q)) > 0
def ebL(Q, a, c, d): l = [reLo(c, d, t) for t in Q]; return a > 0 and l[3] >= 0 and l[3] * a ** 3 + min(l[2], 0) * a ** 2 + min(l[1], 0) * a + min(l[0], 0) > 0


def pcT4(X, uw, uy, W, Y, Q, a, b, k): return ebP(Q, a, b, k[1], k[2]) if k[0] == 'B' else X1.pcT(X, uw, uy, W, Y, a, b, k)
def tlT4(X, W, Y, Q, a, tl): return ebL(Q, a, tl[1], tl[2]) if tl[0] == 'B' else X1.tlT(X, W, Y, a, tl[1], tl[2])


def cvT4(X, uw, uy, W, Y, Q, tl, segs):
    a = Fr(0)
    for b, k in segs:
        if not (a <= b and pcT4(X, uw, uy, W, Y, Q, a, b, k)): return False
        a = b
    return tlT4(X, W, Y, Q, a, tl)


ND, DIR, DC, DD, dy = X1.ND, X1.DIR, X1.DC, X1.DD, X1.dy; Q0 = [(Fr(0),) * 4] * 4


def label(X, T1, P1, L, n, Q, maxseg=40):
    """LbE of label n: dict(uw, uy, tl, segs) or None, tau where it stops (ea_test_v4.label with the kind B; Q = rectangles of t0 .. t3 or None)"""
    Y = X1.YOf(T1, X['r0'], X['r1'], n); W = X1.wB(X1.COf(X['r0'], X['r1'], n), Y, P1, None, L); fw = [float(x) for x in W]; fy = [float(x) for x in Y]; uw = dy(math.sqrt(float(X1.sqB(W))) * (1 + 1e-9), 16, True); uy = dy(math.sqrt(float(X1.sqB(Y))) * (1 + 1e-9), 16, True)
    lo = lambda R: np.minimum(DC * R[0], DC * R[1]) + np.minimum(-DD * R[2], -DD * R[3])  # noqa: E731
    lw, ly = lo(fw), lo(fy); f = {k: float(v) for k, v in X.items()}; N0, N1 = f['n0'] * (1 + f['r0']), f['n1'] * (1 + f['r1']); rr = f['r1'] / (1 + f['r1']); sg = 1e-9 * (abs(fw[0]) + abs(fw[1]) + abs(fw[2]) + abs(fw[3])); a = Fr(0); segs = []
    if Q is not None: LQ = [lo([float(x) for x in t]) for t in Q]; MQ = [1e-9 * sum(abs(float(x)) for x in t) for t in Q]
    while True:
        fa = float(a)
        if fa > 1e25: return None, fa
        mm = -(np.where(DC >= 0, DC * N0 * fa, DC * N1 * fa) + ly); ok = (DC >= 0) & (mm <= 0) & (fa ** 3 * mm < lw - sg)
        if ok.any():
            i = int(np.argmax(np.where(ok, (lw - fa ** 3 * mm) / (1e-300 + np.abs(lw) + 1e-3 * sg), -np.inf)))
            for i in [i] + [int(x) for x in np.nonzero(ok)[0]]:
                if X1.tlT(X, W, Y, a, *DIR[i]): return dict(uw=uw, uy=uy, tl=('E',) + DIR[i], segs=segs), None
        if Q is not None and fa > 0:
            v = LQ[3] * fa ** 3 + np.minimum(LQ[2], 0) * fa ** 2 + np.minimum(LQ[1], 0) * fa + np.minimum(LQ[0], 0) - sum(MQ[j] * fa ** j for j in range(4)); i = int(np.argmax(np.where(LQ[3] >= 0, v, -np.inf)))
            if v[i] > 0 and LQ[3][i] >= 0 and ebL(Q, a, *DIR[i]): return dict(uw=uw, uy=uy, tl=('B',) + DIR[i], segs=segs), None
        if len(segs) >= maxseg: return None, fa
        l, h = np.full(ND, max(fa, 1e-12)), np.full(ND, 1e60)
        g = lambda b: (lambda mq: np.where(mq >= 0, b ** 3 * mq, fa ** 3 * mq) < lw - sg)(-(np.where(DC >= 0, DC * N0 * fa, DC * N1 * b) + ly))  # noqa: E731
        good = g(l)
        for _ in range(60): c = np.sqrt(l * h); u = g(c); l, h = np.where(u, c, l), np.where(u, h, c)
        l = np.where(good, l, 0.0); i = int(np.argmax(l)); best = (float(l[i]), ('E',) + DIR[i])
        LH = (f['M0'] + (1 + f['r0']) * fa + f['n0'] * (f['K0'] + (1 + f['r0']) * fa * f['M0'] + f['r0'] * fa * fa)) ** 3 * (1 - 1e-9)
        if fa > 0:
            y = rr * float(uw) ** (2 / 3) / fa * (1 + 1e-6); y = float(dy(y, 16, True)); b = ((LH / (f['ep'] + y) ** 3 - 1) / f['n1'] - f['M1']) / (1 + f['r1'])
            if b > best[0]: best = (b, ('S', dy(y, 16, True)))
        yz = lambda b: rr * b * (N1 * b + float(uy)) ** (2 / 3) * (1 + 1e-6)  # noqa: E731
        zf = lambda b: (f['ep'] + yz(b) * (1 + 1e-4)) ** 3 * (1 + f['n1'] * (f['M1'] + (1 + f['r1']) * b)) < LH  # noqa: E731
        z0, z1 = max(fa, 1e-9), 1e30
        if zf(z0):
            for _ in range(50):
                c = math.sqrt(z0 * z1)
                if zf(c): z0 = c
                else: z1 = c
            if z0 > best[0]: best = (z0, ('Z', None))
        if Q is not None:
            l, h = np.full(ND, max(fa, 1e-12)), np.full(ND, 1e40); pw = lambda b, j: np.where(LQ[j] >= 0, LQ[j] * fa ** j, LQ[j] * b ** j)  # noqa: E731
            gb = lambda b: sum(pw(b, j) for j in range(4)) > sum(MQ[j] * b ** j for j in range(4))  # noqa: E731
            good = gb(l)
            for _ in range(60): c = np.sqrt(l * h); u = gb(c); l, h = np.where(u, c, l), np.where(u, h, c)
            l = np.where(good, l, 0.0); i = int(np.argmax(l))
            if l[i] > best[0]: best = (float(l[i]), ('B',) + DIR[i])
        if best[0] <= fa * 1.002 + 1e-11: return None, fa
        b = dy(min(best[0], 1e30) * .999, 12); k = best[1]
        if b <= a: b = dy(best[0] * .9999, 20)
        if k[0] == 'Z': k = ('Z', dy(yz(float(b)) * (1 + 1e-5), 16, True))
        if b <= a or not pcT4(X, uw, uy, W, Y, Q or Q0, a, b, k): return None, fa
        segs = segs + [(b, k)]; a = b


def data(R, sl, sh, on):
    """(X, T, d) or (None, reason, tau)"""
    if not (sl > 0 and R[0][0] >= 0 and R[1][0] >= 0): return None, 'signs', 0.0
    dv, N, L, P1 = X1.dy, R[50], R[32], (tuple(x / 3 for x in R[108]), R[107], R[109]); nu = R[31]; A_, B_ = R[0], R[1]
    X = dict(r0=sl ** 2, r1=sh ** 2, n0=max(Fr(0), nu[0]), n1=nu[1], M0=1 + A_[0] + B_[0], M1=1 + A_[1] + B_[1], K0=A_[0] + B_[0] + A_[0] * B_[0]); X['ep'] = dv(math.sqrt(float(X1.sqB(N))) * float(X1.sqB(L)) ** (1 / 3) * (1 + 1e-7), 18, True)
    if not X['ep'] ** 6 >= X1.sqB(N) ** 3 * X1.sqB(L) ** 2: X['ep'] = dv(float(X['ep']) * (1 + 1e-5), 18, True)
    assert X['ep'] ** 6 >= X1.sqB(N) ** 3 * X1.sqB(L) ** 2; T1 = X1.rootsT(X['r0'], X['r1'])
    if not X1.rtOK(T1, X['r0'], X['r1']): return None, 'roots', 0.0
    d = []
    for n in range(6):
        Q = TQ(X, T1, R[107], R, n) if on else None; x, t = label(X, T1, P1, L, n, Q)
        if x is None: return None, 'label %d' % n, t
        W = X1.wB(X1.COf(X['r0'], X['r1'], n), X1.YOf(T1, X['r0'], X['r1'], n), P1, None, L); Y = X1.YOf(T1, X['r0'], X['r1'], n)
        assert X1.sqB(W) <= x['uw'] ** 2 and X1.sqB(Y) <= x['uy'] ** 2 and all(X[k] >= 0 for k in X) and cvT4(X, x['uw'], x['uy'], W, Y, Q or Q0, x['tl'], x['segs']); d.append(x)
    return X, T1, d


def runtext(D):
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, ep := 0, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, d := [] }' % (il(D['exl']), il(D['shs']), rows)
    kd = lambda k: '.B (%s) (%s)' % (q(k[1]), q(k[2])) if k[0] == 'B' else '.K (.E (%s) (%s))' % (q(k[1]), q(k[2])) if k[0] == 'E' else '.K (.%s (%s))' % (k[0], q(k[1]))  # noqa: E731
    t = '{ %s }' % ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')); d = '[%s]' % ', '.join('{ uw := %s, uy := %s, tl := .%s (%s) (%s), segs := [%s] }' % (q(x['uw']), q(x['uy']), x['tl'][0], q(x['tl'][1]), q(x['tl'][2]), ', '.join('(%s, %s)' % (q(b), kd(k)) for b, k in x['segs'])) for x in D['d'])
    return '{ exL := %s, shs := %s, rows := %s, ep := %s, T := %s, d := %s }' % (il(D['exl']), il(D['shs']), rows, q(D['ep']), t, d)


def onerun(K, O, e9, sg, sb, on):
    """(reason or None, how, weights, data, rows)"""
    st = PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None  # noqa: BLE001
    exl = [int(v) for v in gr['exlist']]; wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))  # noqa: E731
    if not f: return 'division', 'division', wt(ff[2]), None, None
    first = sb is None; R, H = {}, {}
    for k in RP + (RQ if on else []) + ([112, 113] if first else []): R[k], H[k] = E8.rect(K, O, gr, regof, rg, k); R[k] = tuple(Fr(x) for x in R[k])
    no0 = lambda a: a[0] > 0 or a[1] < 0 or a[2] > 0 or a[3] < 0  # noqa: E731
    D = dict(exl=exl, shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H])
    if not no0(R[29]): return 'Dn', 'Dn', wt(regof[29]), None, None
    if first:
        r = R[112]
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if R[31][2] > 0 or R[31][3] < 0 or R[31][1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    if not no0(R[82]): return 'det', 'det', wt(regof[82]), None, None
    X, T1, d = data(R, sb[0], sb[1], on)
    if X is None:
        lab = int(T1.split(' ')[1]) if T1.startswith('label') else 0
        try: w, _, _ = E7.weights(K, O, rg, regof, exl, E8.NM, lab)
        except Exception: w = None  # noqa: BLE001
        return str((T1, d)), 'tau %.3g' % d, w, None, None
    return None, 'EB', None, dict(D, kind='EB', ep=X['ep'], T=T1, d=d, sb=sb), R


def leaf(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None, True)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab = [int(x) for x in LW.lawLbl(R[113], EM.ryof(R[113], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, D)]
    for ch in lab:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: return None, 'law %d' % ch, [.1, .1, 1]
        if any(k == ch & 5 for k, _ in subs): continue
        f9 = list(e9)
        if ch & 4: f9[2] = T.cneg(f9[2])
        if ch & 1: f9[3] = T.cneg(f9[3])
        why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh), not (ch & 4))
        if why is not None: return None, 'choice %d: %s' % (ch, why), w or [1, 1, 1]
        subs.append((ch & 5, D2)); how += '+%d' % (ch & 5)
    nb = sum(1 for _, D in subs for x in D.get('d', []) for b, k in x['segs'] if k[0] == 'B') + sum(x['tl'][0] == 'B' for _, D in subs for x in D.get('d', []))
    return ['B', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s)' % (k, runtext(D)) for k, D in subs))], '%s B%d' % (how, nb), None


def leaf_all(KM, K, O, env, path, sg):
    """ea_twin_v10.leaf (kinds S and E), then the leaf with both end equations"""
    r = E10.leaf(KM, K, O, env, path, sg)
    if r[0] is not None or not (str(r[1]).startswith("('label") or str(r[1]).startswith('choice')): return r
    b = leaf(KM, K, O, env, path, sg); return b if b[0] is not None else r
