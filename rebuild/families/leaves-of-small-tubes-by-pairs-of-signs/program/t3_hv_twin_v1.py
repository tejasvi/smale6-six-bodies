#!/usr/bin/env python3
"""t3_hv_twin_v1.py: exact whole-number twin of THE HEAVY PACK boxH k c B (LBHCNT.HvDefV1) and the search of its data B.
c = certificate piece (PC.piece); B = dict(r0, r1 = dict(m, k, d = RDat), p00, p01, p10, p11 = None or dict(big, y, C, ts, reps, tl), ce, cE, cD, Eh, Dh); reps[j] = (a, b, kd, it, R, v), tl[i] = (k, j).
search(c, rot) gives (B, info) (info['fails'] = open codes); boxH(rot, c, B, why) is the independent exact check."""
import sys, os, math, cmath
sys.dont_write_bytecode = True
import t3_twin_v8 as T
Q2 = T.Q2; S = T.S; S2 = S * S
qmul, qadd, qsub, qcst, qinv, qwid, qsup, qrsq, qnz, cok, cx, dy, k0, ONE, ZERO, QI = T.qmul, T.qadd, T.qsub, T.qcst, T.qinv, T.qwid, T.qsup, T.qrsq, T.qnz, T.cok, T.cx, T.dy, T.k0, T.ONE, T.ZERO, T.QI
cen = Q2.qcen; q2 = lambda a: qadd(a, a); OM = T.OMQ; OM2 = qmul(OM, OM); IDX = range(5)
class Fail(Exception): pass


# ---- 1 front ----
def qinvR(x): i = qinv(x); c = cen(i); return qmul(c, qinv(qmul(x, c)))
def front(c, rot):
    """Q = rotB k (baseR c n), P6 = P6H .., E = EH ..; rot = 10 + k: the front from tubeM / baseDM"""
    if rot >= 10: D = T.tubeM(c); Q = T.baseDM(D); u = D['u']; p01, p23 = qadd(ONE, qmul(u[0], u[1])), qadd(ONE, qmul(u[2], u[3])); rot -= 10          # front boxT: models of the tube (LBHCNT.HvTubeV1)
    else: e = Q2.Ct(c); Q = dict(Q2.base(c)); R = e.val(Q2.tu(9), 0); p23 = qadd(ONE, e.val(Q2.tdd(2, 3), 0)); q = qmul(p23, R); Q['R'] = R; Q['iR'] = qinvR(R); Q['N23'] = qmul(qmul(q, q), p23); Q.pop('n', None); p01, p23 = e.val(Q2.tp(0, 1), 0), e.val(Q2.tp(2, 3), 0)
    for _ in range(min(rot, 2)):
        for k in ('R02', 'R03', 'R12', 'R13', 'R', 'r01'): Q[k] = qmul(OM, Q[k])
        for k in ('iR', 'N23', 'ir'): Q[k] = qmul(OM2, Q[k])
    rs = qmul(Q['r01'], Q['S'])
    P = (qmul(p01, rs), qmul(Q['p02'], Q['R02']), qmul(Q['p03'], Q['R03']), qmul(Q['p12'], Q['R12']), qmul(Q['p13'], Q['R13']), qmul(p23, Q['R'])); m0, m1 = qmul(Q['ep'], Q['w0']), qmul(Q['ep'], Q['w1'])
    E = qmul(qmul(Q['ep'], Q['ww']), qmul(Q['A1'], rs))
    for a, b, k in ((m0, 'mu2', 1), (m0, 'mu3', 2), (m1, 'mu2', 3), (m1, 'mu3', 4)): E = qadd(E, qmul(qmul(a, Q[b]), P[k]))
    return Q, P, qadd(E, qmul(qmul(Q['mu2'], Q['mu3']), P[5]))


# ---- 2 positions ----
def rtS(R, iR, F, F3, k, d):
    C = qsub(qadd(F, R), F3); c = qmul(qmul(C, iR), Q2.HALF); q = qsub(qmul(c, c), qmul(F, iR)); s = qcst((1 << (64 + k), 0)); qq = cen(qmul(qmul(q, s), s)); y1 = cen(qrsq(qq, d['z1'])); y2 = cen(qmul(y1, qrsq(qmul(qmul(y1, y1), qq), (S, 0))))
    e = cen(qmul(qmul(qq, y2), qcst((1 << (64 - k), 0)))); m1, m2 = cen(qadd(c, e)), cen(qsub(c, e)); return qsub(qsub(qmul(C, iR), m1), m2), qmul(Q2.qf(m1, R, F, F3), iR), qmul(Q2.qf(m2, R, F, F3), iR), m1, m2
def roots6(R, iR, F, F3, d): return Q2.rt(R, iR, F, F3, d['d']) if d['m'] == 0 else Q2.rt3(*rtS(R, iR, F, F3, d['k'], d['d']), d['d'])
def rdat6(R, iR, F, F3):
    """data and (ok, a, b): Newton from constants, split roots, or both roots in one disc"""
    try: d, r = Q2.rdat(R, iR, F, F3); return dict(m=0, k=0, d=d), r
    except Q2.Fail as ex: pass
    q = Q2.rtW(R, iR, F, F3, 0)[1]; q0 = cx(q); wide = math.isqrt(qsup(q) * S) + 1 if cok(q) else None
    if cok(q) and abs(q0) * S > 1e3:
        k = max(0, min(14, int(-math.log2(abs(q0)) / 2))); z = dy(1 / cmath.sqrt(q0 * 4.0 ** k))
        try: o = rtS(R, iR, F, F3, k, dict(z1=z)); a, t1, t2, m1, m2 = o; ok = cok(a) and cok(t1) and cok(t2)
        except Exception: ok = False
        if ok:
            De = Q2.low(qsub(m1, m2)); a_ = qsup(a); rs = []
            for t in (t1, t2):
                t = qsup(t); b = De - a_
                if b <= 0 or b * b <= 4 * t * S: break
                r = (b - math.isqrt(b * b - 4 * t * S)) // 2 + 1
                while not Q2.rtest(a_, t, De, r) and 2 * r < b: r += r // 64 + 1
                if not Q2.rtest(a_, t, De, r): break
                rs.append(r)
            if len(rs) == 2 and (wide is None or max(rs) < wide):
                d = dict(z1=z, z2=(0, 0), De=De, r1=rs[0], r2=rs[1]); r = Q2.rt3(a, t1, t2, m1, m2, d)
                if r[0]: return dict(m=1, k=k, d=d), r
    try: d, r = Q2.rdat5(R, iR, F, F3)
    except Q2.Fail as ex: raise Fail('roots: %s' % ex)
    return dict(m=0, k=0, d=d), r


# ---- 3 reduced system ----
def AH(Q, big, z0, z1, x0, x1): return Q2.geoA(Q, big, z0, z1, x0, x1)[0]
def tmatQ(Cq, A): AT = list(zip(*A)); return [[qsub(Q2.E5[i][j], Q2.qdot(Cq[i], AT[j])) for j in IDX] for i in IDX]
def tmat(C, A): return tmatQ([[qcst(v) for v in r] for r in C], A)
def mm5(X, Y): YT = list(zip(*Y)); return [[Q2.qdot(X[i], YT[j]) for j in IDX] for i in IDX]
TW5 = [[q2(ONE) if i == j else ZERO for j in IDX] for i in IDX]
def nwC(Cq, A):
    """one Newton step of the inverse in models: C (2 - A C)"""
    P = mm5(A, Cq); return [[cen(v) for v in r] for r in mm5(Cq, [[qsub(TW5[i][j], P[i][j]) for j in IDX] for i in IDX])]
def CH(C, A, n):
    Cq = [[qcst(v) for v in r] for r in C]
    for _ in range(n): Cq = nwC(Cq, A)
    return Cq
def rhsR(e1, gb, dg): return [ZERO, ZERO, q2(qmul(e1, gb)), q2(dg), ZERO]
def corR(Cq, A, g, x): v = [qsub(g[i], Q2.qdot(A[i], x)) for i in IDX]; return [Q2.qdot(r, v) for r in Cq]
def iterR(Cq, A, g, n):
    x = [ZERO] * 5
    for _ in range(n): d = corR(Cq, A, g, x); x = [cen(qadd(x[k], d[k])) for k in IDX]
    return x
rowN = lambda t, R: sum(a * b for a, b in zip(t, R)) // S + 1
def resR(ts, d, R): return all(cok(v) for v in d) and all(rowN(ts[i], R) + qsup(d[i]) < R[i] for i in IDX)
def radii(ts, d):
    if not all(cok(v) for v in d): return None
    dl = [qsup(v) for v in d]; R = [2 * v + 4 for v in dl]
    for _ in range(400):
        n = [rowN(ts[i], R) + dl[i] + 1 for i in IDX]
        if all(n[i] <= R[i] for i in IDX): return R
        if max(n) > 1 << 78: return None
        R = [max(R[i], n[i] + n[i] // 32) for i in IDX]
    return None
def gbq(Q, g): return qsub(qadd(qmul(Q['w0'], g[0]), qmul(Q['w1'], g[1])), qmul(Q['i1'], qadd(qmul(Q['mu2'], g[2]), qmul(Q['mu3'], g[3]))))
dgq = lambda g: qsub(g[0], g[1])
szQ = lambda Q, big: Q['S'] if big else ONE
swQ = lambda Q, big: ONE if big else Q['S']
def hval(Q, big, X, g): return qadd(qmul(X[0], gbq(Q, g)), qmul(Q['ww'], qmul(qmul(szQ(Q, big), X[1]), dgq(g))))
def solZW(Q, big, Z, W, y, g, X):
    wz = qmul(szQ(Q, big), X[1]); e0 = qadd(X[0], qmul(Q['w1'], wz)); e1 = qsub(X[0], qmul(Q['w0'], wz)); D = qsub(ZERO, qmul(qmul(Q['ep'], Q['i1']), X[0])); th = qmul(e0, qmul(y[0], y[0]))
    G = qsub(qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], g[0]), qmul(Q['w1'], g[1]))), qadd(qmul(Q['mu2'], g[2]), qmul(Q['mu3'], g[3]))), qmul(Q['ep'], X[2])); wW = qmul(swQ(Q, big), X[3]); eq = qmul(Q['ep'], X[4])
    f = [qadd(qadd(G, X[2]), qmul(Q['w1'], wW)), qsub(qadd(G, X[2]), qmul(Q['w0'], wW)), qsub(G, qmul(Q['s3'], eq)), qadd(G, qmul(Q['s2'], eq))]
    return [qsub(e, qmul(th, Z[k])) for k, e in enumerate((e0, e1, D, D))], [qadd(f[k], qmul(th, W[k])) for k in range(4)]


# ---- 4 codes ----
class Pr:
    """what the codes of one pairing share"""
    def __init__(s, Q, P6, z0, z1, x0, x1, p):
        s.Q, s.P, s.p = Q, P6, p; s.Z, s.W, s.m = T.ZHq(Q, z0, z1), T.WHq(Q, x0, x1), T.MHq(Q); s.y = [qrsq(s.Z[k], p['y'][k]) for k in range(4)]; s.oky = all(cok(v) for v in s.y); s.A = AH(Q, p['big'], z0, z1, x0, x1); s.e1 = qsub(ONE, Q['ep']); s.w, s.iw, s.iv, s.z, s.qc, s.gc = {}, {}, {}, {}, {}, {}; s.Cq = None
    def mat(s, C, nc=0): s.C = C; s.Cq = CH(C, s.A, nc); s.T = tmatQ(s.Cq, s.A); return all(cok(v) for r in s.T for v in r)
    def psq(s, c):
        if c not in s.w: s.w[c] = T.psq(s.Q['a0'], s.Q['a1'], s.Q['a2'], s.y, c)
        return s.w[c]
    def q(s, a, b):
        if (a, b) not in s.qc:
            if a not in s.iw: s.iw[a] = qmul(QI, s.psq(a))
            if b not in s.iv: s.iv[b] = qinv(s.psq(b))
            s.qc[a, b] = qmul(s.iw[a], s.iv[b])
        return s.qc[a, b]
    def nz(s, c):
        if c not in s.z: s.z[c] = bool(qnz(s.psq(c), 0))
        return s.z[c]
    def g(s, a, b):
        if (a, b) not in s.gc: g = T.gHq(s.y, a, b, s.q(a, b)); s.gc[a, b] = (g, rhsR(s.e1, gbq(s.Q, g), dgq(g)))
        return s.gc[a, b]
    def x(s, a, b, it): g, r = s.g(a, b); return iterR(s.Cq, s.A, r, it)
def three(p, a, b, t, g, X):
    dz, dw = solZW(p.Q, p.p['big'], p.Z, p.W, p.y, g, X); rq = qwid(qcst(((t['RL'] + t['RH']) // 2, 0)), (t['RH'] - t['RL']) // 2 + 1); bb = [qmul(p.m[k], g[k]) for k in range(4)]
    return T.t3Aq(p.m, p.W, p.y, a, b, T.qpw(rq, 5)), T.scq(p.m, p.y, a, b, rq), T.t3Kq(p.m, p.Z, p.W, p.y, dz, dw, bb, p.P)
def codeHr(p, Eh, Dh, a, b, kd, it, R, t):
    """'' = passes"""
    q = p.q(a, b)
    if not (p.nz(a) or p.nz(b)): return 'w and v'
    if kd == 0: return '' if T.t1Ex(q, t['cq']) else 't1Ex'
    g, r = p.g(a, b); x = p.x(a, b, it)
    if not resR(p.p['ts'], corR(p.Cq, p.A, r, x), R): return 'residual'
    X = [qwid(x[k], R[k]) for k in IDX]
    if kd == 1: return '' if qnz(hval(p.Q, p.p['big'], X, g), 0) else 'H'
    if t['RL'] == 0: ok = T.t1Hi(q, t['cq'], t['hi']) and t['lo'] == 0
    else: ok = T.t1Bd(q, t['cq'], t['lo'], t['hi'])
    if not (ok and t['RL'] <= t['RH'] and t['RL'] ** 3 <= t['lo'] * S2 and t['hi'] * S2 <= t['RH'] ** 3): return 'r'
    return '' if T.dsOK(*three(p, a, b, t, g, X), Eh, Dh, t) else 'modes'
def enH(Q, E, B):
    d = qsub(E, qcst(B['ce'])); e = qsub(E, qcst(B['cE'])); f = qsub(qsub(E, T.S0q(Q)), qcst(B['cD']))
    return cok(d) and 2 * abs(B['ce'][1]) + 3 * qsup(d) < B['ce'][0] and cok(e) and T.jRe(e) <= B['cE'][0] and B['cE'][0] + T.jRe(e) <= B['Eh'] and cok(f) and B['cD'][0] + T.jRe(f) <= B['Dh']
def boxH(rot, c, B, why=None):
    """exact copy of LBHCNT.boxH rot c B"""
    why = [] if why is None else why; Q, P6, E = front(c, rot)
    if not enH(Q, E, B): why.append('energy'); return False
    r, s = roots6(Q['R'], Q['iR'], Q['R02'], Q['R03'], B['r0']), roots6(Q['R'], Q['iR'], Q['R12'], Q['R13'], B['r1'])
    if not (r[0] and s[0]): why.append('roots'); return False
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        p = B['p%d%d' % (k >> 1, k & 1)]
        if p is None:
            if not qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): why.append('orientation %d' % k); return False
            continue
        pr = Pr(Q, P6, z0, z1, qmul(Q['R'], o0), qmul(Q['R'], o1), p)
        if not (pr.oky and pr.mat(p['C'], p.get('nc', 0)) and all(qsup(pr.T[i][j]) <= p['ts'][i][j] for i in IDX for j in IDX)): why.append('matrix %d' % k); return False
        memo = {}
        for i in range(256):
            kk, j = p['tl'][i]; a, b, kd, it, R, v = p['reps'][j]
            if not T.orb(kk, i % 16, i // 16, a, b): why.append('orbit'); return False
            if j not in memo: memo[j] = codeHr(pr, B['Eh'], B['Dh'], a, b, kd, it, R, v)
            if memo[j]: why.append('orientation %d code %d %d: %s' % (k, a, b, memo[j])); return False
    return True


# ---- the search ----
def t3_search(p, Eh, Dh, a, b, g, X, t, rec):
    A, SC, K = three(p, a, b, t, g, X); RL, RH = t['RL'], t['RH']; TS = T.cb_up(T.up(12 * max(Dh, 0) * S ** 5, (S2 + RL ** 2) * (11 * S - 4 * Eh))); TR = T.up(TS * TS, S); KP = T.cb_up(T.up(27 * RH ** 12, 8 * S * (S2 + RL ** 2) ** 4)); best = None
    for nd in (True, False):
        gg, sg, ok = T.facG(nd, SC); aa, kk = qmul(A, gg), qmul(K, gg)
        if not (ok and cok(aa) and cok(kk)): continue
        ra, rk = k0(aa), k0(kk); Ja, Jk = qsup(qsub(aa, qcst(ra))), qsup(qsub(kk, qcst(rk))); m, i, md = T.best_dir(complex(*ra) / S, complex(*rk) / S, Ja / S, Jk / S, RL / S, RH / S, TR / S, KP / S, sg / S)
        if m >= rec.get('margin', -1): rec.update(aa=aa, kk=kk, margin=m, nd=nd, a=abs(complex(*ra)) / S, Ja=Ja / S, k=abs(complex(*rk)) / S, Jk=Jk / S, TR=TR / S, mode='D' if md else 'S')
        if i is None or m <= 1: continue
        e = cmath.exp(2j * math.pi * i / 1440) * (1 - 2 ** -40); u = dict(t, ex=False, md=md, e=(int(e.real * S), int(e.imag * S)), ra=ra, rk=rk, KP=0 if md else KP, TS=0 if md else TS, TR=0 if md else TR, nd=nd)
        if T.dsOK(A, SC, K, Eh, Dh, u) and (best is None or m > 1.05 * best[0]): best = (m, u)
    return best
def code_search(p, Eh, Dh, a, b, its):
    """(kd, it, R, v, margin) or (None, .., reason)"""
    if not (p.nz(a) or p.nz(b)): return None, 0, None, None, 0, 'w and v'
    q = p.q(a, b)
    if not cok(q): return None, 0, None, None, 0, 'disc of i w / v'
    cq = k0(q); d = qsub(q, qcst(cq)); Z = [0] * 5; m1 = max(abs(cq[1]) / (T.jIm(d) + 1), -cq[0] / (T.jRe(d) + 1))
    if T.t1Ex(q, cq): return 0, 0, Z, dict(T.T0, cq=cq), m1, ''
    g, r = p.g(a, b); J = T.jRe(d); lo, hi = max(0, cq[0] - J), max(1, cq[0] + J); RL, RH = T.iroot(lo * S2, 3), T.cb_up(hi * S2); lo = 0 if RL == 0 else lo; why = 'T1 %.2f' % m1; best = None
    for it in its:
        x = p.x(a, b, it); R = radii(p.p['ts'], corR(p.Cq, p.A, r, x))
        if R is None: why += ' radii'; continue
        X = [qwid(x[k], R[k]) for k in IDX]; h = hval(p.Q, p.p['big'], X, g); hc = abs(cx(h)); hr = qsup(qsub(h, qcst(k0(h)))) / S; mh = hc / hr if hr else 9e9
        if cok(h) and qnz(h, 0): return 1, it, R, T.T0, mh, ''
        rec = {}; w = t3_search(p, Eh, Dh, a, b, g, X, dict(T.T0, cq=cq, lo=lo, hi=hi, RL=RL, RH=RH), rec)
        if w and (best is None or w[0] > 1.05 * best[4]): best = (2, it, R, w[1], w[0], '')
        why = 'T1 %.2f H %.2f T3 %.2f (h %.2g +- %.1e, a %.3g +- %.1e, k %.2g +- %.1e, TR %.4f, r3 %.4g .. %.4g)' % (m1, mh, rec.get('margin', 0), hc, hr, rec.get('a', 0), rec.get('Ja', 0), rec.get('k', 0), rec.get('Jk', 0), rec.get('TR', 0), lo / S, hi / S)
        if best and best[4] > 1.3: break
    return best or (None, 0, None, None, max(m1, mh if 'mh' in dir() else 0), why)
NC = int(os.environ.get('NC', '2'))
def search(c, rot, its=(2, 3), stop=1, nc=None):
    """(B, info): info['fails'] = open codes (at most stop orientations are finished after the first fail)"""
    Q, P6, E = front(c, rot); info = dict(fails=[], n={}, worst={}, codes=[]); bad = [k for k, v in Q.items() if not cok(v)] + [i for i, v in enumerate(P6) if not cok(v)]
    if bad: raise Fail('base ' + ' '.join(map(str, bad)))
    r0, r = rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13']); info['pos'] = (r0['m'], r[1][1] / S, r1['m'], s[1][1] / S)
    cE = k0(E); d = qsub(E, qcst(cE)); G = qsub(E, T.S0q(Q)); cD = k0(G)
    if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): raise Fail('rotations: E %.4g%+.4gi radius %.3g' % (cE[0] / S, cE[1] / S, qsup(d) / S))
    B = dict(r0=r0, r1=r1, ce=cE, cE=cE, cD=cD, Eh=cE[0] + T.jRe(d), Dh=max(0, cD[0] + T.jRe(qsub(G, qcst(cD))))); info['E'] = cE[0] / S
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1); B[nm] = None
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        x0, x1 = qmul(Q['R'], o0), qmul(Q['R'], o1); Z = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Z) < 1e-12: raise Fail(nm + ': body at the centre of mass')
        p = dict(big=0 if Q2.msup(qsub(z0, z1)[0]) >= Q2.msup(qsub(x0, x1)[0]) else 1, y=[dy(1 / cmath.sqrt(cx(x))) for x in Z]); pr = Pr(Q, P6, z0, z1, x0, x1, p)
        if not pr.oky: raise Fail(nm + ': square roots')
        if not all(cok(v) for q in pr.A for v in q): raise Fail(nm + ': matrix')
        C0 = Q2.finv([[cx(v) for v in q] for q in pr.A])
        nc = NC if nc is None else nc
        if C0 is None or not pr.mat([[dy(v) for v in q] for q in C0], nc): raise Fail(nm + ': inverse')
        p['C'] = pr.C; p['nc'] = nc; p['ts'] = [[qsup(v) for v in q] for q in pr.T]; info['row'] = max(info.get('row', 0), max(sum(q) for q in p['ts']) / S); tl = [None] * 256; reps = []; nf = 0
        for i in range(256):
            if tl[i] is not None: continue
            a, b = i % 16, i // 16; O = [(a, b), (b, 15 - a), (15 - a, 15 - b), (15 - b, a)]; O.sort(key=lambda c: abs(cx(pr.psq(c[0]))) - abs(cx(pr.psq(c[1])))); best = None
            for a_, b_ in O[:2]:
                w = code_search(pr, B['Eh'], B['Dh'], a_, b_, its)
                if best is None or (w[0] is not None and best[2][0] is None): best = (a_, b_, w)
                if w[0] is not None: break
            a_, b_, w = best; kd = w[0]
            if kd is None: info['fails'].append('%s code %d %d: %s' % (nm, a_, b_, w[5])); nf += 1; kd, w = 0, (0, 0, [0] * 5, T.T0, w[4], '')
            else: n = 'TH3'[kd]; info['n'][n] = info['n'].get(n, 0) + 1; info['worst'][n] = min(info['worst'].get(n, 9e9), w[4])
            if kd == 2: info['codes'].append((nm, a_, b_, w[4]))
            j = len(reps); reps.append((a_, b_, kd, w[1], w[2], w[3]))
            for k_, (x_, y_) in enumerate(((a_, b_), (15 - b_, a_), (15 - a_, 15 - b_), (b_, 15 - a_))): tl[x_ + 16 * y_] = (k_, j)
            if nf >= stop > 0: return None, info
        p.update(tl=tl, reps=reps); B[nm] = p
    return B, info
