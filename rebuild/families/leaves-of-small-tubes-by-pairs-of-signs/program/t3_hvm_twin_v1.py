# t3_hvm_twin_v1.py: exact twin of C13EDS.HvMirDefV1 (boxHX: the heavy pack with a flag "mirror" per position pairing,
# front of the tube models) on top of the t3_hv_twin_v1 (imported, not copied).  A mirrored pairing: matrix AH at the mirrored position discs
# (iR x0, iR x1, R z0, R z1), right side rhsMq (b0 of C13EDS.sys_shift), H of the mirror (hvalM), dz / dw from solZqM / solWqM (C13EDS.MirrorDiscV1).
# Per pairing the frame (plain / mirror) and 'big' are chosen by the smaller contraction factor of the constant inverse (Lean's matH has no Newton steps).
import sys, os, math, cmath
T3 = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [T3]
sys.dont_write_bytecode = True
import t3_hv_twin_v1 as H   # noqa: E402
T, Q2, S, S2, IDX = H.T, H.Q2, H.S, H.S2, H.IDX
qmul, qadd, qsub, qcst, qwid, qsup, qnz, cok, cx, dy, k0, qinv = H.qmul, H.qadd, H.qsub, H.qcst, H.qwid, H.qsup, H.qnz, H.cok, H.cx, H.dy, H.k0, H.qinv
ONE, ZERO, q2 = H.ONE, H.ZERO, H.q2
Fail = H.Fail
_three0 = H.three   # the twin's own three (t3_searchX patches H.three for the call)


def mirA(Q, g):
    return qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], qmul(Q['iR'], g[0])), qmul(Q['w1'], qmul(Q['iR'], g[1])))),
                qadd(qmul(Q['mu2'], qmul(Q['iR'], g[2])), qmul(Q['mu3'], qmul(Q['iR'], g[3]))))
def rhsMq(Q, g):
    A = mirA(Q, g)
    return [q2(qsub(qadd(qmul(Q['w0'], qmul(Q['iR'], g[0])), qmul(Q['w1'], qmul(Q['iR'], g[1]))), A)), q2(qsub(qmul(Q['iR'], g[0]), qmul(Q['iR'], g[1]))),
            ZERO, ZERO, q2(qmul(qsub(qmul(Q['iR'], g[3]), A), H.qinvR(Q['ep'])))]
def hvalM(Q, big, X, g):
    return qadd(qadd(qmul(qmul(qsub(ONE, Q['ep']), X[2]), H.gbq(Q, g)), qmul(Q['ww'], qmul(qmul(H.swQ(Q, big), X[3]), H.dgq(g)))),
                qmul(qsub(qmul(qmul(Q['mu3'], Q['s2']), g[3]), qmul(qmul(Q['mu2'], Q['s3']), g[2])), X[4]))
def mirF(Q, big, X):
    G = lambda: qsub(ZERO, qmul(Q['ep'], X[2]))
    return [qadd(qadd(G(), X[2]), qmul(Q['w1'], qmul(H.swQ(Q, big), X[3]))), qsub(qadd(G(), X[2]), qmul(Q['w0'], qmul(H.swQ(Q, big), X[3]))),
            qsub(G(), qmul(Q['s3'], qmul(Q['ep'], X[4]))), qadd(G(), qmul(Q['s2'], qmul(Q['ep'], X[4])))]
def mirE(Q, big, g, X):
    A = mirA(Q, g); E = qadd(X[0], A); D = qmul(Q['i1'], qsub(A, qmul(Q['ep'], E)))
    return [qadd(E, qmul(Q['w1'], qmul(H.szQ(Q, big), X[1]))), qsub(E, qmul(Q['w0'], qmul(H.szQ(Q, big), X[1]))), D, D]
def solZWM(Q, big, Z, W, y, g, X):
    f = mirF(Q, big, X); e = mirE(Q, big, g, X); th = qmul(f[0], qmul(y[0], y[0]))
    return [qmul(Q['iR'], qsub(f[k], qmul(th, Z[k]))) for k in range(4)], [qadd(qmul(Q['R'], e[k]), qmul(qmul(Q['iR'], th), W[k])) for k in range(4)]


class PrM(H.Pr):
    """a pairing solved in the MIRRORED frame (same Z W y of the original positions)"""
    def __init__(s, Q, P6, z0, z1, x0, x1, p):
        super().__init__(Q, P6, z0, z1, x0, x1, p); s.mir = True
        s.A = H.AH(Q, p['big'], qmul(Q['iR'], x0), qmul(Q['iR'], x1), qmul(Q['R'], z0), qmul(Q['R'], z1))
    def g(s, a, b):
        if (a, b) not in s.gc: g = T.gHq(s.y, a, b, s.q(a, b)); s.gc[a, b] = (g, rhsMq(s.Q, g))
        return s.gc[a, b]
def threeM(p, a, b, t, g, X):
    dz, dw = solZWM(p.Q, p.p['big'], p.Z, p.W, p.y, g, X); rq = qwid(qcst(((t['RL'] + t['RH']) // 2, 0)), (t['RH'] - t['RL']) // 2 + 1); bb = [qmul(p.m[k], g[k]) for k in range(4)]
    return T.t3Aq(p.m, p.W, p.y, a, b, T.qpw(rq, 5)), T.scq(p.m, p.y, a, b, rq), T.t3Kq(p.m, p.Z, p.W, p.y, dz, dw, bb, p.P)
def isM(p): return getattr(p, 'mir', False)
def hv(p, X, g): return hvalM(p.Q, p.p['big'], X, g) if isM(p) else H.hval(p.Q, p.p['big'], X, g)
def th3(p, a, b, t, g, X): return threeM(p, a, b, t, g, X) if isM(p) else _three0(p, a, b, t, g, X)


def codeHrX(p, Eh, Dh, a, b, kd, it, R, t):
    """'' = passes (copy of the twin's codeHr, H and T3 of the mirror for a mirrored pairing)"""
    q = p.q(a, b)
    if not (p.nz(a) or p.nz(b)): return 'w and v'
    if kd == 0: return '' if T.t1Ex(q, t['cq']) else 't1Ex'
    g, r = p.g(a, b); x = p.x(a, b, it)
    if not H.resR(p.p['ts'], H.corR(p.Cq, p.A, r, x), R): return 'residual'
    X = [qwid(x[k], R[k]) for k in IDX]
    if kd == 1: return '' if qnz(hv(p, X, g), 0) else 'H'
    if t['RL'] == 0: ok = T.t1Hi(q, t['cq'], t['hi']) and t['lo'] == 0
    else: ok = T.t1Bd(q, t['cq'], t['lo'], t['hi'])
    if not (ok and t['RL'] <= t['RH'] and t['RL'] ** 3 <= t['lo'] * S2 and t['hi'] * S2 <= t['RH'] ** 3): return 'r'
    return '' if T.dsOK(*th3(p, a, b, t, g, X), Eh, Dh, t) else 'modes'


def t3_searchX(p, Eh, Dh, a, b, g, X, t, rec):
    """the twin's t3_search with the mirrored three numbers for a mirrored pairing"""
    old = H.three
    try:
        H.three = th3
        return H.t3_search(p, Eh, Dh, a, b, g, X, t, rec)
    finally:
        H.three = old


CUL = {}   # the quantities of the last failed code (for the choice of the next cut)
def code_searchX(p, Eh, Dh, a, b, its):
    """copy of the twin's code_search with hv / t3_searchX"""
    if not (p.nz(a) or p.nz(b)): return None, 0, None, None, 0, 'w and v'
    q = p.q(a, b)
    if not cok(q): return None, 0, None, None, 0, 'disc of i w / v'
    cq = k0(q); d = qsub(q, qcst(cq)); Z = [0] * 5; m1 = max(abs(cq[1]) / (T.jIm(d) + 1), -cq[0] / (T.jRe(d) + 1))
    if T.t1Ex(q, cq): return 0, 0, Z, dict(T.T0, cq=cq), m1, ''
    g, r = p.g(a, b); J = T.jRe(d); lo, hi = max(0, cq[0] - J), max(1, cq[0] + J); RL, RH = T.iroot(lo * S2, 3), T.cb_up(hi * S2); lo = 0 if RL == 0 else lo; why = 'T1 %.2f' % m1; best = None; mh = 0
    for it in its:
        x = p.x(a, b, it); R = H.radii(p.p['ts'], H.corR(p.Cq, p.A, r, x))
        if R is None: why += ' radii'; continue
        X = [qwid(x[k], R[k]) for k in IDX]; h = hv(p, X, g); hc = abs(cx(h)); hr = qsup(qsub(h, qcst(k0(h)))) / S; mh = hc / hr if hr else 9e9
        if cok(h) and qnz(h, 0): return 1, it, R, T.T0, mh, ''
        rec = {}; w = t3_searchX(p, Eh, Dh, a, b, g, X, dict(T.T0, cq=cq, lo=lo, hi=hi, RL=RL, RH=RH), rec)
        if w and (best is None or w[0] > 1.05 * best[4]): best = (2, it, R, w[1], w[0], '')
        why = 'T1 %.2f H %.2f T3 %.2f (h %.2g +- %.1e, a %.3g +- %.1e, k %.2g +- %.1e, TR %.4f, r3 %.4g .. %.4g)%s' % (m1, mh, rec.get('margin', 0), hc, hr, rec.get('a', 0), rec.get('Ja', 0), rec.get('k', 0), rec.get('Jk', 0), rec.get('TR', 0), lo / S, hi / S, ' [mirror]' if isM(p) else '')
        if best and best[4] > 1.3: break
    if best is None: CUL.clear(); CUL.update(m1=m1, q=q, im=abs(cq[1]) / (T.jIm(d) + 1) >= -cq[0] / (T.jRe(d) + 1), mh=mh, h=locals().get('h'), m3=(locals().get('rec') or {}).get('margin', 0), aa=(locals().get('rec') or {}).get('aa'), kk=(locals().get('rec') or {}).get('kk'))
    return best or (None, 0, None, None, max(m1, mh), why)


def factor(pr):
    """contraction factor of the constant inverse (None = not usable)"""
    if not pr.oky or not all(cok(v) for q in pr.A for v in q): return None, None
    C0 = Q2.finv([[cx(v) for v in q] for q in pr.A])
    if C0 is None: return None, None
    C = [[dy(v) for v in q] for q in C0]
    if not pr.mat(C, 0): return None, None
    return max(sum(qsup(v) for v in q) for q in pr.T) / S, C


def searchX(c, rot, its=(2, 3), stop=1, frames=('plain', 'mirror')):
    """(B, info) like the twin's search; B['pXY'] has 'mir'; frame and big per pairing by the smaller factor"""
    Q, P6, E = H.front(c, rot); info = dict(fails=[], n={}, worst={}, codes=[], frames={}); bad = [k for k, v in Q.items() if not cok(v)] + [i for i, v in enumerate(P6) if not cok(v)]
    if bad: raise Fail('base ' + ' '.join(map(str, bad)))
    r0, r = H.rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = H.rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13']); info['pos'] = (r0['m'], r[1][1] / S, r1['m'], s[1][1] / S)
    cE = k0(E); d = qsub(E, qcst(cE)); G = qsub(E, T.S0q(Q)); cD = k0(G)
    if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): raise Fail('rotations: E %.4g%+.4gi radius %.3g' % (cE[0] / S, cE[1] / S, qsup(d) / S))
    B = dict(r0=r0, r1=r1, ce=cE, cE=cE, cD=cD, Eh=cE[0] + T.jRe(d), Dh=max(0, cD[0] + T.jRe(qsub(G, qcst(cD))))); info['E'] = cE[0] / S
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1); B[nm] = None
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        x0, x1 = qmul(Q['R'], o0), qmul(Q['R'], o1); Z = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Z) < 1e-12: raise Fail(nm + ': body at the centre of mass')
        y = [dy(1 / cmath.sqrt(cx(x))) for x in Z]; cand = []
        for fr in frames:
            for big in (0, 1):
                p = dict(big=big, y=y); pr = (PrM if fr == 'mirror' else H.Pr)(Q, P6, z0, z1, x0, x1, p); f, C = factor(pr)
                if f is not None: cand.append((f, fr, big, pr, p, C))
        if not cand: raise Fail(nm + ': no usable matrix in any frame')
        cand.sort(key=lambda w: w[0]); f, fr, big, pr, p, C = cand[0]; info['frames'][nm] = '%s big %d factor %.3g' % (fr, big, f)
        p.update(C=C, nc=0, ts=[[qsup(v) for v in q] for q in pr.T], mir=(fr == 'mirror')); info['row'] = max(info.get('row', 0), f); tl = [None] * 256; reps = []; nf = 0
        for i in range(256):
            if tl[i] is not None: continue
            a, b = i % 16, i // 16; O = [(a, b), (b, 15 - a), (15 - a, 15 - b), (15 - b, a)]; O.sort(key=lambda c: abs(cx(pr.psq(c[0]))) - abs(cx(pr.psq(c[1])))); best = None
            for a_, b_ in O[:2]:
                w = code_searchX(pr, B['Eh'], B['Dh'], a_, b_, its)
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


def boxHX(rot, c, B, why=None):
    """exact copy of C13EDS.boxHX k c B (rot = 10 + k: the front of the tube models)"""
    why = [] if why is None else why; Q, P6, E = H.front(c, rot)
    if not H.enH(Q, E, B): why.append('energy'); return False
    r, s = H.roots6(Q['R'], Q['iR'], Q['R02'], Q['R03'], B['r0']), H.roots6(Q['R'], Q['iR'], Q['R12'], Q['R13'], B['r1'])
    if not (r[0] and s[0]): why.append('roots'); return False
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        p = B['p%d%d' % (k >> 1, k & 1)]
        if p is None:
            if not qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): why.append('orientation %d' % k); return False
            continue
        pr = (PrM if p.get('mir') else H.Pr)(Q, P6, z0, z1, qmul(Q['R'], o0), qmul(Q['R'], o1), p)
        if not (pr.oky and pr.mat(p['C'], 0) and all(qsup(pr.T[i][j]) <= p['ts'][i][j] for i in IDX for j in IDX)): why.append('matrix %d' % k); return False
        memo = {}
        for i in range(256):
            kk, j = p['tl'][i]; a, b, kd, it, R, v = p['reps'][j]
            if not T.orb(kk, i % 16, i // 16, a, b): why.append('orbit'); return False
            if j not in memo: memo[j] = codeHrX(pr, B['Eh'], B['Dh'], a, b, kd, it, R, v)
            if memo[j]: why.append('orientation %d code %d %d: %s' % (k, a, b, memo[j])); return False
    return True
