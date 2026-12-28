#!/usr/bin/env python3
"""dz_twin_v1.py: the shifted H of a DOUBLE ZERO (twin of the Lean pack to come), and pair tubes in table form.
Shifted H: a solution X of the core equations has  M X = r  and  l . X = 0  (l = last row of the reduced system).  So (M + h l) X = r for every constant vector h.
At a double zero M is singular, M + h l is not, if l does not vanish on the kernel.  X lies in the discs of the solved shifted system; if l . X is not 0 there, no such X exists."""
import sys, os, math, cmath, json, random
sys.dont_write_bytecode = True; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import kz_twin_v2 as Z
T, HV, M, Q2, S = Z.T, Z.HV, Z.M, Z.Q2, Z.S
qmul, qadd, qsub, qcst, qwid, qsup, qrsq, qinv, cok, cx, dy, k0, ONE = Z.qmul, Z.qadd, Z.qsub, Z.qcst, Z.qwid, Z.qsup, Z.qrsq, Z.qinv, Z.cok, Z.cx, Z.dy, Z.k0, Z.ONE
qnz, H, IDX, ZERO = M.qnz, M.H, M.IDX, M.ZERO
# ---- shifted system ----
def lrow(p, g):
    """the last equation as a row in X"""
    Q, big = p.Q, p.p['big']
    if M.isM(p): return [ZERO, ZERO, qmul(qsub(ONE, Q['ep']), H.gbq(Q, g)), qmul(Q['ww'], qmul(H.swQ(Q, big), H.dgq(g))), qsub(qmul(qmul(Q['mu3'], Q['s2']), g[3]), qmul(qmul(Q['mu2'], Q['s3']), g[2]))]
    return [H.gbq(Q, g), qmul(Q['ww'], qmul(H.szQ(Q, big), H.dgq(g))), ZERO, ZERO, ZERO]
mv = lambda A, x: [sum(a * b for a, b in zip(r, x)) for r in A]
def unit(v): n = math.sqrt(sum(abs(x) ** 2 for x in v)); return [x / n for x in v], n
def small(A0):
    """smallest singular pair (u, v, s): A v = s u"""
    A1 = [[A0[i][j] + 1e-12 * complex(random.random(), random.random()) for j in IDX] for i in IDX]; B = Q2.finv(A1)
    if B is None: return None
    BH = [[B[j][i].conjugate() for j in IDX] for i in IDX]; u = [complex(random.random(), random.random()) for _ in IDX]
    for _ in range(60): u, _n = unit(mv(BH, mv(B, u)))
    v, n = unit(mv(B, u)); return u, v, 1 / n
def shift(p, a, b, it=3, scale=None):
    """(ok, data, why)"""
    q = p.q(a, b); g, r = p.g(a, b); l = lrow(p, g); A0 = [[cx(v) for v in w] for w in p.A]; l0 = [cx(v) for v in l]; sm = small(A0)
    if sm is None: return None, None, 'small'
    u, v, s = sm; lv = sum(x * y for x, y in zip(l0, v)); nl = math.sqrt(sum(abs(x) ** 2 for x in l0)); nA = max(sum(abs(x) for x in w) for w in A0)
    best = None
    for sc in ([scale] if scale else [.1, .3, 1., 3.]):
        c = sc * (lv.conjugate() / abs(lv)) / nl; h = [dy(x * c) for x in u]; A = [[qadd(p.A[i][j], qmul(qcst(h[i]), l[j])) for j in IDX] for i in IDX]
        C0 = Q2.finv([[cx(x) for x in w] for w in A])
        if C0 is None: continue
        C = [[dy(x) for x in w] for w in C0]; Cq = [[qcst(x) for x in w] for w in C]; Tm = H.tmatQ(Cq, A)
        if not all(cok(x) for w in Tm for x in w): continue
        ts = [[qsup(x) for x in w] for w in Tm]; f = max(sum(w) for w in ts) / S; x = H.iterR(Cq, A, r, it); R = H.radii(ts, H.corR(Cq, A, r, x))
        if R is None: best = best or (0, None, 'radii, factor %.2g, s %.2g, lv/nl %.2g' % (f, s, abs(lv) / nl)); continue
        X = [qwid(x[k], R[k]) for k in IDX]; hv = M.hv(p, X, g); hc = abs(cx(hv)); hr = qsup(qsub(hv, qcst(k0(hv)))) / S; m = hc / hr if hr else 9e9
        ok = cok(hv) and qnz(hv, 0)
        if best is None or m > best[0]: best = (m, dict(h=h, C=C, ts=ts, it=it, R=R) if ok else None, 'h %.3g +- %.2g, factor %.2g, s %.2g, lv/nl %.2g, scale %.1f' % (hc, hr, f, s, abs(lv) / nl, sc))
    return best if best else (0, None, 'no matrix')
def pack(c, rot, its=(2, 3), frames=('plain', 'mirror'), stop=0, verbose=False):
    """codes: T1, H (plain matrix), else shifted H, else T3; returns info"""
    Q, P6, E = H.front(c, rot); info = dict(fails=[], n={}, worst={}, frames={}); bad = [k for k, v in Q.items() if not cok(v)] + [i for i, v in enumerate(P6) if not cok(v)]
    if bad: raise M.Fail('base ' + ' '.join(map(str, bad)))
    r0, r = H.rdat6(Q['R'], Q['iR'], Q['R02'], Q['R03']); r1, s = H.rdat6(Q['R'], Q['iR'], Q['R12'], Q['R13']); info['pos'] = (r0['m'], r[1][1] / S, r1['m'], s[1][1] / S)
    cE = k0(E); d = qsub(E, qcst(cE)); G = qsub(E, T.S0q(Q)); cD = k0(G)
    if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): raise M.Fail('rotations: E %.4g%+.4gi radius %.3g' % (cE[0] / S, cE[1] / S, qsup(d) / S))
    B = dict(r0=r0, r1=r1, ce=cE, cE=cE, cD=cD, Eh=cE[0] + T.jRe(d), Dh=max(0, cD[0] + T.jRe(qsub(G, qcst(cD))))); info['E'] = cE[0] / S
    for k, (z0, z1, o0, o1) in enumerate(T.ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1); B[nm] = None
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): continue
        x0, x1 = qmul(Q['R'], o0), qmul(Q['R'], o1); Zq = T.ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Zq) < 1e-12: raise M.Fail(nm + ': body at the centre of mass')
        y = [dy(1 / cmath.sqrt(cx(x))) for x in Zq]; cand = []
        for fr in frames:
            for big in (0, 1): p = dict(big=big, y=y); pr = (M.PrM if fr == 'mirror' else H.Pr)(Q, P6, z0, z1, x0, x1, p); f, C = M.factor(pr); cand.append((9 if f is None else f, fr, big, pr, p, C))
        cand.sort(key=lambda w: w[0]); f, fr, big, pr, p, C = cand[0]; info['frames'][nm] = '%s big %d factor %.3g' % (fr, big, f); plain = C is not None and f < .9
        if plain: p.update(C=C, nc=0, ts=[[qsup(v) for v in q] for q in pr.T], mir=(fr == 'mirror'))
        done = set()
        for i in range(256):
            if i in done: continue
            a, b = i % 16, i // 16; O = [(a, b), (b, 15 - a), (15 - a, 15 - b), (15 - b, a)]; done.update(x + 16 * w for x, w in O); O.sort(key=lambda c: abs(cx(pr.psq(c[0]))) - abs(cx(pr.psq(c[1])))); got = None; whys = []
            for a_, b_ in O[:2]:
                if not pr.nz(b_): whys.append('v'); continue
                q = pr.q(a_, b_)
                if not cok(q): whys.append('q'); continue
                cq = k0(q); dq = qsub(q, qcst(cq)); m1 = max(abs(cq[1]) / (T.jIm(dq) + 1), -cq[0] / (T.jRe(dq) + 1))
                if T.t1Ex(q, cq): got = ('T', m1); break
                if plain:
                    w = M.code_searchX(pr, B['Eh'], B['Dh'], a_, b_, its)
                    if w[0] == 1: got = ('H', w[4]); break
                for _k, (e, fr2, big2, pr2, p2, C2) in enumerate(cand):
                    m, dat, why = shift(pr2, a_, b_)
                    if dat: got = ('S', m); break
                    whys.append('T1 %.2f %s%d %s' % (m1, fr2[0], big2, why))
                if got: break
                if plain and w[0] == 2: got = ('3', w[4]); break
            if got: info['n'][got[0]] = info['n'].get(got[0], 0) + 1; info['worst'][got[0]] = min(info['worst'].get(got[0], 9e9), got[1])
            else:
                info['fails'].append('%s code %d %d: %s' % (nm, a, b, ' | '.join(whys)))
                if stop and len(info['fails']) >= stop: return info
    return info
# ---- pair tubes in the form ----
E98 = [(0, -3, -2), (0, -7, -2), (0, -6, 1), (0, 9, 1), (0, 13, 2), (0, 5, 0), (0, 5, 0), (0, 6, 0), (0, 2, 0), (0, -1, 0)]
E175 = [(0, 6, -2), (0, -7, -2), (0, -6, 1), (0, 8, 1), (0, 2, 2), (0, 1, 0), (0, 0, 0), (0, 7, 0), (0, 2, 0), (0, 0, 0)]
class Tube:
    def __init__(s, d, dg=6):
        s.id, s.J, s.c, s.h, s.dg = d['id'], d['J'], d['c'], d['h'], dg; s.E = E98 if '0098' in d['chart'] else E175; s.e0 = 12 if d['chart'] == 'G0175H2' else 2; s.cf = []; s.rd = []
        for r, P in zip(d['radius'], d['centre_poly']):
            dd = {tuple(m[0]): (int(m[1]), int(m[2])) for m in P}; s.rd.append(int(r * S) + 1 + sum(abs(v[0]) + abs(v[1]) for e, v in dd.items() if sum(e) > dg))
            s.cf.append([[[dd.get((i, j, k), (0, 0)) for k in range(dg + 1 - i - j)] for j in range(dg + 1 - i)] for i in range(dg + 1)])
    def tv(s, A, W): return [qadd(qcst((A[k], 0)), qmul(qcst((W[k], 0)), Z.QV[k])) for k in range(3)]
    def y(s, j, tv): return qwid(Z.evH(lambda l2: Z.evH(lambda l1: Z.evH(qcst, tv[2], l1), tv[1], l2), tv[0], s.cf[j]), s.rd[j])
    def dval(s, q, j=19): return sum(complex(*c) * q[0] ** i * q[1] ** jj * q[2] ** k for i, a in enumerate(s.cf[j]) for jj, b in enumerate(a) for k, c in enumerate(b)) / S
    def models(s, A, W, sh):
        tv = s.tv(A, W); y = {j: s.y(j, tv) for j in range(20)}; x = [qadd(qcst((s.c[k], 0)), qmul(qcst((s.h[k], 0)), tv[k])) for k in range(3)]
        def pw(z, n):
            r = ONE
            for _ in range(abs(n)): r = qmul(r, z)
            return qinv(r) if n < 0 else r
        h = [y[10 + j] if j < s.J else ONE if j == s.J else y[9 + j] for j in range(10)]; sq = qmul(x[2], qrsq(x[2], dy(1 / cmath.sqrt(cx(x[2])))))
        if sh[0] == 'disc': X = [qwid(y[j], sh[1] * qsup(h[j]) // S + 1) for j in range(10)]
        else: d = qmul(y[19], qrsq(y[19], sh[1])); X = [qadd(y[j], qmul(d, h[j])) for j in range(10)]
        u = [qmul(qmul(pw(x[1], s.E[j][1]), pw(x[2], s.E[j][2])), X[j]) for j in range(10)]; u = [qmul(sq, v) if j < 4 else v for j, v in enumerate(u)]
        i0 = pw(x[0], s.e0)   # 1/rho0
        x23 = pw(x[2], 3); x12 = pw(x[1], 12); a2 = x12; a1 = qmul(x23, x12); a0 = qmul(i0, a1); return dict(a=(a0, a1, a2), u=u, y=y, x=x)
# ---- front from the masses relative to body 3: a0 = 1/rho2, a1 = rho0/rho2, a2 = rho1/rho2 (uniform to infinite masses of bodies 1, 2, 3) ----
_base0 = T.baseDM
def baseDM(D):
    if 'a' not in D: return _base0(D)
    a0, a1, a2 = D['a']; u = D['u']; s01 = qadd(a0, a1); s23 = qadd(a2, ONE); st = qadd(s01, s23); im = qinv(st); i01 = qinv(s01); i23 = qinv(s23); ep = qmul(s01, im); i1 = qmul(st, i23); w0 = qmul(a0, i01); w1 = qmul(a1, i01); p = lambda a, b: qadd(ONE, qmul(u[a], u[b])); q = qmul(p(2, 3), u[9])
    return dict(a0=a0, a1=a1, a2=a2, w0=w0, w1=w1, ep=ep, i1=i1, ka=qadd(ONE, qmul(ep, i1)), mu2=qmul(a2, im), mu3=im, s2=qmul(a2, i23), s3=i23, ww=qmul(w0, w1), R02=u[5], R03=u[6], R12=u[7], R13=u[8], p02=p(0, 2), p03=p(0, 3), p12=p(1, 2), p13=p(1, 3),
                R=u[9], iR=qinv(u[9]), N23=qmul(qmul(q, q), p(2, 3)), r01=u[4], ir=qinv(u[4]), A1=qmul(ep, p(0, 1)), S=ONE)
T.baseDM = baseDM
