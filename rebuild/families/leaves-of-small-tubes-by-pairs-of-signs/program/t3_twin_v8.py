#!/usr/bin/env python3
"""t3_twin_v8.py: exact whole-number twin of THE T3 PACK U, VERSION 4 OF THE CODE CHECK (orbits of four sign codes, small r, codes with free r): boxUM codeZ tdz0 D B (R3A3E1BT3PackUV1 + LBHCNT.CodeUV4) and regBoxM D R (R3A3E1BT3PackHXV1) with D = models: tubeM (subC c P) (LBHCNT.TubeMV1) or constant discs,
and the search of the data B.  A model = polynomial (degree 4) in three box parameters + radius; unit 2^-64.
D = dict(rho = [3 models], u = [10 models]) (d0 d1 d2 d3 R01 R02 R03 R12 R13 R23).
B = dict(r0, r1, p00, p01, p10, p11 (None or dict(d = dict(y = 4 seeds), tl = 256 codes (k, j), reps = [(a, b, code, f1, f2)])), ce, cE, cD, Eh, Dh);  code = dict(ex, cq, lo, hi, RL, RH, md, e, ra, rk, KP, TS, TR, M, xt, it, dN, R, nd);  M = dict(r, C, s, qN);  nd: divide by S_C (True) or not.
search(D) gives B or raises Fail with the reason; boxU(D, B) is the independent check."""
import sys, os, math, cmath
sys.dont_write_bytecode = True
H_ = os.path.dirname(os.path.abspath(__file__))
HERE_ = os.path.dirname(os.path.abspath(__file__)); os.environ.setdefault('NKPY', HERE_ + '/kit'); sys.path.insert(0, HERE_)
import htwo_twin_v11 as Q2
K = Q2.K; S = Q2.S; ONE, ZERO = Q2.ONE, Q2.ZERO; qmul, qadd, qsub, qcst, qinv, qwid, qsup, qrsq, qnz, cok, cx, dy = Q2.qmul, Q2.qadd, Q2.qsub, Q2.qcst, Q2.qinv, Q2.qwid, Q2.qsup, Q2.qrsq, Q2.qnz, Q2.cok, Q2.cx, Q2.dy
magR1 = lambda p: K.pmagAtSWAR(Q2.L, Q2.AL.sg, Q2.AL.d1, 80, p); jRe = lambda x: magR1(x[0][0]) // 65536 + 1 + x[1]; jIm = lambda x: magR1(x[0][1]) // 65536 + 1 + x[1]


def qpw(b, n):
    if n == 0: return ONE
    x = b
    for _ in range(n - 1): x = qmul(x, b)
    return x


# ---- R3A3E1BT3DiscBaseV2, EnDiscV2 (models), LBHCNT.TubeMV1 ----
def baseDM(D):
    r0, r1, r2 = D['rho']; u = D['u']; mt = qadd(qadd(qadd(ONE, r0), r1), r2); im = qinv(mt); ep = qmul(qadd(ONE, r0), im); i12 = qinv(qadd(r1, r2)); i1 = qmul(mt, i12); w0 = qinv(qadd(ONE, r0)); w1 = qmul(r0, w0); p = lambda a, b: qadd(ONE, qmul(u[a], u[b])); q = qmul(p(2, 3), u[9]); i2 = qinv(r2)
    return dict(a0=i2, a1=qmul(r0, i2), a2=qmul(r1, i2), w0=w0, w1=w1, ep=ep, i1=i1, ka=qadd(ONE, qmul(ep, i1)), mu2=qmul(r1, im), mu3=qmul(r2, im), s2=qmul(r1, i12), s3=qmul(r2, i12), ww=qmul(w0, w1), R02=u[5], R03=u[6], R12=u[7], R13=u[8], p02=p(0, 2), p03=p(0, 3), p12=p(1, 2), p13=p(1, 3),
                R=u[9], iR=qinv(u[9]), N23=qmul(qmul(q, q), p(2, 3)), r01=u[4], ir=qinv(u[4]), A1=qmul(ep, p(0, 1)), S=ONE)
PIJ = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
def ekDM(D):
    im = qinv(qadd(qadd(qadd(ONE, D['rho'][0]), D['rho'][1]), D['rho'][2])); m = [im] + [qmul(D['rho'][k], im) for k in range(3)]; u = D['u']; x = None
    for (a, b), j in zip(PIJ, range(4, 10)): t = qmul(qmul(m[a], m[b]), qmul(qadd(ONE, qmul(u[a], u[b])), u[j])); x = t if x is None else qadd(x, t)
    return x
def PHdM(D, Q): u = D['u']; return (qmul(qmul(Q['A1'], qinv(Q['ep'])), qmul(Q['r01'], Q['S'])), qmul(Q['p02'], Q['R02']), qmul(Q['p03'], Q['R03']), qmul(Q['p12'], Q['R12']), qmul(Q['p13'], Q['R13']), qmul(qadd(ONE, qmul(u[2], u[3])), Q['R']))
def zq(X, n): return qpw(X, n) if n >= 0 else qpw(qinv(X), -n)
def tubeM(c):
    e = Q2.Ct(c); X = (e.xq(0), e.xq(1), e.xn(1)); xpw = lambda v: qmul(qmul(zq(X[0], v[0]), zq(X[1], v[1])), zq(X[2], v[2])); G, E_ = ([tuple(c[k][3 * j:3 * j + 3]) for j in range(n)] for k, n in (('G', 3), ('E', 10)))
    return dict(rho=[qmul(qcst((c['rhoC'][k], 0)), xpw(G[k])) for k in range(3)], u=[qmul(e.gen0(Q2.tu(j), S, E_[j], (0, 0, 0)), xpw(E_[j])) for j in range(10)])
def constM(D): return dict(rho=[qwid(qcst(D['rho'][k]), D['rr'][k]) for k in range(3)], u=[qwid(qcst(D['u'][j]), D['ur'][j]) for j in range(10)])


# ---- R3A3E1BT3SolWV1 (E9q), LBHCNT.SolIV1 ----
C32 = (27670116110564327424, 0)
sum4q = lambda f: qadd(qadd(qadd(f[0], f[1]), f[2]), f[3])
def sum7q(f):
    x = f[0]
    for k in range(1, 7): x = qadd(x, f[k])
    return x
def E9q(m, Z, W, b, P):
    """rows of the force equations: columns dz1 dz2 dz3 dw0 dw1 dw2 dw3 | 1"""
    c = qcst(C32); al, be, de = {}, {}, {}
    for i in range(4):
        for j in range(4):
            if i == j: continue
            mm = qmul(m[i], m[j]); p5 = qmul(c, qpw(P[i][j], 5)); dz, dw = qsub(Z[i], Z[j]), qsub(W[i], W[j])
            al[i, j] = qmul(mm, qsub(qpw(P[i][j], 3), qmul(qmul(p5, dw), dz))); be[i, j] = qmul(mm, qmul(p5, qpw(dz, 2))); de[i, j] = qmul(mm, qmul(p5, qpw(dw, 2)))
    off = lambda f, i: sum4q([ZERO if j == i else f[i, j] for j in range(4)]); neg = lambda x: qsub(ZERO, x)
    zz = lambda i, k: qsub(m[i], off(al, i)) if k == i else al[i, k]; zw = lambda i, k: off(be, i) if k == i else neg(be[i, k]); wz_ = lambda i, k: off(de, i) if k == i else neg(de[i, k])
    VZ = [[zz(i, 1), zz(i, 2), zz(i, 3), zw(i, 0), zw(i, 1), zw(i, 2), zw(i, 3), ZERO] for i in range(4)]; VW = [[wz_(i, 1), wz_(i, 2), wz_(i, 3), zz(i, 0), zz(i, 1), zz(i, 2), zz(i, 3), neg(b[i])] for i in range(4)]
    return VZ + VW + [[b[1], b[2], b[3], ZERO, ZERO, ZERO, ZERO, ZERO]]
sa = lambda r, i: i if i < r else i + 1          # Fin.succAbove
A7q = lambda E, r, i, c: E[sa(r, i)][c]
rhs7q = lambda E, r, i: qsub(ZERO, E[sa(r, i)][7])
wz = lambda s: (1 << (64 - s), 0)
def entI(E, M, i, j): return qsub(ONE if i == j else ZERO, sum7q([qmul(qcst(M['C'][i][k]), qmul(A7q(E, M['r'], k, j), qcst(wz(M['s'][j])))) for k in range(7)]))
def matI(E, M): T = [[entI(E, M, i, j) for j in range(7)] for i in range(7)]; return all(cok(x) for r in T for x in r), max(sum(qsup(x) for x in r) for r in T)
def matChk(E, M): ok, q = matI(E, M); return ok and q <= M['qN'] and M['qN'] < 1 << 64
def corI(E, Eb, M, x):
    v = [qsub(rhs7q(Eb, M['r'], i), sum7q([qmul(A7q(E, M['r'], i, j), x[j]) for j in range(7)])) for i in range(7)]; return [sum7q([qmul(qcst(M['C'][k][i]), v[i]) for i in range(7)]) for k in range(7)]
def iterI(E, Eb, M, x, n):
    for _ in range(min(n, 3)): d = corI(E, Eb, M, x); x = [Q2.qcen(qadd(x[k], qmul(qcst(wz(M['s'][k])), d[k]))) for k in range(7)]
    return x
def resChk(E, Eb, M, x, dN, R): d = corI(E, Eb, M, x); return all(cok(v) and qsup(v) <= dN for v in d) and all((1 << (64 - M['s'][j])) * dN <= R[j] * ((1 << 64) - M['qN']) for j in range(7))


# ---- C13EH2P.T3TailV1, T3KqV1, T3ChkV1 (copied from t3core_v0 = the helper t3gen_v2) ----
k0, cab = Q2.k0, Q2.cab
class Fail(Exception): pass
tb = lambda c, k: (c >> k) & 1 == 1
qsg = lambda b, x: qsub(ZERO, x) if b else x
cub = lambda y: qmul(qmul(y, y), y)
def psq(a0, a1, a2, y, c): return qadd(qadd(qadd(qmul(a0, qsg(tb(c, 0), y[0])), qmul(a1, qsg(tb(c, 1), y[1]))), qmul(a2, qsg(tb(c, 2), y[2]))), qsg(tb(c, 3), y[3]))
QI = qcst((0, S))
t1q = lambda w, v: qmul(qmul(QI, w), qinv(v))
def t1Ex(q, cc): d = qsub(q, qcst(cc)); return bool(cok(d) and (jIm(d) < abs(cc[1]) or jRe(d) < -cc[0]))
def t1Bd(q, cc, lo, hi): d = qsub(q, qcst(cc)); return bool(cok(d) and lo + jRe(d) <= cc[0] and cc[0] + jRe(d) <= hi)
cM32 = (-27670116110564327424, 0); cM158 = (-34587645138205409280, 0); cP92 = (83010348331692982272, 0); cMh = (-9223372036854775808, 0); cM98 = (-20752587082923245568, 0)
zcQ = lambda Q, z0, z1: qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], z0), qmul(Q['w1'], z1))), Q['mu3'])
xcQ = lambda Q, x0, x1: qadd(qmul(Q['ep'], qadd(qmul(Q['w0'], x0), qmul(Q['w1'], x1))), qmul(Q['mu3'], Q['R']))
def ZHq(Q, z0, z1): zc = zcQ(Q, z0, z1); return [qsub(z0, zc), qsub(z1, zc), qsub(ZERO, zc), qsub(ONE, zc)]
def WHq(Q, x0, x1): xc = xcQ(Q, x0, x1); return [qsub(x0, xc), qsub(x1, xc), qsub(ZERO, xc), qsub(Q['R'], xc)]
def YHq(Q, z0, z1, d): Z = ZHq(Q, z0, z1); return [qrsq(Z[k], d['y'][k]) for k in range(4)]
MHq = lambda Q: [qmul(Q['ep'], Q['w0']), qmul(Q['ep'], Q['w1']), Q['mu2'], Q['mu3']]
sfq = lambda ca, cb, k, rho: qadd(qsg(not tb(ca, k), ONE), qmul(QI, qmul(rho, qsg(tb(cb, k), ONE))))
cfq = lambda ca, cb, k, rho: qadd(qsg(tb(ca, k), ONE), qmul(QI, qmul(rho, qsg(tb(cb, k), ONE))))
def t3Aq(m, W, y, ca, cb, r5): return qmul(qcst(cM32), sum4q([qmul(qmul(qmul(m[k], W[k]), y[k]), sfq(ca, cb, k, r5)) for k in range(4)]))
def scq(m, y, ca, cb, r): return sum4q([qmul(qmul(m[k], cub(y[k])), sfq(ca, cb, k, r)) for k in range(4)])
gHq = lambda y, ca, cb, r3: [qmul(cfq(ca, cb, k, r3), cub(y[k])) for k in range(4)]
def d3q(Zd, Wd, P, a, c): s = qadd(qmul(a, Wd), qmul(c, Zd)); return qadd(qmul(qcst(cM158), qmul(qpw(P, 7), qpw(s, 3))), qmul(qcst(cP92), qmul(qmul(qpw(P, 5), qmul(a, c)), s)))
def t3Kq(m, Z, W, y, dz, dw, b, P):
    x = None
    for (i, j), p in zip(PIJ, P): t = qmul(qmul(m[i], m[j]), d3q(qsub(Z[i], Z[j]), qsub(W[i], W[j]), p, qsub(dz[i], dz[j]), qsub(dw[i], dw[j]))); x = t if x is None else qadd(x, t)
    return qadd(qmul(qcst(cMh), x), qmul(qcst(cM98), sum4q([qmul(qmul(b[k], qmul(dz[k], dz[k])), qmul(y[k], y[k])) for k in range(4)])))


# ---- LBHCNT.CodeUV3 (and CodeUV2) ----
S2 = S * S
Pfun = lambda P: [[ZERO, P[0], P[1], P[2]], [P[0], ZERO, P[3], P[4]], [P[1], P[3], ZERO, P[5]], [P[2], P[4], P[5], ZERO]]
dirN = lambda e, c, J: e[0] * c[0] - e[1] * c[1] - S * J
def facG(nd, SC): return (qinv(SC), S, True) if nd else (ONE, qsup(SC), bool(cok(SC)))
def dsNums(A, SC, K, t): g, sg, ok = facG(t['nd'], SC); DA, DK = qsub(qmul(A, g), qcst(t['ra'])), qsub(qmul(K, g), qcst(t['rk'])); return bool(ok and cok(DA) and cok(DK)), dirN(t['e'], t['ra'], qsup(DA)), dirN(t['e'], t['rk'], qsup(DK)), sg
def dsMode(An, Kn, sg, Eh, Dh, t):
    RL, RH = t['RL'], t['RH']
    if t['md']: return 0 < Kn and RH ** 12 * sg ** 3 < 2 * An ** 2 * Kn * (S2 + RL ** 2) ** 4 * S
    KP, TS, TR = t['KP'], t['TS'], t['TR']
    return 27 * RH ** 12 <= 8 * KP ** 3 * S * (S2 + RL ** 2) ** 4 and TS ** 2 <= TR * S and KP * sg * TR * S2 + max(0, -Kn) * TR ** 3 < An * S ** 3 and 4 * Eh < 11 * S and 12 * Dh * S ** 5 <= (S2 + RL ** 2) * TS ** 3 * (11 * S - 4 * Eh)
def dsOK(A, SC, K, Eh, Dh, t): ok, An, Kn, sg = dsNums(A, SC, K, t); return ok and t['e'][0] ** 2 + t['e'][1] ** 2 <= S2 and 0 < An and dsMode(An, Kn, sg, Eh, Dh, t)
class Pr:
    """what the codes of one pairing share (pure functions of Q, P6, the positions and the seeds of the square roots)"""
    def __init__(s, Q, P6, z0, z1, x0, x1, d):
        s.Q, s.P = Q, P6; s.Z, s.W, s.y, s.m = ZHq(Q, z0, z1), WHq(Q, x0, x1), YHq(Q, z0, z1, d), MHq(Q); s.E0 = None; s.mc = {}; s.w, s.iw, s.iv, s.z = {}, {}, {}, {}
    def psq(s, c):
        if c not in s.w: s.w[c] = psq(s.Q['a0'], s.Q['a1'], s.Q['a2'], s.y, c)
        return s.w[c]
    def q(s, ca, cb):
        if ca not in s.iw: s.iw[ca] = qmul(QI, s.psq(ca))
        if cb not in s.iv: s.iv[cb] = qinv(s.psq(cb))
        return qmul(s.iw[ca], s.iv[cb])
    def nz(s, c):
        if c not in s.z: s.z[c] = bool(qnz(s.psq(c), 0))
        return s.z[c]
    def bU(s, ca, cb, q): g = gHq(s.y, ca, cb, q); return [qmul(s.m[k], g[k]) for k in range(4)]
    def E(s):
        if s.E0 is None: s.E0 = E9q(s.m, s.Z, s.W, [ZERO] * 4, Pfun(s.P))
        return s.E0
    def Eb(s, b):
        E = [list(r) for r in s.E()]
        for i in range(4): E[4 + i][7] = qsub(ZERO, b[i])
        return E
    def mat(s, M):
        k = (M['r'], tuple(map(tuple, M['C'])), tuple(M['s']), M['qN'])
        if k not in s.mc: s.mc[k] = matChk(s.E(), M)
        return s.mc[k]
    def three(s, ca, cb, t, b, x):
        rq = qwid(qcst(((t['RL'] + t['RH']) // 2, 0)), (t['RH'] - t['RL']) // 2 + 1); v = [qwid(x[j], t['R'][j]) for j in range(7)]
        return t3Aq(s.m, s.W, s.y, ca, cb, qpw(rq, 5)), scq(s.m, s.y, ca, cb, rq), t3Kq(s.m, s.Z, s.W, s.y, [ZERO] + v[:3], v[3:], b, s.P)
def openX(p, Eh, Dh, ca, cb, q, t):
    if not (t['RL'] <= t['RH'] and t['RL'] ** 3 <= t['lo'] * S * S and t['hi'] * S * S <= t['RH'] ** 3): return 'r'
    if not p.mat(t['M']): return 'matrix'
    b = p.bU(ca, cb, q); Eb = p.Eb(b); x = iterI(p.E(), Eb, t['M'], [qcst(v) for v in t['xt']], t['it'])
    if not resChk(p.E(), Eb, t['M'], x, t['dN'], t['R']): return 'residual'
    return '' if dsOK(*p.three(ca, cb, t, b, x), Eh, Dh, t) else 'modes'
def t1Hi(q, cc, hi): d = qsub(q, qcst(cc)); return bool(cok(d) and cc[0] + jRe(d) <= hi)
def code_x(p, Eh, Dh, a, b, t):
    q = p.q(a, b)
    if not (p.nz(a) or p.nz(b)): return 'w and v'
    if t['ex']: return '' if t1Ex(q, t['cq']) else 't1Ex'
    if t['RL'] == 0:
        if not (t1Hi(q, t['cq'], t['hi']) and t['lo'] == 0): return 't1Hi'
    elif not t1Bd(q, t['cq'], t['lo'], t['hi']): return 't1Bd'
    return openX(p, Eh, Dh, a, b, q, t)
def orb(k, ca, cb, a, b): return (a == ca and b == cb) if k == 0 else (a == cb and b + ca == 15) if k == 1 else (a + ca == 15 and b + cb == 15) if k == 2 else (a + cb == 15 and b == ca)
def qfree(t): return qwid(qcst(((t['lo'] + t['hi']) // 2, 0)), (t['hi'] - t['lo']) // 2 + 1)
def covL(l, c):
    for t in l:
        if not (t['lo'] <= c and t['lo'] <= t['hi']): return False
        c = t['hi']
    return S <= c
def freeOK(p, Eh, Dh, a, b, l):
    if not covL(l, 0): return 'intervals'
    for t in l:
        w = openX(p, Eh, Dh, a, b, qfree(t), t)
        if w: return 'free r: ' + w
    return ''
def codeZ(p, Eh, Dh, ca, cb, t, reps, memo):
    """memo: a representative is evaluated once, as in the kernel"""
    k, j = t; a, b, v, f1, f2 = reps[j]
    if not orb(k, ca, cb, a, b): return 'orbit'
    if j not in memo: memo[j] = code_x(p, Eh, Dh, a, b, v) if not f1 else 'a' if a > 15 else freeOK(p, Eh, Dh, a, b, f1) or freeOK(p, Eh, Dh, b, 15 - a, f2)
    return memo[j]
M0 = dict(r=0, C=[[(0, 0)] * 7] * 7, s=[0] * 7, qN=0)
T0 = dict(ex=True, cq=(0, 0), lo=0, hi=0, RL=0, RH=0, md=True, e=(0, 0), ra=(0, 0), rk=(0, 0), KP=0, TS=0, TR=0, M=M0, xt=[(0, 0)] * 7, it=0, dN=0, R=[0] * 7, nd=True)


OMQ = qwid(qcst((-(S // 2), 15975348984942515101)), 1)          # R3A3E1BT3PackRotV1.omQ
def rotK(k, D):
    u = list(D['u'])
    for _ in range(min(k, 2)): u = u[:4] + [qmul(OMQ, x) for x in u[4:]]
    return dict(rho=D['rho'], u=u)


# ---- R3A3E1BT3PackUV1 ----
def S0q(Q):
    m = MHq(Q); x = None
    for i, j in PIJ: t = qmul(m[i], m[j]); x = t if x is None else qadd(x, t)
    return x
ORI = lambda r, s: ((r[1], s[1], r[2], s[2]), (r[1], s[2], r[2], s[1]), (r[2], s[1], r[1], s[2]), (r[2], s[2], r[1], s[1]))
def boxU(D, B, why=None):
    """exact copy of boxUM codeZ tdz0 D B"""
    why = [] if why is None else why; Q = baseDM(D); P6 = PHdM(D, Q); E = ekDM(D); r = Q2.rt(Q['R'], Q['iR'], Q['R02'], Q['R03'], B['r0']); s = Q2.rt(Q['R'], Q['iR'], Q['R12'], Q['R13'], B['r1']); d = qsub(E, qcst(B['ce']))
    if not (cok(d) and 2 * abs(B['ce'][1]) + 3 * qsup(d) < B['ce'][0]): why.append('rotations'); return False
    d = qsub(E, qcst(B['cE']))
    if not (cok(d) and jRe(d) <= B['cE'][0] and B['cE'][0] + jRe(d) <= B['Eh']): why.append('Eh'); return False
    d = qsub(qsub(E, S0q(Q)), qcst(B['cD']))
    if not (cok(d) and B['cD'][0] + jRe(d) <= B['Dh']): why.append('Dh'); return False
    if not (r[0] and s[0]): why.append('roots'); return False
    for k, (z0, z1, o0, o1) in enumerate(ORI(r, s)):
        p = B['p%d%d' % (k >> 1, k & 1)]
        if p is None:
            if not qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): why.append('orientation %d' % k); return False
            continue
        pr = Pr(Q, P6, z0, z1, qmul(Q['R'], o0), qmul(Q['R'], o1), p['d'])
        if not all(cok(v) for v in pr.y): why.append('y'); return False
        memo = {}
        for i in range(256):
            w = codeZ(pr, B['Eh'], B['Dh'], i % 16, i // 16, p['tl'][i], p['reps'], memo)
            if w: why.append('orientation %d code %d %d: %s' % (k, i % 16, i // 16, w)); return False
    return True


# ---- R3A3E1BT3PackHXV1 (regBoxM): RegD = dict(r0, r1, p00, p01, p10, p11 = None or dict(r, C, s, qN, dN, R)), centre 0 ----
def regBox(D, R, why=None):
    why = [] if why is None else why; Q = baseDM(D); P6 = PHdM(D, Q); r = Q2.rt(Q['R'], Q['iR'], Q['R02'], Q['R03'], R['r0']); s = Q2.rt(Q['R'], Q['iR'], Q['R12'], Q['R13'], R['r1'])
    if not (r[0] and s[0]): why.append('roots'); return False
    for k, (z0, z1, o0, o1) in enumerate(ORI(r, s)):
        d = R['p%d%d' % (k >> 1, k & 1)]
        if d is None:
            if not qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): why.append('orientation %d' % k); return False
            continue
        E = E9q(MHq(Q), ZHq(Q, z0, z1), WHq(Q, qmul(Q['R'], o0), qmul(Q['R'], o1)), [ZERO] * 4, Pfun(P6))
        if not (matChk(E, d) and resChk(E, E, d, [qcst((0, 0))] * 7, d['dN'], d['R'])): why.append('enclosure %d' % k); return False
    return True
def reg_data(p):
    """the matrix part of a pairing with zero forcing"""
    if p.M is None: p.M, p.C0 = mat_search(p.E())
    M = p.M; d = corI(p.E(), p.E(), M, [qcst((0, 0))] * 7); dN = max(qsup(v) for v in d); return dict(M, dN=dN, R=[up((1 << (64 - M['s'][j])) * dN, S - M['qN']) for j in range(7)])


# ---- the search ----
def iroot(x, k):
    if x < 2: return x
    r = 1 << (x.bit_length() // k + 1)
    while True:
        s = ((k - 1) * r + x // r ** (k - 1)) // k
        if s >= r: break
        r = s
    while r ** k > x: r -= 1
    while (r + 1) ** k <= x: r += 1
    return r
up = lambda a, b: -(-a // b)
def cb_up(x): r = iroot(x, 3); return r if r ** 3 >= x else r + 1
sz = lambda x: (abs(complex(*k0(x))) / S, qsup(qsub(x, qcst(k0(x)))) / S)
def mat_search(E, rows=range(8)):
    """dropped row, weights (Perron vector of |1 - C A7|), inverse: smallest row sum"""
    best = None
    for r in rows:
        A = [[cx(A7q(E, r, i, c)) for c in range(7)] for i in range(7)]; C0 = Q2.finv(A)
        if C0 is None: continue
        rad = [[qsup(qsub(A7q(E, r, i, c), qcst(k0(A7q(E, r, i, c))))) / S for c in range(7)] for i in range(7)]; M = [[sum(abs(C0[i][k]) * rad[k][j] for k in range(7)) for j in range(7)] for i in range(7)]; v = [1.0] * 7
        for _ in range(60): v = [sum(M[i][j] * v[j] for j in range(7)) + 1e-12 for i in range(7)]; t = max(v); v = [x / t for x in v]
        s = [min(40, max(0, round(-math.log2(max(x, 1e-12))))) for x in v]; e = min(s); s = [x - e for x in s]; est = max(sum(M[i][j] * 2.0 ** (s[i] - s[j]) for j in range(7)) for i in range(7))
        if best is None or est < best[0]: best = (est, r, C0, s)
    if best is None: raise Fail('order-1 matrix singular')
    est, r, C0, s = best; M = dict(r=r, s=s, C=[[dy(C0[i][k] * 2.0 ** s[i]) for k in range(7)] for i in range(7)]); ok, q = matI(E, M)
    if not ok or q >= S: raise Fail('enclosure: row sum %.3g' % (q / S if ok else 9e9))
    M['qN'] = q; return M, C0
def sol_search(p, Eb, it):
    M = p.M; b = [cx(rhs7q(Eb, M['r'], i)) for i in range(7)]; xt = [dy(sum(p.C0[j][i] * b[i] for i in range(7))) for j in range(7)]; x = iterI(p.E(), Eb, M, [qcst(v) for v in xt], it); d = corI(p.E(), Eb, M, x)
    if not all(cok(v) for v in d): raise Fail('residual')
    dN = max(qsup(v) for v in d); return x, dict(M=M, xt=xt, it=it, dN=dN, R=[up((1 << (64 - M['s'][j])) * dN, S - M['qN']) for j in range(7)])
def free_search(p, Eh, Dh, a, b, info, n=120, w=None):
    """r^3 in (0, 1] by intervals, adaptive width; list of codes"""
    L = []; lo = 0; w = w or S // 32
    while lo < S:
        hi = min(S, lo + w); hi = S if S - hi < w // 4 else hi
        q = qfree(dict(lo=lo, hi=hi)); rec = []
        try: v = open_search(p, Eh, Dh, a, b, rec, (2,), q, dict(T0, ex=False), lo, hi, (hi - lo) // 2 + 1)
        except Fail as ex:
            w = w * 5 // 8
            if len(L) >= n or w < S // 1024: raise Fail('free r code %d %d at r^3 %.3f .. %.3f: %s' % (a, b, lo / S, hi / S, ex))
            continue
        if len(L) >= n: raise Fail('free r code %d %d: more than %d intervals' % (a, b, n))
        v['lo'], v['hi'] = lo, hi; L.append(v); m = rec[0]['margin']; info += [dict(x, free=(lo / S, hi / S)) for x in rec]; lo = hi; w = w * 5 // 4 if m > 1.6 else w
    return L
def best_dir(a, k, Ja, Jk, x, y, TR, kap, sg=1.0):
    """direction e and mode with the largest margin (floating point)"""
    best = (0, None, None); lim = y ** 12 / (1 + x * x) ** 4 * sg ** 3
    for i in range(1440):
        e = cmath.exp(2j * math.pi * i / 1440); A_, K_ = (e * a).real - Ja, (e * k).real - Jk
        if A_ <= 0: continue
        if K_ > 0: best = max(best, (2 * A_ * A_ * K_ / lim, i, True), key=lambda v: v[0])
        best = max(best, (A_ / (kap * sg * TR + max(0, -K_) * TR ** 3), i, False), key=lambda v: v[0])
    return best
def code_search(p, Eh, Dh, ca, cb, info, its=(1, 2, 3)):
    if not cok(qinv(p.psq(cb))): raise Fail('code %d %d: v meets 0' % (ca, cb))
    if not (p.nz(ca) or p.nz(cb)): raise Fail('code %d %d: w and v meet 0' % (ca, cb))
    q = p.q(ca, cb)
    if not cok(q): raise Fail('code %d %d: disc of i w / v' % (ca, cb))
    cq = k0(q); t = dict(T0, cq=cq)
    if t1Ex(q, cq): return t
    J = jRe(qsub(q, qcst(cq))); lo, hi = cq[0] - J, max(1, cq[0] + J)
    if lo <= 0: lo = 0
    return open_search(p, Eh, Dh, ca, cb, info, its, q, t, lo, hi, J)
def open_search(p, Eh, Dh, ca, cb, info, its, q, t, lo, hi, J):
    cq = k0(q)
    if p.M is None: p.M, p.C0 = mat_search(p.E())
    RL, RH = iroot(lo * S2, 3), cb_up(hi * S2)
    if RL == 0: lo = 0
    t.update(ex=False, lo=lo, hi=hi, RL=RL, RH=RH); b = p.bU(ca, cb, q); Eb = p.Eb(b); rec = dict(ca=ca, cb=cb, r3=cq[0] / S, r3im=cq[1] / S, Jim=jIm(qsub(q, qcst(cq))) / S, J=J / S, row=p.M['qN'] / S); info.append(rec)
    TS = cb_up(up(12 * max(Dh, 0) * S ** 5, (S2 + RL ** 2) * (11 * S - 4 * Eh))); TR = up(TS * TS, S); KP = cb_up(up(27 * RH ** 12, 8 * S * (S2 + RL ** 2) ** 4)); best = None
    for it in its:
        x, sd = sol_search(p, Eb, it); t.update(sd); A, SC, K = p.three(ca, cb, t, b, x)
        for nd in (True, False):
            g, sg, ok = facG(nd, SC); a, k = qmul(A, g), qmul(K, g)
            if not (ok and cok(a) and cok(k)): continue
            ra, rk = k0(a), k0(k); Ja, Jk = qsup(qsub(a, qcst(ra))), qsup(qsub(k, qcst(rk))); m, i, md = best_dir(complex(*ra) / S, complex(*rk) / S, Ja / S, Jk / S, RL / S, RH / S, TR / S, KP / S, sg / S)
            if m >= rec.get('margin', -1): rec.update(it=it, nd=nd, a=complex(*ra) / S, k=complex(*rk) / S, Ja=Ja / S, Jk=Jk / S, sg=sg / S, TR=TR / S, KP=KP / S, margin=m, mode='D' if md else 'S', ball=max(r / (abs(complex(*v)) + 1) for r, v in zip(sd['R'], sd['xt'])))
            if i is None: continue
            e = cmath.exp(2j * math.pi * i / 1440) * (1 - 2 ** -40); u = dict(t, md=md, e=(int(e.real * S), int(e.imag * S)), ra=ra, rk=rk, KP=0 if md else KP, TS=0 if md else TS, TR=0 if md else TR, nd=nd)
            if m > 1 and dsOK(A, SC, K, Eh, Dh, u) and (best is None or m > 1.05 * best[0]): best = (m, u)
        if best and best[0] > 1.5: break
    if best is None and 'margin' not in rec: raise Fail('code %d %d: flags, margin 0 ratio %.4g ' % (ca, cb, 0.97 * abs(rec['r3im']) / rec['Jim']))
    if best is None: raise Fail('code %d %d: margin %.3g ratio %.4g (mode %s, a %.3g +- %.1e, k %.3g +- %.1e, TR %.3g)' % (ca, cb, rec['margin'], max(abs(rec['a']) / (rec['Ja'] + rec['KP'] * rec['sg'] * rec['TR'] + rec['TR'] ** 3 * (abs(rec['k']) + rec['Jk']) + 1e-30), 0.97 * abs(rec['r3im']) / rec['Jim']), rec['mode'], abs(rec['a']), rec['Ja'], abs(rec['k']), rec['Jk'], rec['TR']))
    rec['margin'], rec['it'] = best[0], best[1]['it']; return best[1]
def search(D, keep=False):
    """B with boxU(D, B) = True, info; Fail with the reason. keep: go on after a failing code (info['fails'])"""
    Q = baseDM(D); P6 = PHdM(D, Q); info = dict(codes=[], fails=[]); bad = [k for k, v in Q.items() if not cok(v)]
    if bad: raise Fail('base discs ' + ' '.join(bad))
    try: d0, r = Q2.rdat5(Q['R'], Q['iR'], Q['R02'], Q['R03']); d1, s = Q2.rdat5(Q['R'], Q['iR'], Q['R12'], Q['R13'])
    except Q2.Fail as ex: raise Fail('roots: %s' % ex)
    E = ekDM(D); G = qsub(E, S0q(Q)); cE, cD = k0(E), k0(G); B = dict(r0=d0, r1=d1, ce=cE, cE=cE, cD=cD); d = qsub(E, qcst(cE)); info['E'] = complex(*cE) / S
    if not (cok(d) and 2 * abs(cE[1]) + 3 * qsup(d) < cE[0]): raise Fail('rotations: E %.4g%+.4gi radius %.3g' % (cE[0] / S, cE[1] / S, qsup(d) / S))
    B['Eh'] = cE[0] + jRe(d); B['Dh'] = max(0, cD[0] + jRe(qsub(G, qcst(cD)))); info.update(Eh=B['Eh'] / S, Dh=B['Dh'] / S)
    for k, (z0, z1, o0, o1) in enumerate(ORI(r, s)):
        nm = 'p%d%d' % (k >> 1, k & 1)
        if qnz(qsub(qmul(qsub(z0, z1), qmul(Q['R'], qsub(o0, o1))), qmul(Q['r01'], Q['S'])), 0): B[nm] = None; continue
        Z = ZHq(Q, z0, z1)
        if min(abs(cx(x)) for x in Z) < 1e-12: raise Fail(nm + ': body at the centre of mass')
        d = dict(y=[dy(1 / cmath.sqrt(cx(x))) for x in Z]); p = Pr(Q, P6, z0, z1, qmul(Q['R'], o0), qmul(Q['R'], o1), d); p.M = p.C0 = None
        if not all(cok(v) for v in p.y): raise Fail(nm + ': square roots')
        tl = [None] * 256; ci = []; reps = []
        for i in range(256):
            if tl[i] is not None: continue
            ca, cb = i % 16, i // 16; O = [(ca, cb), (cb, 15 - ca), (15 - ca, 15 - cb), (15 - cb, ca)]; O.sort(key=lambda c: abs(cx(p.psq(c[0]))) - abs(cx(p.psq(c[1])))); best = None; why = []
            for a_, b_ in O[:2] + O[2:]:          # small r first (the first two have r <= 1)
                rec = []
                try: v = code_search(p, B['Eh'], B['Dh'], a_, b_, rec)
                except Fail as ex: why.append(str(ex)); info.setdefault('tried', []).extend(rec); continue
                m = 99 if v['ex'] else rec[0]['margin']
                if best is None or m > best[0]: best = (m, a_, b_, v, rec, [], [])
                if m > 1.2: break
            if best is None and (ca == cb or ca + cb == 15 or not (p.nz(ca) or p.nz(cb))):          # v = +- w: T1 may hold for every r
                try: rec = []; f1 = free_search(p, B['Eh'], B['Dh'], ca, cb, rec); f2 = free_search(p, B['Eh'], B['Dh'], cb, 15 - ca, rec); best = (min(x['margin'] for x in rec), ca, cb, T0, rec, f1, f2)
                except Fail as ex: why.insert(0, str(ex))
            if best is None:
                if not keep: raise Fail('%s %s' % (nm, why[0]))
                info['fails'].append('%s %s' % (nm, why[0])); best = (0, *O[0], T0, [], [], [])
            m, a_, b_, v, rec, f1, f2 = best; j = len(reps); reps.append((a_, b_, v, f1, f2)); ci += rec
            for k_, (x_, y_) in enumerate(((a_, b_), (15 - b_, a_), (15 - a_, 15 - b_), (b_, 15 - a_))): tl[x_ + 16 * y_] = (k_, j)
        try: info.setdefault('reg', {})[nm] = reg_data(p)
        except Fail as ex:
            if not keep: raise Fail('%s %s' % (nm, ex))
            info['fails'].append('%s regular: %s' % (nm, ex))
        B[nm] = dict(d=d, tl=tl, reps=reps); info['codes'] += [dict(x, pair=nm) for x in ci]; info[nm] = sum(1 for r_ in reps if r_[3] or not r_[2]['ex'])
    reg = info.get('reg', {}); info['R'] = dict(r0=d0, r1=d1, **{k: reg.get(k) for k in ('p00', 'p01', 'p10', 'p11')}); return B, info
