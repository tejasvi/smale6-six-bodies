import sys, math
sys.dont_write_bytecode = True
import numpy as np
import t1_tube_emit_v7z as Z
V7 = Z.V7; E = V7.E; M = E.M; K = E.K; T64, T80 = 1 << 64, 1 << 80; conj = V7.conj


def dom(c, ms):

    F = 2.0 ** 64; w0 = [int(v) & ((1 << 96) - 1) for v in c['uPolys']]; c0 = [(-(f >> 1) if f & 1 else f >> 1) / F for f in w0]; x = [int(v) / F for v in c['xA']]; G = [int(v) for v in c['G']]; X = [int(v) for v in c['E']]
    m = [1.0] + [int(c['rhoC'][k]) / F * x[0] ** G[3 * k] * x[1] ** G[3 * k + 1] * x[2] ** G[3 * k + 2] for k in range(3)]; u = [complex(int(c['ucR'][k]) / F, int(c['ucI'][k]) / F) * x[0] ** X[3 * k] * x[1] ** X[3 * k + 1] * x[2] ** X[3 * k + 2] * complex(c0[2 * k], c0[2 * k + 1]) for k in range(10)]
    R01, R02, R03, R12, R13, R23 = u[4:10]; m = np.array(m); o = []
    for z2 in np.roots([R01, -(R02 + R01 - R12), R02]):
        for z3 in np.roots([R01, -(R03 + R01 - R13), R03]): v = (z2 - z3) * ((R02 + R01 - R12 - R01 * z2) - (R03 + R01 - R13 - R01 * z3)); o.append((abs(v - R23), np.array([0, 1, z2, z3], complex)))
    o.sort(key=lambda q: q[0]); r = []
    for _, z in o[:2]: Y = z - (m * z).sum() / m.sum(); a = m * np.maximum(np.abs(Y), 1e-300) ** -.5; q = a / (a.sum() - a); r.append((int(q.argmax()), float(q.max()) - 1))
    return r


class Side:
    def __init__(s, T, a, d):

        s.T, s.a, s.d, s.memo, s.Ps = T, a, d, {}, {}; add = lambda u, v, n: tuple(x + n * y for x, y in zip(u, v)); e = s.e = tuple(x - y for x, y in zip(T.P.me(d), T.P.me(a))); te = T.P.te
        L = [te(t) for t in M.PSI[a]] + [add(te(t), e, -2) for t in M.SIG[(a, d)]] + [add(te(t), e, -4) for t in M.PSI[d]]; F = tuple(min(v[i] for v in L) for i in range(3)); s.mx = tuple(max(v[i] for v in L) - F[i] for i in range(3)); s.F = (F, add(F, e, 2), add(F, e, 4)); s.sig = T.Kc(M.SIG[(a, d)], s.F[1])
    def P(s, q):

        if q not in s.Ps: n = (1 << 32) * q * q; s.Ps[q] = dict(KR=s.sig[0] // n, KI=s.sig[1] // n, Kl=1, F=s.F[0], mx=s.mx)
        return s.Ps[q]
    def models(s, q):
        T = s.T; k = (s.a, s.d)
        if q <= 0: return None
        P = s.P(q)
        if not (P['KR'] or P['KI']): return None
        g, S, W = T.summ(M.PSI[s.a], T.sc(P, 1 << 64)), T.summ(M.SIG[k], dict(T.sc(P, (1 << 32) * q * q), F=s.F[1])), T.summ(M.PSI[s.d], dict(T.sc(P, q ** 4), F=s.F[2]))
        if g is None or S is None or W is None: return None
        z = [T.A.mul(K.ONEC, x) for x in (g, S, W)]; return tuple(z) if all(x[0][5] and x[1][5] for x in z) else None
    def test(s, q):

        if q in s.memo: return s.memo[q]
        s.memo[q] = r = s._test(q); return r
    def _test(s, q):
        m = s.models(q)
        if m is None: return None
        g, S, W = m; A = s.T.A; L = A.L; mg = s.T.mag; lo = K.csub(L, S, K.ONEC)
        if lo[0][5] and lo[1][5]:
            G, Wb = V7.csq(mg(g[0]) ** 2 + mg(g[1]) ** 2), V7.csq(mg(W[0]) ** 2 + mg(W[1]) ** 2)
            if G + Wb + mg(lo[0]) < T80: return ('mod', G, Wb)
        V = K.csub(L, A.mul(S, conj(g)), A.mul(conj(S), W))
        if not (V[0][5] and V[1][5]): return None
        d1 = K.digit1(L); f = lambda z: ((((z[0] & d1) - (z[1] & d1)) << 64) + (1 << z[2] >> 1)) >> z[2]; cr, ci = f(V[0]), f(V[1])
        if max(abs(cr), abs(ci)) >= 1 << 200: return None
        D = K.csub(L, V, (s.T.cE(cr), s.T.cE(ci))); N = K.csub(L, A.mul(g, conj(g)), A.mul(W, conj(W)))
        if not (D[0][5] and D[1][5] and N[0][5] and N[1][5]): return None
        n1, n2 = max(0, (abs(cr) << 16) - s.T.mag(D[0])), max(0, (abs(ci) << 16) - s.T.mag(D[1])); return ('sch', cr, ci) if s.T.mag(N[0]) ** 2 < n1 * n1 + n2 * n2 else None


tag = lambda p: 'cheap' if p is None else p if isinstance(p, tuple) else ('poly', p)


def better(T, k, d, old):
    q = T.root(k, d); return q if q and (old is None or q[0] < old[0]) else old


def one(T, d):
    ks = [k for k in range(4) if k != d]; m = {k: T.P.mtau(k, d) for k in ks}
    if None in m.values(): return None
    use = {k: T.best(k, d, 'auto') for k in ks}; val = lambda: None if None in use.values() else sum(m[k] * use[k][0] for k in ks); v = val(); done = set()
    while v is None or v >= 1 << 128:
        r = [k for k in ks if k not in done]
        if not r: return None
        k = max(r, key=lambda k: m[k] * use[k][0] if use[k] else math.inf); done.add(k); use[k] = better(T, k, d, use[k])
        if use[k] is None: return None
        v = val()
    f = lambda i, z: [use[k][i] if k != d else z for k in range(4)]
    return dict(T=T, D=dict(T.D, d=d, piv=f(1, 0), c=f(0, 0)), body=[tag(p) for p in f(2, None)], a=4, C1=0, C2=0, side=None, value=v / 2.0 ** 128, how='one body')


def two(T, d, a):

    ks = [k for k in range(4) if k not in (d, a)]; md = {k: T.mrat(d, k) for k in ks}; A, Dm = T.P.mc(a), T.P.mc(d)
    if None in md.values() or not (A and Dm): return None
    use = {k: T.best(k, d, 'auto') for k in ks}; done = set(); S = Side(T, a, d)
    while True:
        if None not in use.values():
            sg = sum(md[k] * use[k][0] for k in ks)
            if sg < 1 << 128:
                q1 = ((1 << 128) - sg - 2) * Dm // (A << 112); q2 = ((1 << 128) + sg + 1) * Dm // (A << 112) + 1
                r = S.test(q1) if q1 > 0 else None; r2 = None if r is None else S.test(q2)
                if r2 is not None:
                    f = lambda i, z: [use[k][i] if k in ks else z for k in range(4)]
                    return dict(T=T, D=dict(T.D, d=d, piv=f(1, 0), c=f(0, 0)), body=[tag(p) for p in f(2, None)], a=a, C1=q1, C2=q2, side=None, value=sg / 2.0 ** 128, how='two bodies', gs=[(r[0], S.P(q1), q1) + r[1:], (r2[0], S.P(q2), q2) + r2[1:]], e=S.e)
        r = [k for k in ks if k not in done]
        if not r: return None
        k = max(r, key=lambda k: md[k] * use[k][0] if use[k] else math.inf); done.add(k); use[k] = better(T, k, d, use[k])
        if use[k] is None: return None


def solve(c, hint=None):
    h = hint or dom(c, None); T = Z.Tube3(c); T.G, T.R = {}, {}
    if any(v > 1 << 80 for v in T.dR): return None
    if h[0][0] == h[1][0]: return one(T, h[0][0])
    d, a = h[0][0], h[1][0]; r = two(T, d, a); return r if r is not None else two(T, a, d)


def sidetxt(g): return 'BulkKillT.SideM.%s %s %d (%d) (%d)' % (g[0], E.polytxt(g[1]), g[2], g[3], g[4])
