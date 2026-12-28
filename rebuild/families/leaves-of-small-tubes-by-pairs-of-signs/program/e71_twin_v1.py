#!/usr/bin/env python3
"""e71_twin_v1.py: exact whole-number twin of the Lean check LBHCNK.eChk (module LBHCNK.E71TubeV1) and the search for its data EDat: the ENERGY KILL (#71 or HoldC) of a whole large
tube.  Uses the twin nkmirror_v1 of the polynomial operations.
search(c) -> (D or None, info); lean(D) -> Lean term of EDat; check(c, D) -> bool.   c = dict with the certificate fields.
usage: e71_twin_v1.py CERTS.jsonl OUT.tsv     (tag, node, result hold | k71 | no, c, b, k, nu, margin, seconds)"""
import sys, os, json, math, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.environ.get('NKPY', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kit')))
import nkmirror_v1 as K
T64 = 1 << 64; T32 = 1 << 32; BND = None
TZ = [(T64, [0], [4]), (T64, [0], [0, 1, 4]), (T64, [1], [5]), (T64, [1], [0, 2, 5]), (T64, [2], [6]), (T64, [2], [0, 3, 6]), (T64, [0, 1], [7]), (T64, [0, 1], [1, 2, 7]), (T64, [0, 2], [8]), (T64, [0, 2], [1, 3, 8]), (T64, [1, 2], [9]), (T64, [1, 2], [2, 3, 9])]
TS = [(T64, [0], []), (T64, [1], []), (T64, [2], []), (T64, [0, 1], []), (T64, [0, 2], []), (T64, [1, 2], [])]
TK = lambda k: [(k, [], []), (k, [0, 0], []), (k, [1, 1], []), (k, [2, 2], []), (2 * k - T64, [0], []), (2 * k - T64, [1], []), (2 * k - T64, [2], []), (2 * k - T64, [0, 1], []), (2 * k - T64, [0, 2], []), (2 * k - T64, [1, 2], [])]
BND = 1 << 239   # smaller than the Lean bound (checked again there)


class Tw:
    def __init__(s, c):
        s.c = c; s.C = K.Cert(c); s.A = K.lanes()[1]; s.eta = K.etaB(s.C); s.row = lambda l, j: K.rowZ3(c[l], j); s.pw = {}
        s.x = [v / T64 for v in c['xA']]; s.err = (0, 0, 64, 1, 0, True)

    def te(s, t):
        e = (0, 0, 0)
        for k in t[1]: e = K.z3add(e, s.row('G', k))
        for j in t[2]: e = K.z3add(e, s.row('E', j))
        return e

    def zp(s, e): return s.x[0] ** e[0] * s.x[1] ** e[1] * s.x[2] ** e[2]

    def cu(s, l):
        a, b = 1, 0
        for j in reversed(l): r, i = s.c['ucR'][j], s.c['ucI'][j]; a, b = r * a - i * b, r * b + i * a
        return a, b

    def cm(s, l):
        p = 1
        for k in l: p *= s.c['rhoC'][k]
        return p

    def nrm(s, terms, val):
        te = [s.te(t) for t in terms]; F = tuple(min(e[i] for e in te) for i in range(3)); mx = tuple(max(e[i] for e in te) - F[i] for i in range(3)); return dict(K=max(1, int(val / s.zp(F) * T64)), F=F, mx=mx)

    def etaP(s, l):
        r = K.ONEC
        for j in reversed(l): r = s.A.mul(s.eta[j], r)
        return r

    def tm(s, N, t):
        dn = (1 << (64 * (len(t[1]) + len(t[2])))) * N['K']; u = s.cu(t[2]); m = t[0] * s.cm(t[1]); r = [m * v * T64 // dn for v in u]; sh = K.z3nat(K.z3sub(s.te(t), N['F']))
        if max(abs(v) for v in r) >= BND: return None
        P = s.pw.get(N['mx'])
        if P is None: P = s.pw[N['mx']] = K.powTabs(s.A, s.C, N['mx'])
        cE = lambda v: K.padd(s.A.L, K.pconstInt(64, v), s.err); return s.A.mulR(K.xmon(s.A, P, sh), s.A.mul((cE(r[0]), cE(r[1])), s.etaP(t[2])))

    def sum(s, N, l):
        r = K.CZERO
        for t in reversed(l):
            x = s.tm(N, t)
            if x is None: return None
            r = K.cadd(s.A.L, x, r)
        return r

    def natC(s, n): return (K.pconstInt(64, n), K.PZERO)
    def mag(s, x): return K.pmagAtSWAR(s.A.L, s.A.sg, s.A.d1, 80, x[0])

    def pos(s, p, kap=None):
        """kappa for which the check passes, or None; with kap given: does it pass?"""
        if not (p[0][5] and p[1][5]): return None
        if kap is None: d = K.digit1(s.A.L); sc = p[0][2]; c0 = (p[0][0] & d) - (p[0][1] & d); kap = c0 >> (sc - 64) if sc >= 64 else c0 << (64 - sc)
        if not 0 < kap < BND: return None
        q = K.csub(s.A.L, p, s.natC(kap)); return kap if q[0][5] and q[1][5] and s.mag(q) <= kap << 16 else None

    re = staticmethod(lambda x: (x[0], K.PZERO)); im = staticmethod(lambda x: (x[1], K.PZERO))

    def p1(s, c2, Z, S):
        m = s.A.mul; return K.csub(s.A.L, m(s.natC(c2), m(s.re(S), s.re(S))), K.cadd(s.A.L, m(s.re(Z), s.re(Z)), m(s.im(Z), s.im(Z))))

    def w3(s, Z):
        m = s.A.mul; return m(s.im(Z), K.csub(s.A.L, m(s.natC(3 * T64), m(s.re(Z), s.re(Z))), m(s.im(Z), s.im(Z))))

    def p2(s, sg, b, W, S):
        m = s.A.mul; return K.csub(s.A.L, W if sg else K.csub(s.A.L, K.CZERO, W), m(s.natC(b), m(s.re(S), m(s.re(S), s.re(S)))))


def num(cN, bN, kN, nN): return bN > 0 and 27 * nN ** 10 * kN ** 4 * 729 * cN ** 12 <= 262144 * bN ** 6 << 576 and cN ** 3 * ((1 << 96) + kN * nN) < (T32 + nN) ** 3 << 96


def bis(f, lo, hi, n=26):
    """smallest passing value in (lo, hi], f(hi) must pass"""
    v = f(hi)
    if v is None: return None
    b = (hi, v)
    for _ in range(n):
        m = (lo + hi) // 2
        if m <= lo: break
        v = f(m)
        if v is None: lo = m
        else: hi = m; b = (m, v)
    return b


def search(c):
    s = Tw(c); rho = [c['rhoC'][k] / T64 * s.zp(s.row('G', k)) for k in range(3)]; Sv = rho[0] + rho[1] + rho[2] + rho[0] * rho[1] + rho[0] * rho[2] + rho[1] * rho[2]; Mv = 1 + sum(rho); N = s.nrm(TZ + TS, Sv); Z, S = s.sum(N, TZ), s.sum(N, TS)
    if Z is None or S is None or not all(p[5] for p in (*Z, *S)): return None, 'model'
    a = bis(lambda v: s.pos(s.p1(v * v, Z, S)), 0, 64 * T32)
    if a is None: return None, 'c'
    cN, k1 = a; D = dict(N=N, cN=cN, k1=k1, hold=cN <= T32, sg=True, bN=0, k2=0, N3=N, kN=0, k3=0, nN=0)
    if D['hold']: return D, 'hold'
    W = s.w3(Z)
    if not (W[0][5] and W[1][5]): return None, 'w3'
    d = K.digit1(s.A.L); D['sg'] = (W[0][0] & d) >= (W[0][1] & d); hi = 1 << 72; b = bis(lambda v: s.pos(s.p2(D['sg'], hi - v, W, S)), 0, hi - 1, 60)
    if b is None: return None, 'b (Im E^3 changes sign)'
    D['bN'], D['k2'] = hi - b[0], b[1]; N3 = s.nrm(TK(T64 // 2), Mv * Mv / 4); q = bis(lambda v: (lambda P: None if P is None else s.pos(P))(s.sum(N3, TK(v))), 0, T64 // 2, 30)
    if q is None: return None, 'k'
    D['N3'], D['kN'], D['k3'] = N3, q[0], q[1]; cf, bf, kf = cN / T32, D['bN'] / T64, D['kN'] / T64; n = (262144 * bf ** 6 / (27 * kf ** 4 * (3 * cf * cf) ** 6)) ** .1; nN = int(n * T32)
    while nN > 0 and not 27 * nN ** 10 * D['kN'] ** 4 * 729 * cN ** 12 <= 262144 * D['bN'] ** 6 << 576: nN -= max(1, nN >> 20)
    D['nN'] = nN; n = nN / T32; m = 3 * math.log10(1 + n) - 3 * math.log10(cf) - math.log10(1 + kf * n); D['margin'] = m
    return (D, 'k71') if num(cN, D['bN'], D['kN'], nN) else (None, 'number %.4f' % m)


def lean(D):
    z = lambda t: '(%s)' % ', '.join('(%d)' % v if v < 0 else '%d' % v for v in t); nr = lambda N: '⟨%d, %s, %s⟩' % (N['K'], z(N['F']), z(N['mx'])); bo = lambda b: 'true' if b else 'false'
    return '⟨%s, %d, %d, %s, %s, %d, %d, %s, %d, %d, %d⟩' % (nr(D['N']), D['cN'], D['k1'], bo(D['hold']), bo(D['sg']), D['bN'], D['k2'], nr(D['N3']), D['kN'], D['k3'], D['nN'])


if __name__ == '__main__':
    n = {}
    with open(sys.argv[2], 'w') as fo:
        for l in open(sys.argv[1]):
            r = json.loads(l); t0 = time.time(); D, w = search(r); k = w.split()[0] if D is None else w; n[k] = n.get(k, 0) + 1
            fo.write('\t'.join([r['tag'], str(r['node']), w if D else 'no: ' + w] + (['%.5f' % (D['cN'] / T32), '%.5g' % (D['bN'] / T64), '%.5g' % (D['kN'] / T64), '%.5g' % (D['nN'] / T32), '%.4f' % D.get('margin', 9)] if D else ['-'] * 5) + ['%.2f' % (time.time() - t0)]) + '\n'); fo.flush()
    print('E71', n)
