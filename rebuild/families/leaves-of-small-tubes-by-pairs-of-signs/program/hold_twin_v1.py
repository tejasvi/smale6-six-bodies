#!/usr/bin/env python3
"""hold_twin_v1.py: HOLD on all three rotations with the heavy pair (2, 3) in pair form, on a box of a tube certificate; whole-number twin of the Lean check LBHCNK.hChk (module PieceHV1).
a = (1 + u2 u3) R23, D = 1 + a + a^2; |D|^2 (S - Re E) = |D|^2 ((S - r1 r2) - Re E5) - Re(r1 r2 u2 u3 conj D)  (GBC127A1 TriHoldRow23V1, at zeros).
Models: o = 1/L, x = a/L, Dh = o^2 + o x + x^2 (= D/L^2), Ah = ((S - r1 r2) - E5)/Lam, qh = r1 r2 u2 u3/Lam.
search(c) -> (D or None, why); D = dict(N0, N1, N2, k1, k2, k3, k4).  usage: hold_twin_v1.py CERTS.jsonl OUT.tsv"""
import sys, os, json, math, time
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e71_twin_v1 as E
K = E.K; T64 = E.T64
TA = [(T64, [0], []), (T64, [1], []), (T64, [2], []), (T64, [0, 1], []), (T64, [0, 2], []), (-T64, [0], [4]), (-T64, [0], [0, 1, 4]), (-T64, [1], [5]), (-T64, [1], [0, 2, 5]), (-T64, [2], [6]), (-T64, [2], [0, 3, 6]),
      (-T64, [0, 1], [7]), (-T64, [0, 1], [1, 2, 7]), (-T64, [0, 2], [8]), (-T64, [0, 2], [1, 3, 8])]
TQ = [(T64, [1, 2], [2, 3])]
TX = [(T64, [], [9]), (T64, [], [2, 3, 9])]
TO = [(T64, [], [])]


def size(s, terms):
    """largest term at the centre"""
    r = 0.0
    for co, m, u in terms: a, b = s.cu(u); r = max(r, abs(co) / T64 * s.cm(m) / 2.0 ** (64 * len(m)) * math.hypot(a / 2.0 ** (64 * len(u)), b / 2.0 ** (64 * len(u))) * s.zp(s.te((co, m, u))))
    return r


def polys(s, N0, N1, N2):
    m = s.A.mul; L = s.A.L; add = lambda a, b: K.cadd(L, a, b); sub = lambda a, b: K.csub(L, a, b); A, q, x, o, Z, S = s.sum(N1, TA), s.sum(N1, TQ), s.sum(N0, TX), s.sum(N0, TO), s.sum(N2, E.TZ), s.sum(N2, E.TS)
    if None in (A, q, x, o, Z, S): return None
    o = s.re(o); o2 = m(o, o); D = add(o2, add(m(o, x), m(x, x))); Dr, Di = s.re(D), s.im(D)
    G = sub(m(add(m(Dr, Dr), m(Di, Di)), s.re(A)), m(o2, add(m(s.re(q), Dr), m(s.im(q), Di)))); P2 = sub(m(s.natC(2 * T64), Dr), o2); B = add(m(s.natC(8 * T64), s.re(S)), m(s.natC(4 * T64), s.re(Z))); C = m(s.natC(7 * T64), s.im(Z)); return G, P2, add(B, C), sub(B, C)


def search(c):
    s = E.Tw(c); N1 = s.nrm(TA + TQ, size(s, TA + TQ)); N0 = s.nrm(TX + TO, 1.0); N2 = s.nrm(E.TZ + E.TS, size(s, E.TZ + E.TS)); P = polys(s, N0, N1, N2)
    if P is None: return None, 'model'
    ks = [s.pos(p) for p in P]
    if None in ks: return None, 'hold: ' + ['pair form', 'D', 'rotation 1', 'rotation 2'][ks.index(None)]
    return dict(N0=N0, N1=N1, N2=N2, k1=ks[0], k2=ks[1], k3=ks[2], k4=ks[3]), 'hold23'


def ratio(s, p):
    """(sum of the other coefficients + error) / constant of a real model: < 1 = positive"""
    L = s.A.L; d = K.digit1(L); q = p[0]; v = {t: ((q[0] >> (L.w * K.pexp(L, t))) & d) - ((q[1] >> (L.w * K.pexp(L, t))) & d) for t in K.MONOS[L.D]}; c = v[(0, 0, 0)]; return float('inf') if c <= 0 else (sum(abs(x) for t, x in v.items() if any(t)) + q[3]) / c, (q[3] / c if c else 9)


if __name__ == '__main__':
    n = {}
    with open(sys.argv[2], 'w') as fo:
        for l in open(sys.argv[1]):
            r = json.loads(l); t0 = time.time(); D, w = search(r); n[w] = n.get(w, 0) + 1; s = E.Tw(r); P = polys(s, s.nrm(TX + TO, 1.0), s.nrm(TA + TQ, size(s, TA + TQ)), s.nrm(E.TZ + E.TS, size(s, E.TZ + E.TS))); q = [ratio(s, p) for p in P] if P else []
            fo.write('\t'.join([r['tag'], str(r['node']), w, '%.2f' % (time.time() - t0)] + ['%.3g(%.2g)' % x for x in q]) + '\n'); fo.flush()
    print(n)
