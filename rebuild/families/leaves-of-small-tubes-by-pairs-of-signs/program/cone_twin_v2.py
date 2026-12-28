#!/usr/bin/env python3
"""cone_twin_v2.py: the CONE kill (energy inequality from the direction of W = S - E in pair form) on a box of a tube certificate; exact twin of the Lean check LBHCNK.fChk (PieceFV1, ConeV1.eKill_of_cone) and search of its numbers.
search(c) -> (D or None, why).  lean(D) -> Lean term of FDat.   usage: cone_twin_v2.py CERTS.jsonl OUT.tsv"""
import sys, os, json, math, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hold_twin_v1 as HT
import two_twin_v1 as TW
E = HT.E; K = E.K; T64 = E.T64
LAST = {}   # of the last search: W = S - E in pair form (times |D|^2): constants g, gi, errors eg, ei, axis weights w; R of the last direction test


def note(L, G, Gi):
    d = K.digit1(L); v = lambda q: {t: (((q[0] >> (L.w * K.pexp(L, t))) & d) - ((q[1] >> (L.w * K.pexp(L, t))) & d)) / 2.0 ** q[2] for t in K.MONOS[L.D]}; a, b = v(G[0]), v(Gi[0])
    LAST.update(g=a[(0, 0, 0)], gi=b[(0, 0, 0)], eg=G[0][3] / 2.0 ** G[0][2], ei=Gi[0][3] / 2.0 ** Gi[0][2], w=[sum(abs(x) for q in (a, b) for t, x in q.items() if t[i]) for i in range(3)])


def smallest(f, hi, n=40):
    q = f(hi)
    if q is None: return None
    b = (hi, q); lo = -1
    for _ in range(n):
        m = (lo + hi) // 2
        if m <= lo: break
        q = f(m)
        if q is None: lo = m
        else: hi = m; b = (m, q)
    return b


def search(c):
    LAST.clear(); s = E.Tw(c); L = s.A.L; mul = s.A.mul; add = lambda a, b: K.cadd(L, a, b); sub = lambda a, b: K.csub(L, a, b); size = HT.size; ok = lambda x: x is not None and x[0][5] and x[1][5]
    N1 = s.nrm(HT.TA + HT.TQ, size(s, HT.TA + HT.TQ)); N0 = s.nrm(HT.TX + HT.TO, 1.0); N2 = s.nrm(E.TZ + E.TS, size(s, E.TZ + E.TS)); M = A, q, x, o, Z, S = s.sum(N1, HT.TA), s.sum(N1, HT.TQ), s.sum(N0, HT.TX), s.sum(N0, HT.TO), s.sum(N2, E.TZ), s.sum(N2, E.TS)
    if not all(map(ok, M)): return None, 'cone: model'
    o = s.re(o); o2 = mul(o, o); D = add(o2, add(mul(o, x), mul(x, x))); Dr, Di = s.re(D), s.im(D); ab = add(mul(Dr, Dr), mul(Di, Di)); G = sub(mul(ab, s.re(A)), mul(o2, add(mul(s.re(q), Dr), mul(s.im(q), Di)))); Gi = sub(mul(ab, s.im(A)), mul(o2, sub(mul(s.im(q), Dr), mul(s.re(q), Di))))
    if G[0][5] and Gi[0][5]: note(L, G, Gi)
    k2 = s.pos(sub(mul(s.natC(2 * T64), Dr), o2))
    if k2 is None: return None, 'cone: D'
    d = K.digit1(L); sg = (Gi[0][0] & d) >= (Gi[0][1] & d); f = (lambda R: s.pos(add(G, mul(s.natC(R), Gi)))) if sg else (lambda R: s.pos(sub(G, mul(s.natC(R), Gi)))); g = None
    for R in (0, T64, 4 * T64, 12 * T64, 40 * T64, 150 * T64):
        g = f(R)
        if g is not None: break
    if g is None: return None, 'cone: direction'
    if R: R, k1 = smallest(f, R, 14)
    else: k1 = g
    LAST['R'] = R / T64; S2 = mul(s.re(S), s.re(S)); df = sub(s.re(S), s.re(Z)); W2 = add(mul(df, df), mul(s.im(Z), s.im(Z))); g = smallest(lambda n: s.pos(sub(mul(s.natC(n), S2), W2)), T64 // 400, 24)
    if g is None: return None, 'cone: |S - E| above S/20'
    e2, k3 = g; e2 = max(e2, 0); G0 = 1 << 20; s0 = Fr(math.ceil((e2 / T64) ** .1 * G0) + 1, G0)
    while Fr(e2, T64) > s0 ** 10: s0 += Fr(1, G0)
    r = Fr(R, T64); v = s0 ** 2 * (2 * r + (r * r + 2) * s0 ** 5)
    if not v <= Fr(9, 2): return None, 'cone: value %.3f R %.3g' % (float(v) / 4.5, float(r))
    return dict(N0=N0, N1=N1, N2=N2, sg=bool(sg), R=R, e2=e2, k1=k1, k2=k2, k3=k3, s0=s0, value=float(v) / 4.5), 'cone'


def lean(D):
    z = lambda t: '(%s)' % ', '.join('(%d)' % v if v < 0 else '%d' % v for v in t); nr = lambda N: '⟨%d, %s, %s⟩' % (N['K'], z(N['F']), z(N['mx'])); q = lambda x: '%d' % x if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)
    return '⟨%s, %s, %s, %s, %d, %d, %d, %d, %d, %s⟩' % (nr(D['N0']), nr(D['N1']), nr(D['N2']), 'true' if D['sg'] else 'false', D['R'], D['e2'], D['k1'], D['k2'], D['k3'], q(D['s0']))


if __name__ == '__main__':
    n = {}
    with open(sys.argv[2], 'w') as fo:
        for l in open(sys.argv[1]): r = json.loads(l); t0 = time.time(); D, w = search(r); k = w if D else ' '.join(w.split()[:2]); n[k] = n.get(k, 0) + 1; fo.write('%s\t%s\t%s\t%s\t%.2f\n' % (r['tag'], r['node'], w, 'R %.3g e2 %.2g value %.3f' % (D['R'] / T64, D['e2'] / T64, D['value']) if D else '-', time.time() - t0)); fo.flush()
    print(n)
