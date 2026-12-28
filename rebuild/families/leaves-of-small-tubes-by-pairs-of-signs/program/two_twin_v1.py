#!/usr/bin/env python3
"""two_twin_v1.py: T1 with TWO heavy bodies on a box of a tube certificate; exact twin of the Lean check LBHCNK.dChk (PieceDV1, theorem TH.t1PL_of_twoHeavy) and search of its numbers.
search(c) -> (D or None, why).  lean(D) -> Lean term of DDat.   usage: two_twin_v1.py CERTS.jsonl OUT.tsv"""
import sys, os, json, math, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e71_twin_v1 as E
K = E.K; T64 = E.T64; BND = E.BND
LAST = {}   # numbers of the last search that failed only in the final value: cw, q (light bodies), d
tR = lambda j: [(T64, [], [j])]
tB = lambda a, b: [(T64, [], [a]), (T64, [], [9]), (-T64, [], [b])]
tM2 = [(T64, [], []), (T64, [0, 0], []), (T64, [1, 1], []), (T64, [2, 2], []), (2 * T64, [0], []), (2 * T64, [1], []), (2 * T64, [2], []), (2 * T64, [0, 1], []), (2 * T64, [0, 2], []), (2 * T64, [1, 2], [])]
tP = lambda a, b: [(T64, [], [a]), (T64, [0, 0], [a]), (T64, [2, 2], [a]), (2 * T64, [0], [a]), (2 * T64, [2], [a]), (2 * T64, [0, 2], [a]), (T64, [1], [a]), (T64, [0, 1], [a]), (T64, [1, 2], [a]),
                   (-T64, [1], [9]), (-T64, [0, 1], [9]), (-T64, [1, 2], [9]), (T64, [1], [b]), (T64, [0, 1], [b]), (T64, [1, 1], [b]), (T64, [1, 2], [b])]
tW = [lambda w: [(w, [2], []), (-T64, [], [])], lambda w: [(w, [2], []), (-T64, [0], [])], lambda w: [(w, [2], []), (-T64, [1], [])]]


def nrmK(s, terms, KK, F=None):
    te = [s.te(t) for t in terms]
    if F is None: F = tuple(min(e[i] for e in te) for i in range(3))
    return dict(K=KK, F=F, mx=tuple(max(e[i] for e in te) - F[i] for i in range(3)))


def upd(x, g=1 << 40): return Fr(math.ceil(x * g), g)
def lod(x, g=1 << 40): return Fr(math.floor(x * g), g)
def sqrt_up(x, g=1 << 40): r = Fr(x); n = math.isqrt(math.floor(r * g * g)) + 1; return Fr(n, g)
def sqrt_lo(x, g=1 << 40): return Fr(math.isqrt(math.floor(Fr(x) * g * g)), g)


def largest(f, hi, n=44):
    """largest n in [0, hi] with f(n) (monotone), and its kappa; None if f(0) fails"""
    r = f(0)
    if r is None: return None
    b = (0, r); lo = 0; q = f(hi)
    if q is not None: return hi, q
    for _ in range(n):
        m = (lo + hi) // 2
        if m <= lo: break
        q = f(m)
        if q is None: hi = m
        else: lo = m; b = (m, q)
    return b


def smallest(f, hi, n=44):
    q = f(hi)
    if q is None: return None
    b = (hi, q); lo = 0
    for _ in range(n):
        m = (lo + hi) // 2
        if m <= lo: break
        q = f(m)
        if q is None: lo = m
        else: hi = m; b = (m, q)
    return b


def search(c):
    s = E.Tw(c); L = s.A.L; mul = s.A.mul; sub = lambda a, b: K.csub(L, a, b); add = lambda a, b: K.cadd(L, a, b); ok = lambda x: x is not None and x[0][5] and x[1][5]; ab2 = lambda X: add(mul(s.re(X), s.re(X)), mul(s.im(X), s.im(X)))
    NR = nrmK(s, sum((tR(j) for j in range(5, 10)), []), T64); rho = [c['rhoC'][k] / T64 * s.zp(s.row('G', k)) for k in range(3)]; M = 1 + sum(rho); NM = s.nrm(tM2, M * M); NP = nrmK(s, tP(6, 5) + tP(8, 7), NM['K'], tuple(a + b for a, b in zip(NR['F'], NM['F'])))
    A, B0, B1, R6, R8, M2, P0, P1 = s.sum(NR, tR(9)), s.sum(NR, tB(6, 5)), s.sum(NR, tB(8, 7)), s.sum(NR, tR(6)), s.sum(NR, tR(8)), s.sum(NM, tM2), s.sum(NP, tP(6, 5)), s.sum(NP, tP(8, 7))
    if not all(map(ok, (A, B0, B1, R6, R8, M2, P0, P1))): return None, 'two: model'
    mg = lambda X: (K.pmagAtSWAR(L, s.A.sg, s.A.d1, 80, X[0]), K.pmagAtSWAR(L, s.A.sg, s.A.d1, 80, X[1]))
    def up(X): a, b = mg(X); return sqrt_up(Fr(a * a + b * b, 1 << 160))
    hA, hB0, hB1, m03, m13 = map(up, (A, B0, B1, R6, R8)); a2 = ab2(A); g = largest(lambda n: s.pos(sub(a2, s.natC(n))), 1 << 80)
    if g is None or g[0] == 0: return None, 'two: |A|'
    lA2, k1 = g; m2 = mul(s.re(M2), s.re(M2)); d2 = []
    for P in (P0, P1):
        p2 = ab2(P); g = largest(lambda n: s.pos(sub(p2, mul(s.natC(n), m2))), 1 << 80)
        if g is None or g[0] == 0: return None, 'two: quadratic at the centre of mass'
        d2.append(g)
    ws = []
    for i in range(3):
        v = (1 / rho[2], rho[0] / rho[2], rho[1] / rho[2])[i]; Nk = s.nrm(tW[i](T64), max(v, 1e-300) * rho[2] + (1, rho[0], rho[1])[i]); g = smallest(lambda w: (lambda X: None if X is None else s.pos(X))(s.sum(Nk, tW[i](w))) if w > 0 else None, min(1 << 72, max(1 << 12, int(v * T64 * 4096) + 4096)), 60)
        if g is None: return None, 'two: masses'
        ws.append((Nk, *g))
    W0, W1, cw = [upd(Fr(w[1], T64), T64) for w in ws]; lA = sqrt_lo(Fr(lA2, T64)); de = [sqrt_lo(Fr(x[0], T64)) for x in d2]
    if lA <= 0 or cw >= 1 << 20: return None, 'two: sizes'
    T0, T1 = [max(Fr(1), upd((a + b) / lA)) for a, b in ((hB0, m03), (hB1, m13))]; G = 1 << 70; ep = upd(W0 * T0 + W1 * T1, G); c1 = upd(cw / (1 + cw)); x3 = c1 + ep
    if x3 >= 1 or c1 >= 1: return None, 'two: centre of mass'
    gg = []
    for dl, hB, TT in ((de[0], hB0, T0), (de[1], hB1, T1)):
        v = (dl - ep * (hA * (x3 + c1) + hB)) / (hA * (x3 + TT) + hB)
        if v <= 0: return None, 'two: light body near the centre of mass'
        gg.append(lod(v))
    if min(gg) <= 0: return None, 'two: light body near the centre of mass'
    e0, e1 = [sqrt_up(w * w * x3 / g, G) for w, g in ((W0, gg[0]), (W1, gg[1]))]; d = upd(cw * cw * ep / ((1 - x3) * (1 - c1)), G); rp = sqrt_up(d, G); rm = upd(cw * cw * c1 / (1 - c1)); e2 = sqrt_up(rm + d); et = e0 + e1; q = 2 * et * (1 + e2) + et * et; v1 = 2 * rp + rm + d + q; v2 = max(2 * rp + Fr(1, 2) + d + q, 2 * d + rm + d + q)
    LAST.clear(); LAST.update(cw=float(cw), q=float(q), d=float(d))
    if d > Fr(1, 4) or not min(v1, v2) < 1: return None, 'two: value %.4f' % float(min(v1, v2))
    n = [lA, hA, hB0, hB1, m03, m13, T0, T1, W0, W1, cw, c1, ep, x3, de[0], de[1], gg[0], gg[1], e0, e1, e2, d, rp, rm]
    return dict(NR=NR, NM=NM, NP=NP, N=[w[0] for w in ws], lA2=lA2, d2=[x[0] for x in d2], W=[w[1] for w in ws], k=[k1, d2[0][1], d2[1][1]] + [w[2] for w in ws], n=n, value=float(min(v1, v2))), 'two'


def lean(D):
    z = lambda t: '(%s)' % ', '.join('(%d)' % v if v < 0 else '%d' % v for v in t); nr = lambda N: '⟨%d, %s, %s⟩' % (N['K'], z(N['F']), z(N['mx'])); q = lambda x: '%d' % x if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)
    return '⟨%s, %s, %s, %s, %d, %d, %d, %d, %d, %d, %s, ⟨%s⟩⟩' % (nr(D['NR']), nr(D['NM']), nr(D['NP']), ', '.join(map(nr, D['N'])), D['lA2'], *D['d2'], *D['W'], ', '.join('%d' % k for k in D['k']), ', '.join(map(q, D['n'])))


if __name__ == '__main__':
    n = {}
    with open(sys.argv[2], 'w') as fo:
        for l in open(sys.argv[1]): r = json.loads(l); t0 = time.time(); D, w = search(r); k = w if D else w.split(' 1.')[0].split(' 0.')[0]; n[k] = n.get(k, 0) + 1; fo.write('%s\t%s\t%s\t%s\t%.2f\n' % (r['tag'], r['node'], w, '%.4f' % D['value'] if D else '-', time.time() - t0)); fo.flush()
    print(n)
