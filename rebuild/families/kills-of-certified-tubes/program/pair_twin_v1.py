#!/usr/bin/env python3
"""pair_twin_v1.py: kind P = HOLD on all three rotations, or the CONE kill, with ANY set of pairs in PAIR FORM and any tight rotation w = omega^k; exact twin of the Lean check LBHCNK.pChk (PiecePV1).
At a zero b_q = w (1 + d_i d_j) R_q has b_q^3 = 1 + d_i d_j for each of the six pairs q, hence m_q (1 - b_q) = - m_q d_i d_j / (1 + b_q + b_q^2): nothing cancels when b_q is near 1.
  S - w E = sum over the direct pairs of m_q (1 - b_q)  -  sum over the pairs in pair form of m_q d_i d_j / D_q.
Models: V = (S - w E)/Lam * prod |Dh_q|^2 by a recursion over the pairs in pair form (num, den).
search(c) -> (D or None, why).  lean(D) -> Lean term of PDat.   usage: pair_twin_v1.py CERTS.jsonl OUT.tsv"""
import sys, os, json, math, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hold_twin_v1 as HT
import cone_twin_v2 as CT
E = HT.E; K = E.K; T64 = E.T64; E.BND = 1 << 199   # Lean bound: 2^200
QM = [[0], [1], [2], [0, 1], [0, 2], [1, 2]]; QD = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]; QR = [4, 5, 6, 7, 8, 9]; tO = [(T64, [], [])]
tS = lambda q: [(T64, QM[q], [])]
tE = lambda q: [(T64, QM[q], [QR[q]]), (T64, QM[q], QD[q] + [QR[q]])]
tN = lambda q: [(T64, QM[q], QD[q])]
tX = lambda q: [(T64, [], [QR[q]]), (T64, [], QD[q] + [QR[q]])]
SQ3 = math.isqrt(3 << 126)   # floor(2^64 sqrt(3)/2)
ROT = [(T64, 0), (-(1 << 63), SQ3), (-(1 << 63), -SQ3)]
WC = [complex(a / T64, b / T64) for a, b in ROT]; TAU = float(os.environ.get('PTAU', '.3')); LAST = {}


def c0(s, p): d = K.digit1(s.A.L); return ((p[0] & d) - (p[1] & d)) / 2.0 ** p[2]
def cc(s, X): return complex(c0(s, X[0]), c0(s, X[1]))
def rot(s, k): cE = lambda v: K.padd(s.A.L, K.pconstInt(64, v), s.err); return s.natC(T64) if k == 0 else (cE(ROT[k][0]), cE(ROT[k][1]))


def core(s, k, dirs, prs, N1):
    """(num, den) of (S - w E)/Lam; prs = list of (q, N0, x model, o model); None if a model fails"""
    m = s.A.mul; L = s.A.L; add = lambda a, b: K.cadd(L, a, b); sub = lambda a, b: K.csub(L, a, b); W = rot(s, k); A1 = s.sum(N1, sum((tS(q) for q in dirs), [])); A2 = s.sum(N1, sum((tE(q) for q in dirs), []))
    if A1 is None or A2 is None: return None
    num, den, ks = sub(A1, m(W, A2)), s.natC(T64), []
    for q, N0, x, o in prs:
        n = s.sum(N1, tN(q))
        if n is None: return None
        b = m(W, x); o = s.re(o); o2 = m(o, o); D = add(o2, add(m(o, b), m(b, b))); Dr, Di = s.re(D), s.im(D); kap = s.pos(sub(m(s.natC(2 * T64), Dr), o2))
        if kap is None: return None
        a2 = add(m(Dr, Dr), m(Di, Di)); cj = (D[0], K.psub(L, K.PZERO, D[1])); t = m(o2, m(n, cj)); num = sub(m(a2, num), m(den, t)); den = m(a2, den); ks.append(kap)
    return num, den, ks


def search(c):
    LAST.clear(); s = E.Tw(c); m = s.A.mul; L = s.A.L; add = lambda a, b: K.cadd(L, a, b); sub = lambda a, b: K.csub(L, a, b); size = HT.size; ok = lambda x: x is not None and x[0][5] and x[1][5]
    N2 = s.nrm(E.TZ + E.TS, size(s, E.TZ + E.TS)); Z, S = s.sum(N2, E.TZ), s.sum(N2, E.TS)
    if not (ok(Z) and ok(S)): return None, 'pairs: model'
    y = cc(s, Z) / c0(s, S[0]); k = max(range(3), key=lambda i: (WC[i] * y).real); X = []
    for q in range(6):
        N0 = s.nrm(tX(q) + tO, 1.0); x, o = s.sum(N0, tX(q)), s.sum(N0, tO)
        if not (ok(x) and ok(o)): X.append(None); continue
        o0 = c0(s, o[0]); X.append((q, N0, x, o, WC[k] * cc(s, x) / o0 if o0 else 9e9))
    prs = [v[:4] for v in X if v is not None and abs(v[4] - 1) < TAU]; dirs = [q for q in range(6) if q not in [v[0] for v in prs]]; T = sum((tS(q) + tE(q) for q in dirs), []) + sum((tN(v[0]) for v in prs), []); N1 = s.nrm(T, size(s, T)); r = core(s, k, dirs, prs, N1); tag = 'k%d %s' % (k, ''.join(str(v[0]) for v in prs))
    if r is None or not ok(r[0]): return None, 'pairs: model ' + tag
    num, den, ks = r; CT.LAST.clear(); CT.note(L, s.re(num), s.im(num)); LAST.update(CT.LAST, tag=tag); D = dict(k=k, N1=N1, N2=N2, pf=[(v[0], v[1], kp) for v, kp in zip(prs, ks)], dirs=dirs, tag=tag); Zr = m(rot(s, k), Z)
    k1 = s.pos(s.re(num))
    if k1 is not None:
        B = add(m(s.natC(8 * T64), s.re(S)), m(s.natC(4 * T64), s.re(Zr))); C = m(s.natC(7 * T64), s.im(Zr)); k3, k4 = s.pos(add(B, C)), s.pos(sub(B, C))
        if k3 is None or k4 is None: return None, 'pairs: other rotations ' + tag
        return dict(D, mode='H', k1=k1, k3=k3, k4=k4), 'pairs H ' + tag
    G, Gi = s.re(num), s.im(num); sg = c0(s, Gi[0]) >= 0; f = (lambda R: s.pos(add(G, m(s.natC(R), Gi)))) if sg else (lambda R: s.pos(sub(G, m(s.natC(R), Gi)))); g = None
    for R in (T64, 4 * T64, 12 * T64, 40 * T64, 150 * T64):
        g = f(R)
        if g is not None: break
    if g is None: return None, 'pairs: direction ' + tag
    R, k1 = CT.smallest(f, R, 14); LAST['R'] = R / T64; S2 = m(s.re(S), s.re(S)); df = sub(s.re(S), s.re(Zr)); W2 = add(m(df, df), m(s.im(Zr), s.im(Zr))); g = CT.smallest(lambda n: s.pos(sub(m(s.natC(n), S2), W2)), T64 // 400, 24)
    if g is None: return None, 'pairs: |S - w E| above S/20 ' + tag
    e2, k3 = g; e2 = max(e2, 0); G0 = 1 << 20; s0 = Fr(math.ceil((e2 / T64) ** .1 * G0) + 1, G0)
    while Fr(e2, T64) > s0 ** 10: s0 += Fr(1, G0)
    r = Fr(R, T64); v = s0 ** 2 * (2 * r + (r * r + 2) * s0 ** 5)
    if not v <= Fr(9, 2): return None, 'pairs: value %.3f R %.3g %s' % (float(v) / 4.5, float(r), tag)
    return dict(D, mode='F', sg=bool(sg), R=R, e2=e2, k1=k1, k3=k3, s0=s0, value=float(v) / 4.5), 'pairs F ' + tag



def lean(D):
    """Lean term of PDat"""
    z = lambda t: '(%s)' % ', '.join('(%d)' % v if v < 0 else '%d' % v for v in t); nr = lambda N: '⟨%d, %s, %s⟩' % (N['K'], z(N['F']), z(N['mx'])); q = lambda x: '%d' % x if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator); F = D['mode'] == 'F'
    md = '(some ⟨%s, %d, %d, %s⟩)' % ('true' if D['sg'] else 'false', D['R'], D['e2'], q(D['s0'])) if F else 'none'
    return '⟨%d, %s, %s, [%s], [%s], %s, %d, %d, %d⟩' % (D['k'], nr(D['N1']), nr(D['N2']), ', '.join('%d' % v for v in D['dirs']), ', '.join('⟨%d, %s, %d⟩' % (a, nr(N), k) for a, N, k in D['pf']), md, D['k1'], D['k3'], 0 if F else D['k4'])

