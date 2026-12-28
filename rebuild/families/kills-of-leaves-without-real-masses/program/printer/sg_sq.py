#!/usr/bin/env python3
# sg_sq.py KEY [max] [every]: SQUARE form of the kill (phase of q5^2) for the dev charts; floats
import sys, glob, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sg_new import *
class Q:   # value = ce * u^(a/2) r^b / O^o
    def __init__(q, ce, a=0, b=0, o=0): q.ce, q.a, q.b, q.o = ce, a, b, o
    def __mul__(x, y): return Q(Mu(x.ce, y.ce), x.a + y.a, x.b + y.b, x.o + y.o)
    def __pow__(x, n): return Q(pw(x.ce, n), x.a * n, x.b * n, x.o * n)
    def __neg__(x): return Q(Mu(N1, x.ce), x.a, x.b, x.o)
    def __add__(x, y):
        a, b, o = min(x.a, y.a), min(x.b, y.b), max(x.o, y.o)
        def al(z):
            d = z.a - a; assert d % 2 == 0, 'half power'
            f = [z.ce]
            if d or z.b - b: f.insert(0, mon(d // 2, z.b - b))
            if o - z.o: f.append(pw(O, o - z.o))
            return Mu(*f)
        return Q(A(al(x), al(y)), a, b, o)
    def __sub__(x, y): return x + (-y)
def K_(z): return Q(c(z.real, z.imag) if isinstance(z, complex) else c(z))
def quant(ch):
    g = scal(ch); sg = lambda x: -1 if x.startswith('((-1 : ℂ)') else 1; se, ss = sg(g['ev']), sg(g['sv']); d12, d13, d23 = dpow(g['d12v']), dpow(g['d13v']), dpow(g['d23v']); pe, ps = lt(g['ev']), lt(g['sv'])
    if ch.startswith('mx1'):
        k = int(re.match(r'\(\(1 / u \^ \((\d+):ℕ\)\)', g['a2v']).group(1)); ep = -1 if '((-1 : ℂ) * Complex.I)' in g['a2v'] else 1; m = re.search(r'\(1 \+ \(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB\)', g['a2v'])
        a2 = Q(Mu(c(0, ep), A(c(1), Mu(mon(int(m.group(1)), int(m.group(2))), v(3)))), -2 * k); P = Q(X2, 0, 0, 1) + Q(c(1), -4 * k) * a2
    else:
        k = int(re.match(r'\(\(u \^ \((\d+):ℕ\)\)', g['a2v']).group(1)); m = re.search(r'\(\(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB - \(1 : ℂ\)\)', g['a2v']); p, q = int(m.group(1)), int(m.group(2))
        a2 = Q(A(N1, Mu(mon(p, q), v(3))), 2 * k); P = Q(Mu(X2, v(3)), 2 * p, q, 1)
    dE = Q(v(4), 2 * pe[0], pe[1]); e = K_(se) * a2 + dE; de = dE * (e + K_(se) * a2)                       # e^2 - a2^2 = (e - se a2)(e + se a2)
    dR = Q(v(5), 2 * ps[0], ps[1] + 6); R = K_(-ss) * P + dR; sg_ = K_(ss) * dR * (P - K_(ss) * R)            # P^2 - R^2 = (P + ss R)(P - ss R), P + ss R = ss dR
    r3 = Q(c(1), 0, 6); one = K_(1)
    return dict(a2=a2, P=P, e=e, de=de, R=R, sg=sg_, r3=r3, one=one, d12=Q(v(6), d12[0], d12[1]), d13=Q(v(7), d13[0], d13[1]), d23=Q(v(8), d23[0], d23[1]))
def forms(ch):
    q = quant(ch); a2, P, e, de, R, sg_, r3, one, d12, d13, d23 = [q[k] for k in ('a2', 'P', 'e', 'de', 'R', 'sg', 'r3', 'one', 'd12', 'd13', 'd23')]
    H = (one - a2 ** 2) * P ** 2 * e ** 2 * sg_ + (r3 ** 2 - P ** 2) * a2 ** 2 * R ** 2 * de; DN = r3 ** 2 * e ** 3 - R ** 3 * Q(c(1), 0, -6); W = e ** 2 - a2 ** 4      # DnF = r3^2 (e^3 - s^3), s = R / r3
    S12, S13, S23 = d12 ** 3, d13 ** 3, d23 ** 3
    n13, k13 = -(P ** 2 * R ** 2), (P ** 2 - r3 ** 2) * sg_; n23, k23 = -(a2 ** 2 * P ** 2 * e ** 2 * R ** 2), (P ** 2 - r3 ** 2 * a2 ** 2) * (a2 ** 2 * sg_ + P ** 2 * de)
    out = {}; D0 = DN * R ** 2 * W
    out['F1'] = (H * (S13 - S23), D0)
    out['FA'] = (H * (S12 - S23), DN * (r3 ** 2 * R ** 2 - P ** 4) * e ** 2); out['FB'] = (H * (S13 - S12), DN * (P ** 4 * e ** 2 - r3 ** 2 * a2 ** 4 * R ** 2))
    two = K_(2)
    # one power of the main unknown: S23 = d23 n23 / k23 (k23 = den), S13 = d13 n13 / k13
    out['L23'] = (H * (S13 * k23 - d23 * n23), D0 * k23); out['L13'] = (H * (d13 * n13 - S23 * k13), D0 * k13)
    out['SQ23'] = (H ** 2 * (n23 ** 3 - two * k23 ** 3 * S13 * S23 + k23 ** 3 * S13 ** 2), D0 ** 2 * k23 ** 3)
    out['SQ13'] = (H ** 2 * (n13 ** 3 - two * k13 ** 3 * S13 * S23 + k13 ** 3 * S23 ** 2), D0 ** 2 * k13 ** 3)
    if ch.startswith('mx1'):
        rest = e ** 2 * S13 - W * S12; Br = rest - a2 ** 4 * S23; D3 = DN * W * P ** 4 * e ** 2
        out['F3'] = (H * Br, D3)
        out['SQ3'] = (H ** 2 * (a2 ** 8 * n23 ** 3 - two * k23 ** 3 * a2 ** 4 * S23 * rest + k23 ** 3 * rest ** 2), D3 ** 2 * k23 ** 3)
    return out
if __name__ == '__main__':
    key = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9; ev_ = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    fs = sorted(glob.glob(B + 'E4/L/*/*%s*.lean' % key))[::ev_][:mx]; rows = [r for f in fs for r in leaves(f)]; print(key, len(fs), 'modules', len(rows), 'leaves')
    for ch in sorted(set(r['ch'] for r in rows)):
        rr = [r for r in rows if r['ch'] == ch]; E, env, pc, h = load(rr); d = defs(B + 'E3/K/%s.lean' % ch, ['KN', 'KD']); m = {}; z = lambda a: a[0].c + 1j * a[1].c
        q0 = z(ev(E, d['KN'], env, m)) / z(ev(E, d['KD'], env, m)); L = []; best = np.full(len(rr), 1e300)
        for nm, (N, Dn) in forms(ch).items():
            n1, d1 = ev(E, N.ce, env, m), ev(E, Dn.ce, env, m); q1 = z(n1) / z(d1); K = cmul(E, n1, (d1[0], E.neg(d1[1]))); b = E.rad(K[1]) / np.maximum(abs(K[1].c), 1e-300); ref = q0 ** 2 if nm.startswith('SQ') else q0
            L.append('%s %d (worst %.2g, phase dev %.1g)' % (nm, int((b < 1).sum()), b.max(), abs(np.angle(q1 / ref)).max())); best = np.minimum(best, b)
        print(ch, len(rr), 'leaves:', '; '.join(L), '| any form', int((best < 1).sum()))
        bad = np.where(best >= 1)[0]
        for j in list(bad[np.argsort(-best[bad])][:3]): print('      open: u %.4g+-%.2g s %.4g+-%.2g t %.4g+-%.2g err/value %.3g phase %.4g' % (pc[j, 0], h[j, 0], pc[j, 1], h[j, 1], pc[j, 2], h[j, 2], best[j], np.angle(q0[j])))
