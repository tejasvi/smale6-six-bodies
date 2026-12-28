#!/usr/bin/env python3
# sg_new.py KEY [max] [every]: product form of the kill for the charts c6dev c7dev (mx1), c8dev c9dev (mx3), scalings read from ChR/<chart>/Base.lean; floats
import sys, glob, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sg_test3 import *
c = lambda re_, im=0: ('c', float(re_), float(im)); v = lambda i: ('v', i); I = c(0, 1)
def A(*x):
    r = x[0]
    for y in x[1:]: r = ('add', r, y)
    return r
def Mu(*x):
    r = x[0]
    for y in x[1:]: r = ('mul', r, y)
    return r
def pw(x, n): return Mu(*([x] * n)) if n else c(1)
def mon(a, b): return Mu(pw(v(0), a), pw(v(1), b)) if a or b else c(1)   # u^a r^b
N1 = c(-1); u, s, t = v(0), v(1), v(2); X = A(c(1), Mu(I, t)); O = A(c(1), Mu(t, t)); X2 = Mu(X, X)
def scal(ch):
    T = open(B + 'E3/ChR/%s/Base.lean' % ch).read(); g = {}
    for n in ('a2v', 'Pv', 'ev', 'sv', 'd12v', 'd13v', 'd23v'): g[n] = re.search(r'noncomputable def %s .*?:= (.*)' % n, T).group(1).strip()
    return g
def dpow(x):   # exponents (in half powers of u, r) of a D scaling
    e = [0, 0]
    for m in re.finditer(r'(1 / )?\(sqrtC u\) \^ \((\d+):ℕ\)', x): e[0] += int(m.group(2)) * (-1 if m.group(1) else 1)
    for m in re.finditer(r'(1 / )?r \^ \((\d+):ℕ\)', x): e[1] += int(m.group(2)) * (-1 if m.group(1) else 1)
    return e
def lt(x):   # coefficient sign and powers of the last summand (deviation)
    m = re.search(r'\+ (.*?) \* v[ES]\)$', x).group(1); e = [0, 0]
    for k in re.finditer(r'(1 / )?u \^ \((\d+):ℕ\)', m): e[0] += int(k.group(2)) * (-1 if k.group(1) else 1)
    for k in re.finditer(r'(1 / )?r \^ \((\d+):ℕ\)', m): e[1] += int(k.group(2)) * (-1 if k.group(1) else 1)
    return e
def build(ch):
    g = scal(ch); sg = lambda x: -1 if x.startswith('((-1 : ℂ)') else 1; se, ss = sg(g['ev']), sg(g['sv'])   # e = se a2 + ..., s = ss (-P / r^6) + ...
    d13, d23 = dpow(g['d13v']), dpow(g['d23v']); pe, ps = lt(g['ev']), lt(g['sv']); ps = [ps[0], ps[1] + 6]   # r3 s = - ss P + u^.. r^.. X2
    if ch.startswith('mx1'):
        k = int(re.match(r'\(\(1 / u \^ \((\d+):ℕ\)\)', g['a2v']).group(1)); ep = -1 if '((-1 : ℂ) * Complex.I)' in g['a2v'] else 1; m = re.search(r'\(1 \+ \(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB\)', g['a2v'])
        Bb = A(c(1), Mu(mon(int(m.group(1)), int(m.group(2))), v(3))); ie = c(0, -ep)      # a2 = i ep u^-k B ; 1 / (i ep) = - i ep = ie
        # P = X^2 / O + u^-2k a2 = i ep u^-3k (B + ie u^3k X^2 / O): P1 = O Pp
        assert re.search(r'1 / u \^ \((\d+):ℕ\)', g['Pv']).group(1) == str(2 * k); P1 = A(Mu(O, Bb), Mu(ie, mon(3 * k, 0), X2)); ja = -k; jp = -3 * k
        Ep = A(Mu(c(se), Bb), Mu(ie, mon(pe[0] + k, pe[1]), v(4))); de = Mu(ie, v(4)); ed = pe[0] + k, pe[1]          # Ep - se B = u^.. r^.. de
        S1 = A(Mu(c(-ss), P1), Mu(ie, mon(ps[0] + 3 * k, ps[1]), O, v(5))); dsg = Mu(ie, O, v(5)); sd = ps[0] + 3 * k, ps[1]   # S1 + ss P1 = u^.. r^.. dsg
        # squares: a2^2 = - u^-2k B^2, P^2 = - u^-6k P1^2 / O^2, e^2 = - u^-2k Ep^2, (r3 s)^2 = - u^-6k S1^2 / O^2
        # (1 - a2^2) = u^-2k (u^2k + B^2); r3^2 - P^2 = u^-6k (u^6k r^12 O^2 + P1^2) / O^2
        sig = Mu(c(ss), dsg, A(P1, Mu(c(-ss), S1)))        # P1^2 - S1^2 = (P1 + ss S1)(P1 - ss S1) = ss u^sd dsg (P1 - ss S1)
        dl = Mu(de, A(Ep, Mu(c(se), Bb)))                  # Ep^2 - B^2 = u^ed de (Ep + se B)
        T1 = Mu(A(mon(2 * k, 0), Mu(Bb, Bb)), P1, P1, Ep, Ep, sig); T2 = Mu(A(Mu(mon(6 * k, 12), O, O), Mu(P1, P1)), Bb, Bb, S1, S1, dl)
        w1, w2 = list(sd), list(ed); mn = [min(w1[0], w2[0]), min(w1[1], w2[1])]; G = A(Mu(mon(w1[0] - mn[0], w1[1] - mn[1]), T1), Mu(mon(w2[0] - mn[0], w2[1] - mn[1]), T2))
        # denominator: r3^2 (e^3 - s^3) = r^-6 (i ep)^3 (u^-3k r^18 Ep^3 - u^-9k S1^3 / O^3); s^2; e^2 - a2^4 = - u^-4k (B^4 + u^2k Ep^2)
        D = Mu(c(0, ep), A(pw(S1, 3), Mu(N1, mon(6 * k, 18), pw(O, 3), pw(Ep, 3))), S1, S1, A(pw(Bb, 4), Mu(mon(2 * k, 0), Ep, Ep)))
    else:
        k = int(re.match(r'\(\(u \^ \((\d+):ℕ\)\)', g['a2v']).group(1)); m = re.search(r'\(\(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB - \(1 : ℂ\)\)', g['a2v']); p, q = int(m.group(1)), int(m.group(2))
        Bb = A(N1, Mu(mon(p, q), v(3)))                     # a2 = u^k B, B = -1 + u^p r^q X0
        # P = (X^2 / O)(1 + u^-k a2) = (X^2 / O) u^p r^q X0
        assert re.search(r'1 / u \^ \((\d+):ℕ\)', g['Pv']).group(1) == str(k); P1 = Mu(X2, v(3))       # P = u^p r^q P1 / O
        Ep = A(Mu(c(se), Bb), Mu(mon(pe[0] - k, pe[1]), v(4))); de = v(4); ed = pe[0] - k, pe[1]      # e = u^k Ep
        S1 = A(Mu(c(-ss), P1), Mu(mon(ps[0] - p, ps[1] - q), O, v(5))); dsg = Mu(O, v(5)); sd = ps[0] - p, ps[1] - q     # r3 s = u^p r^q S1 / O
        sig = Mu(c(ss), dsg, A(P1, Mu(c(-ss), S1))); dl = Mu(de, A(Ep, Mu(c(se), Bb)))
        # H = (1 - a2^2) P^2 e^2 (P^2 - r3^2 s^2) + (r3^2 - P^2) a2^2 r3^2 s^2 (e^2 - a2^2), times O^4
        T1 = Mu(A(c(1), Mu(N1, mon(2 * k, 0), Bb, Bb)), P1, P1, Ep, Ep, sig); w1 = [4 * p + 2 * k + sd[0], 4 * q + sd[1]]
        T2a = Mu(O, O, Bb, Bb, S1, S1, dl); w2 = [2 * p + 4 * k + ed[0], 2 * q + ed[1] + 12]; T2b = Mu(N1, P1, P1, Bb, Bb, S1, S1, dl); w3 = [4 * p + 4 * k + ed[0], 4 * q + ed[1]]
        mn = [min(w1[i], w2[i], w3[i]) for i in (0, 1)]; f = lambda w: mon(w[0] - mn[0], w[1] - mn[1]); G = A(Mu(f(w1), T1), Mu(f(w2), T2a), Mu(f(w3), T2b))
        # denominator: r3^2 e^3 - (r3 s)^3 / r^6 = r^-6 (r^18 u^3k Ep^3 - u^3p r^3q S1^3 / O^3); (r3 s)^2; e^2 - a2^4 = u^2k (Ep^2 - u^2k B^4)
        a_, b_ = [3 * k, 18], [3 * p, 3 * q]; mn = [min(a_[i], b_[i]) for i in (0, 1)]
        D = Mu(A(Mu(mon(a_[0] - mn[0], a_[1] - mn[1]), pw(O, 3), pw(Ep, 3)), Mu(N1, mon(b_[0] - mn[0], b_[1] - mn[1]), pw(S1, 3))), S1, S1, A(Mu(Ep, Ep), Mu(N1, mon(2 * k, 0), pw(Bb, 4))))
    e13, e23 = [3 * x for x in d13], [3 * x for x in d23]; mn = [min(e13[i], e23[i]) for i in (0, 1)]; a, b = [e13[i] - mn[i] for i in (0, 1)], [e23[i] - mn[i] for i in (0, 1)]
    assert a[0] % 2 == 0 and b[0] % 2 == 0, (d13, d23); C3 = A(Mu(mon(a[0] // 2, a[1]), pw(v(7), 3)), Mu(N1, mon(b[0] // 2, b[1]), pw(v(8), 3)))
    # second form, only mx1: M2 = (P^2 - r3^2 a2^2)(a2^2 sg + P^2 de), sg = P^2 - r3^2 s^2, de = e^2 - a2^2; d23^2 (P^2 - r3^2 a2^2)(r3^2 a2^2 s^2 - P^2 e^2) = a2^2 P^2 e^2 r3^2 s^2
    N2 = D2 = None
    if ch.startswith('mx1'):
        # P^2 - r3^2 a2^2 = - u^-6k (P1^2 - u^4k r^12 O^2 B^2) / O^2 ; a2^2 sg = u^-8k B^2 (P1^2 - S1^2) / O^2 ; P^2 de = u^-8k P1^2 (Ep^2 - B^2) / O^2
        q1 = A(Mu(P1, P1), Mu(N1, mon(4 * k, 12), O, O, Bb, Bb)); w1, w2 = list(sd), list(ed); mm = [min(w1[i], w2[i]) for i in (0, 1)]
        q2 = A(Mu(mon(w1[0] - mm[0], w1[1] - mm[1]), Bb, Bb, sig), Mu(mon(w2[0] - mm[0], w2[1] - mm[1]), P1, P1, dl)); M2 = Mu(q1, q2)       # M2_true = - u^(-14k + mm0) r^mm1 M2 / O^4
        R = Mu(Bb, Bb, P1, P1, Ep, Ep, S1, S1)       # a2^2 P^2 e^2 r3^2 s^2 = u^-16k R / O^4
        # d13^3 M2_true + d23 (..) = [ - u^(e13 - 14k + mm0) r^(..) X4^3 M2 + u^(d23 - 16k) r^(..) X5 R ] / O^4, exponents of u in half powers
        a = [e13[0] + 2 * (-14 * k + mm[0]), e13[1] + mm[1]]; b = [d23[0] + 2 * (-16 * k), d23[1]]; mn = [min(a[i], b[i]) for i in (0, 1)]; a = [a[i] - mn[i] for i in (0, 1)]; b = [b[i] - mn[i] for i in (0, 1)]
        assert a[0] % 2 == 0 and b[0] % 2 == 0, (a, b)
        N2 = Mu(A(Mu(N1, mon(a[0] // 2, a[1]), pw(v(7), 3), M2), Mu(mon(b[0] // 2, b[1]), v(8), R)), G); D2 = Mu(N1, D, M2)
    return Mu(C3, G), D, C3, G, N2, D2
if __name__ == '__main__':
    key = sys.argv[1]; mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9; ev_ = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    fs = sorted(glob.glob(B + 'E4/L/*/*%s*.lean' % key))[::ev_][:mx]; rows = [r for f in fs for r in leaves(f)]; print(key, len(fs), 'modules', len(rows), 'leaves')
    for ch in sorted(set(r['ch'] for r in rows)):
        rr = [r for r in rows if r['ch'] == ch]; E, env, pc, h = load(rr); d = defs(B + 'E3/K/%s.lean' % ch, ['KN', 'KD']); N, Dn, C3, G, N2, D2 = build(ch); m = {}
        kn, kd = ev(E, d['KN'], env, m), ev(E, d['KD'], env, m); n1, d1 = ev(E, N, env, m), ev(E, Dn, env, m); z = lambda a: a[0].c + 1j * a[1].c
        q0 = z(kn) / z(kd); q1 = z(n1) / z(d1); dph = np.angle(q1 / q0); K0 = cmul(E, kn, (kd[0], E.neg(kd[1]))); K = cmul(E, n1, (d1[0], E.neg(d1[1]))); a = E.rad(K0[1]) / abs(K0[1].c); b = E.rad(K[1]) / abs(K[1].c)
        print(ch, len(rr), 'leaves; phase of new minus old ratio at the centres: max %.2g rad; old test passes %d, NEW TEST PASSES %d, worst err/value %.3g' % (abs(dph).max(), int((a < 1).sum()), int((b < 1).sum()), b.max()))
        if N2:
            n2, d2 = ev(E, N2, env, m), ev(E, D2, env, m); K2 = cmul(E, n2, (d2[0], E.neg(d2[1]))); b2 = E.rad(K2[1]) / abs(K2[1].c); print('     second form: phase of second minus first max %.2g; passes %d, worst %.3g; one of the two passes %d' % (abs(np.angle(z(n2) / z(d2) / q1)).max(), int((b2 < 1).sum()), b2.max(), int((np.minimum(b, b2) < 1).sum()))); b = np.minimum(b, b2)
        bad = np.where(b >= 1)[0]
        for j in list(bad[np.argsort(-b[bad])][:3]): print('      open: u %.4g+-%.2g s %.4g+-%.2g t %.4g+-%.2g err/value %.3g phase %.4g' % (pc[j, 0], h[j, 0], pc[j, 1], h[j, 1], pc[j, 2], h[j, 2], b[j], np.angle(q1[j])))
