#!/usr/bin/env python3
# sg_gen2.py: product forms F1 FA FB for the charts of class 143 that are not deviation charts (chart maps read from E3/ChR/<chart>.lean, only uscale A = 0)
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sg_sq import *
Y2 = Mu(A(c(1), Mu(N1, I, t)), A(c(1), Mu(N1, I, t)))   # (1 - i tau)^2
def maps(ch):
    p = B + 'E3/ChR/%s.lean' % ch; T = open(p).read()
    if 'def a2v' not in T: T = open(B + 'E3/ChR/%s/Base.lean' % ch).read()
    g = {n: re.search(r'noncomputable def %s .*?:= (.*)' % n, T).group(1).strip() for n in ('a2v', 'Pv', 'ev', 'sv', 'd12v', 'd13v', 'd23v')}; g['A'] = int(re.search(r'^  A := (\d+)', open(p).read(), re.M).group(1)); return g
def mono(x, v_):   # monomial map '(u^a) * (r^b) * v' or with 1 / : exponents (u in half powers)
    e = [0, 0]
    for m in re.finditer(r'(1 / )?\(?sqrtC u\)? \^ \((\d+):ℕ\)', x): e[0] += int(m.group(2)) * (-1 if m.group(1) else 1)
    for m in re.finditer(r'(1 / )?\bu \^ \((\d+):ℕ\)', x): e[0] += 2 * int(m.group(2)) * (-1 if m.group(1) else 1)
    for m in re.finditer(r'(1 / )?\br \^ \((\d+):ℕ\)', x): e[1] += int(m.group(2)) * (-1 if m.group(1) else 1)
    assert re.search(r'\* %s\)$' % v_, x) and '+' not in x and ' - ' not in x, x; return e
def pars2(ch):   # kind and exponents of the chart map
    g = maps(ch); r = {'A': g['A']}
    m = re.match(r'\(\(1 / u \^ \((\d+):ℕ\)\) \* \(\((-?1) : ℂ\) \* Complex\.I\) \* \(1 \+ \(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB\)\)$', g['a2v'])
    if m: r['kind'] = 'A'; r['k'], r['ep'], r['p'], r['q'] = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))
    else:
        m = re.match(r'\(\(u \^ \((\d+):ℕ\)\) \* \(\(u \^ \((\d+):ℕ\)\) \* \(r \^ \((\d+):ℕ\)\) \* vB - (\(1 : ℂ\)|\(X \^ 2 / O\)|\(Y \^ 2 / O\))\)\)$', g['a2v']); assert m, g['a2v']
        r['kind'] = 'B'; r['k'], r['p'], r['q'] = int(m.group(1)), int(m.group(2)), int(m.group(3)); r['w'] = m.group(4)
    m = re.match(r'\((\(1 : ℂ\)|\(Y \^ 2 / O\)|\(X \^ 2 / O\)) \* \((\(X \^ 2 / O\)|\(1 : ℂ\)) \+ (\(1 : ℂ\)|\(X \^ 2 / O\)) \* \(1 / u \^ \((\d+):ℕ\)\) \* a2v u r X Y O vB\)\)$', g['Pv']); assert m, g['Pv']
    r['P'] = m.groups(); r['e'], r['s'] = mono(g['ev'], 'vE'), mono(g['sv'], 'vS'); r['d12'], r['d13'], r['d23'] = mono(g['d12v'], 'vD12'), mono(g['d13v'], 'vD13'), mono(g['d23v'], 'vD23'); return r
W_ = {'(1 : ℂ)': Q(c(1)), '(X ^ 2 / O)': Q(X2, 0, 0, 1), '(Y ^ 2 / O)': Q(Y2, 0, 0, 1)}
def quant2(ch):   # chart argument U = u r^A, u = env 0: U^k = u^k r^(A k)
    r = pars2(ch); k, p, q, Ar = r['k'], r['p'], r['q'], r['A']; w3, w1, w2, n = r['P']; n = int(n); U = lambda h2, b_: (h2, b_ + (Ar * h2) // 2)
    assert Ar == 0 or all(r[x][0] % 2 == 0 for x in ('e', 's', 'd12', 'd13', 'd23')), 'half powers with uscale'
    if r['kind'] == 'A': a2 = Q(Mu(c(0, r['ep']), A(c(1), Mu(mon(p, q + Ar * p), v(3)))), *U(-2 * k, 0)); P = W_[w3] * (W_[w1] + W_[w2] * Q(c(1), *U(-2 * n, 0)) * a2)
    else:
        a2 = Q(Mu(mon(p, q + Ar * p), v(3)), *U(2 * k, 0)) - W_[r['w']] * Q(c(1), *U(2 * k, 0)); assert n == k
        assert (w1, w2, r['w']) in (('(X ^ 2 / O)', '(1 : ℂ)', '(X ^ 2 / O)'), ('(X ^ 2 / O)', '(X ^ 2 / O)', '(1 : ℂ)')), (w1, w2, r['w'])   # the constant part of w1 + w2 U^-k a2 cancels
        P = W_[w3] * W_[w2] * Q(v(3), *U(2 * p, q))
    e = Q(v(4), *U(*r['e'])); R = Q(v(5), *U(r['s'][0], r['s'][1] + 6)); d = [Q(v(6 + i), *U(*r[x])) for i, x in enumerate(('d12', 'd13', 'd23'))]; return a2, P, e, R, d
def forms2(ch):
    a2, P, e, R, (d12, d13, d23) = quant2(ch); r3, one = Q(c(1), 0, 6), K_(1); de = e ** 2 - a2 ** 2; sg_ = P ** 2 - R ** 2
    H = (one - a2 ** 2) * P ** 2 * e ** 2 * sg_ + (r3 ** 2 - P ** 2) * a2 ** 2 * R ** 2 * de; DN = r3 ** 2 * e ** 3 - R ** 3 * Q(c(1), 0, -6); W = e ** 2 - a2 ** 4; S12, S13, S23 = d12 ** 3, d13 ** 3, d23 ** 3
    return {'F1': (H * (S13 - S23), DN * R ** 2 * W), 'FA': (H * (S12 - S23), DN * (r3 ** 2 * R ** 2 - P ** 4) * e ** 2), 'FB': (H * (S13 - S12), DN * (P ** 4 * e ** 2 - r3 ** 2 * a2 ** 4 * R ** 2)), 'F0': (d12 ** 3 * r3 ** 2 * (a2 ** 2 - one) - S13 * (P ** 2 - r3 ** 2) + S23 * (P ** 2 - r3 ** 2 * a2 ** 2), DN)}
if __name__ == '__main__':
    for ch in sys.argv[1:]: print(ch, pars2(ch)); f = forms2(ch); print({k: (x[0].a, x[0].b, x[0].o, x[1].a, x[1].b, x[1].o) for k, x in f.items()})
