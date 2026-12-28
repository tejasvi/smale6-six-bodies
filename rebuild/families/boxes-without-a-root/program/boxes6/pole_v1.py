import sys, os, cmath, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/pyr')
from fieldy_v1 import coef, roots
from fractions import Fraction as F
def G(s, A, T, which):
    a4, a3, a2, tp, tm, m2, m3, e = coef(s, A, T); u = -(m3 * tm + 2 * e * tp) / (m2 * tp) if which == 3 else 1.0
    return a4 * (u ** 4 + 2 * u) + a3 * (4 * u ** 3 + 2) + a2 * u * u
def solve(s, A, T, which):
    for _ in range(60):
        g = G(s, A, T, which); d = 1e-6; ga = (G(s, A + d, T, which) - g) / d; gt = (G(s, A, T + d, which) - g) / d; D = ga.real * gt.imag - ga.imag * gt.real
        if abs(D) < 1e-14: return None
        dA = -(g.real * gt.imag - g.imag * gt.real) / D; dT = -(ga.real * g.imag - ga.imag * g.real) / D; A += dA; T += dT
        if abs(dA) + abs(dT) < 1e-13: return (A, T) if abs(A) < 60 and abs(T) < 60 else None
    return None
S = [.004 + .004 * i for i in range(66)]; C = {}
for which in (2, 3):
    seeds = set()
    for A0 in [x * .1 for x in range(-20, 21)]:
        for T0 in [x * .25 for x in range(-20, 21)]:
            q = solve(S[0], A0, T0, which)
            if q: seeds.add((round(q[0], 6), round(q[1], 6)))
    print('u%d = 1 at s = %.3f: ' % (which, S[0]), sorted(seeds))
    for k, sd in enumerate(sorted(seeds)):
        P = []; q = sd
        for s in S:
            q = solve(s, *q, which) if q else None
            P.append(q)
        C[(which, k)] = P; print('  curve', which, k, ' '.join('s%.3f:%.4f,%.4f' % (s, *q) for s, q in list(zip(S, P))[::9] if q))
for fn in (sys.argv[1:] if __name__ == "__main__" else []):
    rows = [l.rstrip('\n').split('\t') for l in open(fn)]; n = 0
    for i, p in enumerate(rows):
        if p[0] in ('field', 'sub_box'): continue
        b = [float(F(v)) for v in p[5:11]]; hit = []
        for key, P in C.items():
            for s, q in zip(S, P):
                if q and b[0] - .002 <= s <= b[1] + .002 and b[2] - 1e-3 <= q[0] <= b[3] + 1e-3 and b[4] - 3e-3 <= q[1] <= b[5] + 3e-3: hit.append((key, round(s, 3), round(q[0], 4), round(q[1], 4))); break
        for key, s, A, T in hit:
            u = [(u2, u3) for u2, u3 in roots(s, A, T)]; c2, r2, c3, r3 = complex(float(F(p[11])), float(F(p[12]))), float(F(p[13])), complex(float(F(p[14])), float(F(p[15]))), float(F(p[16])); w = [q for q in u if abs(q[0] - c2) < r2 * 1.02 and abs(q[1] - c3) < r3 * 1.02]
            if any(abs((q[0] if key[0] == 2 else q[1]) - 1) < .03 for q in w): n += 1; n <= 40 and print('  HIT', fn.split('/')[-1], i, p[0], key, s, A, T, 'u', ['%.3f%+.3fi %.3f%+.3fi' % (q[0].real, q[0].imag, q[1].real, q[1].imag) for q in w])
    print(fn.split('/')[-1], 'rows', len(rows), 'with a pole', n)
