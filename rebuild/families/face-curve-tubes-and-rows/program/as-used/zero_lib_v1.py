#!/usr/bin/env python3
"""tubes zero_lib_v1.py: the THIRD chart, next to the two curves where four solutions have d35 = d13 = d23 = 0: unknowns X0 .. X5 = a = a2, e = d25, b = d35, al = d13 / d35, be = d23 / d35, u = d12 (a3 eliminated); parameters rho2, rho3, s; polynomial rows
  c = 1 - i s^3, E = 1 + i s^3, P = E + r2 a c, D = r3^2 c^2, A = a^2
  R0  (A + r2) P^2 + r3 D A
  R1  b^3 (A + r2) - (r2 e^3 + A)
  R2  u^2 (A - 1)(e^2 - A) - A e^2
  R3  al^2 (P^2 - D)(D b^2 - P^2) - P^2 D
  R4  be^2 (P^2 - A D)(A D b^2 - P^2 e^2) - A P^2 D e^2
  R5  b (be^3 (A^2 D^2 b^2 - P^4 e^2) + al^3 e^2 (P^4 - D^2 b^2)) + D^2 u^3 (e^2 - A^2)
body() = these rows on v0 .. v2 = r2, r3, s; sca(rc, ra, rb) -> (instructions, outputs, prefix length): mirror of FCPO.ScaV1.sca with this body"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, './tubes/pkt/py')
import pk_prog_v2 as PP  # noqa: E402
from pole_lib_v3 import pol, engine, ONE, fit, HX, PE  # noqa: E402,F401


def rows(I, r2, r3, s, X):
    def ad(*t): I.append(tuple(t)); return len(I) - 1
    A_ = lambda a, b: ad('a', a, b); S = lambda a, b: ad('s', a, b); M = lambda a, b: ad('m', a, b)  # noqa: E731
    a, e, b, al, be, u = X; one = ad('c', 1, 0); is3 = ad('k', M(M(s, s), s), 0, 1); c, E = S(one, is3), A_(one, is3)
    P = A_(E, M(M(r2, a), c)); P2 = M(P, P); rc_ = M(r3, c); D = M(rc_, rc_); A = M(a, a); e2 = M(e, e); e3 = M(e2, e); b2 = M(b, b); b3 = M(b2, b); Ar = A_(A, r2)
    R0 = A_(M(Ar, P2), M(r3, M(D, A)))
    R1 = S(M(b3, Ar), A_(M(r2, e3), A)); Ae = M(A, e2); u2 = M(u, u)
    R2 = S(M(u2, M(S(A, one), S(e2, A))), Ae); Db = M(D, b2); al2 = M(al, al); PD = M(P2, D)
    R3 = S(M(al2, M(S(P2, D), S(Db, P2))), PD); be2 = M(be, be); Pe = M(P2, e2)
    R4 = S(M(be2, M(S(P2, M(A, D)), S(M(A, Db), Pe))), M(M(A, PD), e2)); A2 = M(A, A); D2 = M(D, D); D2b = M(D, Db); P4 = M(P2, P2)
    R5 = A_(M(b, A_(M(M(be2, be), S(M(A2, D2b), M(P2, Pe))), M(M(al2, al), M(e2, S(P4, D2b))))), M(D2, M(M(u2, u), S(e2, A2))))
    return [R0, R1, R2, R3, R4, R5]


def body():
    I = [('v', i) for i in range(9)]; return I, rows(I, 0, 1, 2, [3, 4, 5, 6, 7, 8])


def sca(rc, ra, rb):
    c3 = lambda c: [(int(x[0]), 0, int(x[1])) for x in c]  # noqa: E731
    P, a = PP.horn(c3(rc), [('v', 0), ('v', 1), ('v', 2)]); P, b = PP.horn(c3(ra), P); P, c = PP.horn(c3(rb), P); n = len(P)
    P = P + [('m', 1, b), ('a', a, n), ('c', 1, 0), ('m', 2, c), ('s', n + 2, n + 3), ('c', 0, 0)]; n0 = len(P); I, out = body(); q = []
    for t in I:
        o = t[0]
        if o == 'v': q.append({1: ('a', n + 1, n + 5), 2: ('a', n + 4, n + 5)}.get(t[1], ('v', t[1])))
        elif o in 'cd': q.append(tuple(t))
        elif o in 'asm': q.append((o, t[1] + n0, t[2] + n0))
        else: q.append((o, t[1] + n0) + tuple(t[2:]))
    return P + q, [x + n0 for x in out], n0


def run(I, out, args):
    v = []
    for t in I:
        o = t[0]
        v.append(args[t[1]] if o == 'v' else complex(t[1], t[2]) if o == 'c' else complex(t[1], t[2]) / 2 ** t[3] if o == 'd' else v[t[1]] + v[t[2]] if o == 'a' else v[t[1]] - v[t[2]] if o == 's' else v[t[1]] * v[t[2]] if o == 'm' else complex(t[2], t[3]) * v[t[1]])
    return [v[k] for k in out]


def direct(q, x):
    """the rows as formulas"""
    r2, r3, s = q; a, e, b, al, be, u = x; c = 1 - 1j * s ** 3; P = 1 + 1j * s ** 3 + r2 * a * c; D = r3 ** 2 * c * c; A = a * a
    return [(A + r2) * P ** 2 + r3 * D * A, b ** 3 * (A + r2) - (r2 * e ** 3 + A), u * u * (A - 1) * (e * e - A) - A * e * e, al ** 2 * (P * P - D) * (D * b * b - P * P) - P * P * D, be ** 2 * (P * P - A * D) * (A * D * b * b - P * P * e * e) - A * P * P * D * e * e,
            b * (be ** 3 * (A * A * D * D * b * b - P ** 4 * e * e) + al ** 3 * e * e * (P ** 4 - D * D * b * b)) + D * D * u ** 3 * (e * e - A * A)]


if __name__ == '__main__':
    import random
    r = random.Random(1); rc, ra, rb = [[[r.randrange(-2 ** 22, 2 ** 22), 24] for _ in range(5)] for _ in range(3)]; I, out, n0 = sca(rc, ra, rb); B, bo = body(); w = 0
    for _ in range(5):
        a = [r.uniform(.1, .9) for _ in range(3)] + [complex(r.gauss(0, 1), r.gauss(0, 1)) for _ in range(6)]; t = [a[0], pol(rc, a[0]) + a[1] * pol(ra, a[0]), 1 - a[2] * pol(rb, a[0])] + a[3:]
        x, y, z = run(I, out, a), run(B, bo, t), direct(t[:3], t[3:]); w = max(w, max(abs(p - q) / (1 + abs(q)) for p, q in zip(x, y)), max(abs(p - q) / (1 + abs(q)) for p, q in zip(z, y)))
        # against the rows of the second chart: t = 1/e, ph = b/e, v = al b, ps = be b / e, times powers of e
        import pole_lib_v3 as L3
        J, jo = L3.body(); a_, e, b, al, be, u = t[3:]; m = run(J, jo, t[:3] + [a_, 1 / e, b / e, u, al * b, be * b / e]); k = [1, e ** 3, e ** 2, e ** 2 / b ** 2, e ** 4 / b ** 2, e ** 5 / b ** 2]; w = max(w, max(abs(p * f - q) / (1 + abs(q)) for p, f, q in zip(m, k, y)))
    print('instructions', len(B), 'scaled', len(I), 'prefix', n0, 'outputs', bo, 'largest relative difference %.1e' % w)
