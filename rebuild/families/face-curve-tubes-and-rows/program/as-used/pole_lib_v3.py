#!/usr/bin/env python3
"""tubes pole_lib_v3.py: the second chart with SIX unknowns X0 .. X5 = a2, t = 1/d25, ph = d35/d25, u = d12, v = d13, ps = d23/d25 (a3 eliminated: a3 = -P / (r3 c)); parameters rho2, rho3, s; polynomial rows
  c = 1 - i s^3, E = 1 + i s^3, P = E + r2 a c, D = r3^2 c^2, A = a^2
  R0  (A + r2) P^2 + r3 D A                                   (1 + r2/a2^2 + r3/a3^2 = 0, times A P^2)
  R1  ph^3 (A + r2) - (t^3 A + r2)
  R2  u^2 (A - 1)(1 - t^2 A) - A
  R3  v^2 (P^2 - D)(D ph^2 - t^2 P^2) - P^2 D ph^2
  R4  ps^2 (P^2 - A D)(A D ph^2 - P^2) - A P^2 D ph^2
  R5  ps^3 (A^2 D^2 ph^2 - P^4) - t (D^2 ph^2 (v^3 - u^3) + t^2 (A^2 D^2 ph^2 u^3 - P^4 v^3))
body() = these rows on v0 .. v2 = r2, r3, s;  sca(rc, ra, rb) = body with r3 = rc(r2) + x ra(r2), s = 1 - y rb(r2) on v0 .. v2 = r2, x, y.   points and float certificates only"""
import sys, math
import numpy as np
AM = '.'
for q in ('/engine/py/lib', '/engine/py', '/certificates/py'): sys.path.insert(0, AM + q)
import hotm_exact_v1 as HX, a2f_progeng_v1 as PE  # noqa: E402,E401
ONE = HX.ONE


def curve(g):
    be = ((1 + g ** 6) / (1 + g ** 3)) ** (1 / 3.); r3 = be * be / (1 + g ** 6); return g ** 4 * r3, r3, be


def g_of(r2):
    lo, hi = .3, .995
    for _ in range(80):
        m = (lo + hi) / 2; lo, hi = (m, hi) if curve(m)[0] < r2 else (lo, m)
    return (lo + hi) / 2


pol = lambda c, x: sum(n / 2.0 ** e * x ** i for i, (n, e) in enumerate(c))  # noqa: E731


def fit(f, a, b, deg=4, bits=24):
    x = np.linspace(a, b, 40); y = np.array([f(t) for t in x]); m = (a + b) / 2; q = np.polynomial.polynomial.polyfit(x - m, y, deg)
    c = [[int(round(sum(q[j] * math.comb(j, i) * (-m) ** (j - i) for j in range(i, deg + 1)) * 2 ** bits)), bits] for i in range(deg + 1)]; return c, max(abs(pol(c, t) - v) / abs(v) for t, v in zip(x, y))


def rows(I, r2, r3, s, X):
    """append the rows to the instruction list; X = registers of the six unknowns"""
    def ad(*t): I.append(tuple(t)); return len(I) - 1
    A_ = lambda a, b: ad('a', a, b); S = lambda a, b: ad('s', a, b); M = lambda a, b: ad('m', a, b)  # noqa: E731
    a, t, ph, u, v, ps = X; one = ad('c', 1, 0); is3 = ad('k', M(M(s, s), s), 0, 1); c, E = S(one, is3), A_(one, is3)
    P = A_(E, M(M(r2, a), c)); P2 = M(P, P); rc_ = M(r3, c); D = M(rc_, rc_); A = M(a, a); t2 = M(t, t); t3 = M(t2, t); q2 = M(ph, ph); q3 = M(q2, ph); Ar = A_(A, r2)
    R0 = A_(M(Ar, P2), M(r3, M(D, A)))
    R1 = S(M(q3, Ar), A_(M(t3, A), r2))
    R2 = S(M(M(u, u), M(S(A, one), S(one, M(t2, A)))), A)
    Dq = M(D, q2); PD = M(P2, Dq)
    R3 = S(M(M(v, v), M(S(P2, D), S(Dq, M(t2, P2)))), PD)
    AD = M(A, D); R4 = S(M(M(ps, ps), M(S(P2, AD), S(M(A, Dq), P2))), M(A, PD))
    D2q = M(D, Dq); K = M(M(A, A), D2q); P4 = M(P2, P2); u3, v3, p3 = M(M(u, u), u), M(M(v, v), v), M(M(ps, ps), ps)
    R5 = S(M(p3, S(K, P4)), M(t, A_(M(D2q, S(v3, u3)), M(t2, S(M(K, u3), M(P4, v3))))))
    return [R0, R1, R2, R3, R4, R5]


def body():
    I = [('v', i) for i in range(9)]; return I, rows(I, 0, 1, 2, [3, 4, 5, 6, 7, 8])


def horn(I, c, x):
    """Horner, as FCPL.horn: registers appended, returns the register of the value"""
    I.append(('c', 0, 0)); r = len(I) - 1
    for n, e in reversed(c):
        I.append(('d', n, 0, e)); I.append(('m', r, x)); I.append(('a', len(I) - 1, len(I) - 2)); r = len(I) - 1
    return r


def sca(rc, ra, rb):
    I = [('v', i) for i in range(9)]; a = horn(I, rc, 0); b = horn(I, ra, 0); d = horn(I, rb, 0)
    I.append(('m', 1, b)); I.append(('a', a, len(I) - 1)); r3 = len(I) - 1; I.append(('c', 1, 0)); o = len(I) - 1; I.append(('m', 2, d)); I.append(('s', o, len(I) - 1)); s = len(I) - 1
    return I, rows(I, 0, r3, s, [3, 4, 5, 6, 7, 8])


def engine(I, out, nu=6): return PE.ProgEngine(dict(ins=[['c', x[1] / 2.0 ** x[3], x[2] / 2.0 ** x[3]] if x[0] == 'd' else list(x) for x in I], out=out), 3, nu)


def newton(eng, X, pv, it=40):
    X = np.array(X, dtype=complex)
    for _ in range(it):
        F, J = eng.point(list(pv) + list(X))
        try: d = np.linalg.solve(np.array(J, dtype=complex), -np.array(F, dtype=complex))
        except np.linalg.LinAlgError: return X, False
        X = X + d
        if not np.all(np.isfinite(X)) or np.abs(X).max() > 1e3: return X, False
        if np.abs(d).max() < 1e-13 * max(1, np.abs(X).max()): return X, True
    return X, False


def start(g, sv, sw):
    """the solution on the curve: a2 = -i be / g, t = 0, ph = -g^2, d12 > 0, d13 of sign sv, d23 / d25 of sign sw (ps = sw w^2 / (1 - w^2))"""
    r2, r3, be = curve(g); al = be / g; w = g
    return np.array([-1j * al, 0, -g * g, math.sqrt(al * al / (1 + al * al)), sv * math.sqrt(w * w * al * al / (1 + w * w * al * al)), sw * w * w / (1 - w * w)], dtype=complex)


def box_pc_h(box):
    pcI = [int(round((lo + hi) / 2 * ONE)) for lo, hi in box]; hI = [int(math.ceil(max(hi * ONE - c, c - lo * ONE))) for (lo, hi), c in zip(box, pcI)]; return pcI, hI, [v / ONE for v in pcI], [v / ONE for v in hI]


def cert(eng, box, X, cfg=(7, 5, 10, 6)):
    cd, yd, gR, gM = cfg; pcI, hI, pcf, hf = box_pc_h(box); _, Xs = eng.centre_series(list(X), pcf, hf, cd); _, Ys = eng.y_series(Xs, pcf, hf, yd); ok, ratio, rf, _, _ = eng.check(Xs, Ys, pcf, hf, gR, gM); return bool(ok), float(ratio), rf, Xs, Ys


def slopes(r2v, sv, sw):
    """|dt / drho3|, |dt / d(1 - s)| on the curve at rho2 = r2v"""
    I, out = body(); eng = engine(I, out); g = g_of(r2v); p = np.array([r2v, curve(g)[1], 1.]); X, o = newton(eng, start(g, sv, sw), p); assert o; d = []
    for k in (1, 2):
        q = p.copy(); q[k] += 1e-7 * (1 if k == 1 else -1); Y, o = newton(eng, X, q); d.append(abs(Y[1] - X[1]) / 1e-7)
    return d
