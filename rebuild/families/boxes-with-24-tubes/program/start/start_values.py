#!/usr/bin/env python3
"""start_values.py TAU M2 SIG OUT.json: 24 approximate solutions at the centre of a box, twelve beside each of two roots of the smaller system.

1. refs/seeds_ref_PM_v1.json lists 108 solutions for each root at one reference point.  The twelve of them with x / u2 nearest to 1 and y / u3 nearest to -1 are followed to the
   point (TAU, M2, t), t = max(SIG^2, 0.12), by a tangent step and Newton's method with an adaptive step.  The path makes a detour through complex t, because on the real line some
   solutions run to infinity.  The letters are (u2, u3, x, y, c12, c13, c23); where c23 is large, C = tau^2 c23 and beta = (u2^2 y^2 - u3^2 x^2) / tau^4 are taken instead (chart B).
2. They are written in the letters of the equations trees/NAs.. and trees/NBs.. (the form with the smaller numbers is kept) and brought from sqrt(t) to SIG in 24 steps."""
import json
import math
import os
import sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from steps import Program, largest, power, quotient, solve, times, wave  # noqa: E402

D2, D3 = 1, -1
BUMP = 0.04


class D:
    """a number with its derivatives"""
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v = v
        self.g = g

    def _c(self, o):
        return o if isinstance(o, D) else D(o, [0] * len(self.g))

    def __add__(self, o):
        o = self._c(o)
        return D(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, [-a for a in self.g])

    def __sub__(self, o):
        o = self._c(o)
        return D(self.v - o.v, [a - b for a, b in zip(self.g, o.g)])

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return D(self.v * o.v, [a * o.v + self.v * b for a, b in zip(self.g, o.g)])
    __rmul__ = __mul__


def rows(w, p, m2, t, ch):
    """the equations in chart L (p = tau^3, seven unknowns) or B (p = tau, eight)"""
    if ch == "B":
        tau = p
        e = tau * tau * tau
    else:
        e = p
    e2 = e * e
    e3 = e2 * e
    m3 = 1 - e - m2
    t3 = t * t * t
    u2, u3 = w[0], w[1]
    u2s, u3s = u2 * u2, u3 * u3
    G1 = (t3 + 1j) + m2 * (t3 + D2 * 1j) * u2 + m3 * (t3 + D3 * 1j) * u3
    G2 = e3 * u2s * u3s + m2 * u3s + m3 * u2s
    x, y, c12, c13 = w[2], w[3], w[4], w[5]
    xs, ys = x * x, y * y
    A = u3s - u2s
    r12 = c12 * c12 * (e2 * u2s - 1) * (xs - u2s) - u2s * xs
    r13 = c13 * c13 * (e2 * u3s - 1) * (ys - u3s) - u3s * ys
    G = u2s * u3s + m2 * xs * x * u3s + m3 * ys * y * u2s
    P1 = u3s * (e3 * u2s + m2)
    q2 = e2 * u2s * u2s - xs
    q3 = e2 * u3s * u3s - ys
    q23 = u2s * u2s * ys - u3s * u3s * xs
    Kc = c12 * c12 * c12 * P1 * q2 * ys + m3 * c13 * c13 * c13 * u2s * xs * q3
    if ch == "L":
        c23 = w[6]
        r23 = c23 * c23 * A * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
        Kr = Kc + e2 * m3 * c23 * c23 * c23 * u2s * q23
        return [G1, G2, r12, r13, r23, G, Kr]
    C, be = w[6], w[7]
    tau2 = tau * tau
    tau4 = tau2 * tau2
    Bd = u2s * ys - u3s * xs - tau4 * be
    r23 = C * C * A * be - u2s * u3s * xs * ys
    Kr = Kc + m3 * C * C * C * u2s * q23
    return [G1, G2, r12, r13, Bd, r23, G, Kr]


def derivatives(w, p, m2, t, ch):
    """the equations at w, their derivatives by the unknowns and by the parameters (p, m2, t)"""
    n = len(w)
    x = [D(complex(v), [1.0 if j == i else 0.0 for j in range(n + 3)]) for i, v in enumerate(list(w) + [p, m2, t])]
    f = rows(x[:n], x[n], x[n + 1], x[n + 2], ch)
    return [complex(r.v) for r in f], [[complex(v) for v in r.g[:n]] for r in f], [[complex(v) for v in r.g[n:]] for r in f]


def step(w, p, m2, t, ch):
    """one step of Newton's method: the new place and the change"""
    f, J, _ = derivatives(w, p, m2, t, ch)
    d = solve(J, [-v for v in f])
    return [a + b for a, b in zip(w, d)], d


def finite(w):
    return all(math.isfinite(v.real) and math.isfinite(v.imag) for v in w)


def letters(P, ch):
    return (P[0] if ch == 'B' else power(P[0], 3)), P[1], P[2]


def corrector(w, P, ch, its=8):
    p = letters(P, ch)
    for _ in range(its):
        w, d = step(w, *p, ch)
        if not finite(w):
            return None, False
        if largest(d) < 1e-13 * max(1.0, largest(w)):
            return w, True
    return w, False


def at(P0, P1, s):
    if s >= 1.0:
        return tuple(P1)
    P = [P0[i] + s * (P1[i] - P0[i]) for i in range(3)]
    return P[0], P[1], complex(P[2], BUMP * wave(math.pi * s)[1])


def follow(w, ch, P0, P1):
    """the solution w at P0 followed to P1"""
    s, ds = 0.0, 0.125
    w, ok = corrector(w, P0, ch, its=12)
    if not ok:
        return None
    while s < 1.0 - 1e-15:
        h = min(ds, 1.0 - s)
        _, J, Jp = derivatives(w, *letters(at(P0, P1, s), ch), ch)
        tau, dtau = P0[0] + s * (P1[0] - P0[0]), P1[0] - P0[0]
        v = solve(J, times(Jp, [complex(dtau if ch == 'B' else 3 * tau * tau * dtau), complex(P1[1] - P0[1]), complex(P1[2] - P0[2], BUMP * math.pi * wave(math.pi * s)[0])]))
        wp = [a + h * -b for a, b in zip(w, v)]
        wc, ok = corrector(wp, at(P0, P1, s + h), ch)
        if ok and largest([a - b for a, b in zip(wc, wp)]) < 0.05 * max(1.0, largest(wc)):
            s, w = s + h, wc
            ds = min(2 * h, 0.25)
        else:
            ds = h / 2
            if ds < 1e-6:
                return None
    return w


def near_roots(tau, m2, t):
    """the two roots (u2, u3) of the smaller system"""
    m1 = power(tau, 3)
    m3 = 1 - m1 - m2
    zz2, zz3 = [(t ** 3 + d * 1j) / (t ** 3 + 1j) for d in (D2, D3)]
    k, a1 = -1.0 / (m3 * zz3), m2 * zz2
    c = [m1 * k * k * a1 * a1 * m1 ** 2, 2 * m1 ** 3 * k * k * a1, m1 ** 3 * k * k + m2 * k * k * a1 * a1 + m3, 2 * m2 * k * k * a1, m2 * k * k]
    c[0] = m1 ** 3 * k * k * a1 * a1
    q = m3 ** 1.5 / math.sqrt(m2)
    out = []
    for z in (-1 / (m2 * zz2 + 1j * zz3 * q), -1 / (m2 * zz2 - 1j * zz3 * q)):
        for _ in range(60):
            f, g = 0j, 0j
            for a in c:
                f, g = f * z + a, g * z + f
            z -= f / g
        out.append((z, k * (1 + a1 * z)))
    return out


def beside_root(L, P0, P1):
    """the twelve solutions of one root at P1, from the list L at P0"""
    items = []
    for z in L:
        z = [complex(a, b) for a, b in z]
        if abs(z[6]) > 0.3 * P0[0] ** -2.0:
            items.append(('B', z[:6] + [z[6] * power(P0[0], 2), (z[0] ** 2 * z[3] ** 2 - z[1] ** 2 * z[2] ** 2) / power(P0[0], 4)]))
        else:
            items.append(('L', z))
    chosen = sorted((max(abs(z[2] / z[0] - D2), abs(z[3] / z[1] - D3)), i) for i, (_, z) in enumerate(items))[:12]
    out = []
    for i in sorted(i for _, i in chosen):
        ch, z = items[i]
        w = follow(z, ch, P0, P1)
        if w is None:
            sys.exit('a solution was lost on the way')
        p = letters(P1, ch)
        for _ in range(40):
            w, d = step(w, *p, ch)
            if not finite(w) or largest(d) < 1e-15 * max(1.0, largest(w)):
                break
        if not max(abs(v) for v in rows(w, *p, ch)) < 1e-7:
            sys.exit('a start value is not good enough')
        out.append(w[:6] + [quotient(w[6], power(P1[0], 2))] if ch == 'B' else w)
    return out


def main():
    tau, m2, sig = [float(Fr(x)) for x in sys.argv[1:4]]
    t = max(sig * sig, 0.12)
    sig1 = math.sqrt(t)
    with open(HERE + '/refs/seeds_ref_PM_v1.json') as f:
        ref = json.load(f)
    F = {}
    for kind in ('NAs', 'NBs'):
        with open('%s/trees/%s_Ns_PM_trees_v1.json' % (HERE, kind)) as f:
            F[kind] = Program(json.load(f)['F'])
    out, near = dict(tau=tau, m2=m2, sig=sig, roots={}, seeds=[]), near_roots(tau, m2, t)
    for r in ('1', '2'):
        Z = beside_root([c['z'] for c in ref['roots']['N' + r]['L']], (ref['tau'], ref['m2'], ref['t']), (tau, m2, t))
        # do they belong to one root, another one for each r, and are they twelve?
        i = min(range(len(near)), key=lambda j: largest([Z[0][0] - near[j][0], Z[0][1] - near[j][1]]))
        u = near.pop(i)
        if max(largest([z[0] - u[0], z[1] - u[1]]) for z in Z) > 1e-8 * max(1.0, largest(u)):
            sys.exit('the start values do not lie beside root ' + r)
        if min(max(abs(a - b) / max(1.0, abs(a), abs(b)) for a, b in zip(Z[i], Z[j])) for i in range(12) for j in range(i)) < 1e-6:
            sys.exit('two start values are the same')
        for k, (u2, u3, x, y, c12, c13, c23) in enumerate(Z):
            T, P, best = power(sig1, 6), power(sig1, 3), None
            for kind in ('NAs', 'NBs'):
                if kind == 'NAs':
                    q = [u2, u3, (D2 * x / u2 - 1) / T, (D3 * y / u3 - 1) / T, P * c12, P * c13, P * c23]
                else:
                    q = [u2, u3, (D2 * x / u2 - 1) / T, (D3 * y / u3 - D2 * x / u2) / (power(tau, 4) * T), P * c12, P * c13, P * power(tau, 2) * c23]
                q = F[kind].newton(q, (tau, m2, sig1), 30)
                if q is not None and (best is None or largest(q) < largest(best[1])):
                    best = kind, q
            if best is None:
                sys.exit('no start value for solution %d' % k)
            kind, q = best
            if sig < sig1 - 1e-15:
                for j in range(1, 25):
                    q = F[kind].newton(q, (tau, m2, sig if j == 24 else j * ((sig - sig1) / 24) + sig1), 12)
                    if q is None:
                        sys.exit('solution %d was lost on the way' % k)
            out['seeds'].append(dict(fam=kind, cls=k, root=int(r), z=[[v.real, v.imag] for v in q], res=F[kind].error(q, (tau, m2, sig))))
            if r not in out['roots']:
                out['roots'][r] = dict(U2=[q[0].real, q[0].imag])
    with open(sys.argv[4], 'w') as f:
        json.dump(out, f)


if __name__ == '__main__':
    main()
