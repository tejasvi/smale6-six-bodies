"""All solutions at one point (s, A, Tau), with 200 digits, rounded to double numbers.

The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2, m3 = (1 - m1)(1 - h)/2 with h = A m1, and T = 1 - Tau m1. Four pairs (u2, u3) solve a
quartic equation. Over each of them (x, y) lies on the curve y^3 = Y(x) and is a zero of a polynomial f in x, y, m1, m2, m3, u2, u3
(data/polynomial.txt.xz, 81,203 terms). With f = a + b y + c y^2 modulo y^3 = Y the norm a^3 + b^3 Y + c^3 Y^2 - 3 a b c Y has degree 120 in x;
its zeros come from FLINT, y follows from a, b, c, and the signs of three square roots c12, c13, c23 are those for which a last equation
holds."""
import lzma
import os
import re

import flint
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ['x', 'y', 'm1', 'm2', 'm3', 'u2', 'u3']
_POLY = []


def polynomial():
    if not _POLY:
        text = lzma.open(os.path.join(HERE, '..', 'data', 'polynomial.txt.xz'), 'rt').read().replace('\n', '').replace(' ', '')
        for t in re.findall(r'[+-]?[^+-]+', text):
            coef, ex = -1 if t.startswith('-') else 1, [0] * 7
            for p in t.lstrip('+-').split('*'):
                if p[0].isdigit():
                    coef *= int(p)
                else:
                    v, _, e = p.partition('^')
                    ex[NAMES.index(v)] += int(e or 1)
            _POLY.append((coef, ex))
    return _POLY


def mul(p, q):
    r = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a != 0:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def add(p, q):
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]


def powers(v, n):
    out = [mp.mpc(1)]
    for _ in range(n):
        out.append(out[-1] * v)
    return out


def norm(m, u):
    """a, b, c, Y and the norm, coefficients from low to high in x"""
    (m1, m2, m3), (u2, u3), f = m, u, polynomial()
    tab = [powers(v, max(e[k] for _, e in f)) for k, v in zip(range(2, 7), (m1, m2, m3, u2, u3))]
    coef = {}
    for c, e in f:
        key = (e[0], e[1])
        coef[key] = coef.get(key, 0) + c * tab[0][e[2]] * tab[1][e[3]] * tab[2][e[4]] * tab[3][e[5]] * tab[4][e[6]]
    rows = {}
    for (i, j), v in coef.items():
        rows.setdefault(j, [mp.mpc(0)] * (max(i for i, _ in coef) + 1))[i] += v
    Y = [-m1 * u3 ** 2 / m3, mp.mpc(0), mp.mpc(0), -m2 * u3 ** 2 / (m3 * u2 ** 2)]
    abc = [[mp.mpc(0)], [mp.mpc(0)], [mp.mpc(0)]]
    for j, px in rows.items():
        for _ in range(j // 3):
            px = mul(px, Y)
        abc[j % 3] = add(abc[j % 3], px)
    a, b, c = abc
    N = add(add(mul(mul(a, a), a), mul(mul(mul(b, b), b), Y)), add(mul(mul(mul(c, c), c), mul(Y, Y)), [-3 * v for v in mul(mul(mul(a, b), c), Y)]))
    while abs(N[-1]) == 0:
        N.pop()
    return a, b, c, Y, N


def zeros(N):
    digits, prec = mp.mp.dps, int(mp.mp.prec)
    flint.ctx.prec = prec
    P = flint.acb_poly([flint.acb(mp.nstr(mp.re(v), digits), mp.nstr(mp.im(v), digits)) for v in N])
    return [mp.mpc(mp.mpf(r.real.mid().str(digits, radius=False)), mp.mpf(r.imag.mid().str(digits, radius=False)))
            for r in P.roots(tol=mp.mpf(10) ** (-digits // 4), maxprec=4 * prec)]


def signs(x, y, m, u):
    """c12, c13, c23 with the signs that solve the last equation best"""
    (m1, m2, m3), U2, U3 = m, u[0] ** 2, u[1] ** 2
    c0 = (mp.sqrt(U2 * x ** 2 / ((U2 - 1) * (x ** 2 - U2))), mp.sqrt(U3 * y ** 2 / ((U3 - 1) * (y ** 2 - U3))),
          mp.sqrt(U2 * U3 * x ** 2 * y ** 2 / ((U3 - U2) * (U2 * y ** 2 - U3 * x ** 2))))
    rel = []
    for s in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)):
        c12, c13, c23 = c = tuple(a * b for a, b in zip(s, c0))
        t = (c12 ** 3 * U3 * y ** 2 * (m1 * U2 + m2) * (U2 ** 2 - x ** 2), c13 ** 3 * m3 * U2 * x ** 2 * (U3 ** 2 - y ** 2),
             c23 ** 3 * m3 * U2 * (U2 ** 2 * y ** 2 - U3 ** 2 * x ** 2))
        rel.append((abs(sum(t)) / (sum(abs(v) for v in t) + mp.mpf(10) ** (-mp.mp.dps)), c))
    return min(rel, key=lambda r: r[0])[1]


def double(v):
    return complex(float(mp.nstr(mp.re(v), 50)), float(mp.nstr(mp.im(v), 50)))


def quotient(a, b):
    """a / b in plain steps, so that no library decides about the last digit"""
    if abs(b.real) >= abs(b.imag):
        r = b.imag / b.real
        d = b.real + b.imag * r
        return complex((a.real + a.imag * r) / d, (a.imag - a.real * r) / d)
    r = b.real / b.imag
    d = b.real * r + b.imag
    return complex((a.real * r + a.imag) / d, (a.imag * r - a.real) / d)


def product(a, b):
    return complex(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real)


def start_values(s, A, Tau, root):
    """u2, u3 and the list of (x, y, c12/x, c13/y, c23/(x y)) over the root with this index (ordered by |u2|)"""
    mp.mp.dps = 200
    m1 = s * s
    T = 1 - Tau * m1
    t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
    e, h, t = mp.mpf(m1), mp.mpf(A * m1), mp.mpf(t)
    m = m1, m2, m3 = e, (1 - e) * (1 + h) / 2, (1 - e) * (1 - h) / 2
    z = (t ** 3 - 1j) / (t ** 3 + 1j)
    quartic = [m1 * m2 ** 2, 2 * m1 ** 2 * m2, m1 ** 3 + m2 ** 3 + m3 ** 3 * z ** 2, 2 * m1 * m2 ** 2, m1 ** 2 * m2]
    u2 = sorted(mp.polyroots([mp.mpc(v) for v in quartic], maxsteps=500, extraprec=4 * mp.mp.prec), key=abs)[root]
    u = u2, -(m1 + m2 * u2) / (m3 * z)
    a, b, c, Y, N = norm(m, u)
    out = []
    for x in zeros(N):
        av, bv, cv, Yv = (mp.polyval(p[::-1], x) for p in (a, b, c, Y))
        y = (Yv * cv ** 2 - av * bv) / (bv ** 2 - av * cv)
        X, V, c12, c13, c23 = (double(v) for v in (x, y) + signs(x, y, m, u))
        out.append((X, V, quotient(c12, X), quotient(c13, V), quotient(c23, product(X, V))))
    return double(u[0]), double(u[1]), out
