"""All solutions at one point (s, A, Tau), with 200 digits, rounded to double numbers.

The masses are m1 = s^2, m2 = (1 - m1)(1 + h)/2, m3 = (1 - m1)(1 - h)/2 with h = A m1, and T = 1 - Tau m1. Four pairs (u2, u3) solve a
quartic equation. Over each of them (x, y) lies on the curve y^3 = Y(x) and is a zero of a polynomial f in x, y, m1, m2, m3, u2, u3
(data/polynomial.txt.xz, 81,203 terms). With f = a + b y + c y^2 modulo y^3 = Y the norm a^3 + b^3 Y + c^3 Y^2 - 3 a b c Y has degree 120 in x;
its zeros come from FLINT, y follows from a, b, c, and the signs of three square roots c12, c13, c23 are those for which a last equation
holds."""
import lzma
import os

import flint
from flint import acb, acb_poly

BITS = 700
NAMES = ['x', 'y', 'm1', 'm2', 'm3', 'u2', 'u3']
POLYNOMIAL = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'polynomial.txt.xz')
_TERMS = []


def terms():
    """the polynomial as a list of (coefficient, seven exponents)"""
    if not _TERMS:
        text = lzma.open(POLYNOMIAL, 'rt').read().replace('\n', '').replace(' ', '')
        known = {}                                      # each factor is read once: (place, exponent) or (None, number)
        for t in text.replace('-', '+-').split('+'):
            if t:
                coef, ex = -1 if t[0] == '-' else 1, [0] * 7
                for p in t.lstrip('-').split('*'):
                    if p not in known:
                        v, _, e = p.partition('^')
                        known[p] = (None, int(p)) if p[0].isdigit() else (NAMES.index(v), int(e or 1))
                    k, e = known[p]
                    if k is None:
                        coef *= e
                    else:
                        ex[k] += e
                _TERMS.append((coef, ex))
    return _TERMS


def zeros(p):
    """all zeros of a polynomial, its coefficients taken as exact"""
    return [r.mid() for r in acb_poly([c.mid() for c in p]).roots(tol=1e-60, maxprec=8 * BITS)]


def curve(m, u):
    """a, b, c and Y as polynomials in x"""
    (m1, m2, m3), (u2, u3), f = m, u, terms()
    tab = []
    for k, v in zip(range(2, 7), (m1, m2, m3, u2, u3)):
        tab.append([acb(1)])
        for _ in range(max(e[k] for _, e in f)):
            tab[-1].append(tab[-1][-1] * v)
    t0, t1, t2, t3, t4 = tab
    coef = {}
    for c, (i, j, e0, e1, e2, e3, e4) in f:
        coef[i, j] = coef.get((i, j), 0) + c * t0[e0] * t1[e1] * t2[e2] * t3[e3] * t4[e4]
    rows = {}
    for (i, j), v in coef.items():
        rows.setdefault(j, [acb(0)] * (max(i for i, _ in coef) + 1))[i] = v
    Y = acb_poly([-m1 * u3 ** 2 / m3, 0, 0, -m2 * u3 ** 2 / (m3 * u2 ** 2)])
    abc = [acb_poly(), acb_poly(), acb_poly()]
    for j, px in rows.items():
        abc[j % 3] += acb_poly(px) * Y ** (j // 3)
    return (*abc, Y)


def signs(x, y, m, u):
    """c12, c13, c23 with the signs that solve the last equation best"""
    (m1, m2, m3), U2, U3 = m, u[0] ** 2, u[1] ** 2
    c0 = ((U2 * x ** 2 / ((U2 - 1) * (x ** 2 - U2))).sqrt(), (U3 * y ** 2 / ((U3 - 1) * (y ** 2 - U3))).sqrt(),
          (U2 * U3 * x ** 2 * y ** 2 / ((U3 - U2) * (U2 * y ** 2 - U3 * x ** 2))).sqrt())
    rel = []
    for s in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)):
        c12, c13, c23 = c = tuple(a * b for a, b in zip(s, c0))
        t = (c12 ** 3 * U3 * y ** 2 * (m1 * U2 + m2) * (U2 ** 2 - x ** 2), c13 ** 3 * m3 * U2 * x ** 2 * (U3 ** 2 - y ** 2),
             c23 ** 3 * m3 * U2 * (U2 ** 2 * y ** 2 - U3 ** 2 * x ** 2))
        rel.append((float((abs(sum(t)) / sum(abs(v) for v in t)).mid()), c))
    return min(rel, key=lambda r: r[0])[1]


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
    flint.ctx.prec = BITS
    m1 = s * s
    T = 1 - Tau * m1
    t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
    e, h, t, i = acb(m1), acb(A * m1), acb(t), acb(0, 1)
    m = m1, m2, m3 = e, (1 - e) * (1 + h) / 2, (1 - e) * (1 - h) / 2
    z = (t ** 3 - i) / (t ** 3 + i)
    quartic = [m1 ** 2 * m2, 2 * m1 * m2 ** 2, m1 ** 3 + m2 ** 3 + m3 ** 3 * z ** 2, 2 * m1 ** 2 * m2, m1 * m2 ** 2]
    u2 = sorted(zeros(quartic), key=lambda v: float(abs(v).mid()))[root]
    u = u2, -(m1 + m2 * u2) / (m3 * z)
    a, b, c, Y = curve(m, u)
    out = []
    for x in zeros(a ** 3 + b ** 3 * Y + c ** 3 * Y ** 2 - 3 * a * b * c * Y):
        av, bv, cv, Yv = a(x), b(x), c(x), Y(x)
        y = (Yv * cv ** 2 - av * bv) / (bv ** 2 - av * cv)
        X, V, c12, c13, c23 = (complex(v.mid()) for v in (x, y) + signs(x, y, m, u))
        out.append((X, V, quotient(c12, X), quotient(c13, V), quotient(c23, product(X, V))))
    return complex(u[0].mid()), complex(u[1].mid()), out
