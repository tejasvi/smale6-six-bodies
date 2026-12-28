"""The equations near a vanishing first mass, in the parameters nu, A, Tau:  m1 = nu^3 (nu = s^(2/3)), h = m1 A, T = 1 - m1 Tau,
m2 = (1 - m1)(1 + h) / 2, m3 = (1 - m1)(1 - h) / 2.

Two unknowns first: u2, u3 (the root); a tube of the root then gives two more parameters to the five unknowns X, Y, h12, h13, H of a
class of solutions.  Every row of a class is divided by its size at the centre, 2^-rexp, and every unknown is 2^cexp times what the tube holds."""
from fractions import Fraction

from engine import ONE


def power(e):
    return ONE << e if e >= 0 else ONE >> -e


def _base(b):
    """the masses and T +- i; the order of these lines fixes the order of the floating-point operations"""
    mul, add, sub = b.mul, b.add, b.sub
    nu, a, tau = b.pv(0), b.pv(1), b.pv(2)
    half, one = b.cst(ONE // 2, 0), b.one()
    m1 = mul(mul(nu, nu), nu)
    h = mul(m1, a)
    t = sub(one, mul(m1, tau))
    rest = sub(one, m1)
    m2 = mul(mul(rest, add(one, h)), half)
    m3 = mul(mul(rest, sub(one, h)), half)
    return nu, a, tau, one, m1, m2, m3, add(t, b.cst(0, ONE)), sub(t, b.cst(0, ONE))


def _w_terms():
    """W = (m2^3 (T + i)^2 + m3^3 (T - i)^2) / s^2 with m1 = s^2: exponents of s, A, Tau and coefficient, the highest first"""
    def times(p, q):
        r = {}
        for (a, x), (b, y) in ((u, v) for u in p.items() for v in q.items()):
            k = tuple(i + j for i, j in zip(a, b))
            c = r.get(k, (0, 0))
            r[k] = (c[0] + x[0] * y[0] - x[1] * y[1], c[1] + x[0] * y[1] + x[1] * y[0])
        return {k: c for k, c in r.items() if c != (0, 0)}

    def plus(p, q):
        r = dict(p)
        for k, y in q.items():
            c = r.get(k, (0, 0))
            r[k] = (c[0] + y[0], c[1] + y[1])
        return {k: c for k, c in r.items() if c != (0, 0)}

    c = lambda x, y=0: (Fraction(x), Fraction(y))
    rest = {(0, 0, 0): c(1), (2, 0, 0): c(-1)}
    total = {}
    for sign in (1, -1):
        m = times(times(rest, {(0, 0, 0): c(1), (2, 1, 0): c(sign)}), {(0, 0, 0): c(Fraction(1, 2))})
        t = {(0, 0, 0): c(1, sign), (2, 0, 1): c(-1)}
        total = plus(total, times(times(times(m, m), m), times(t, t)))
    assert all(k[0] >= 2 for k in total)
    return [((k[0] - 2, k[1], k[2]),) + total[k] for k in sorted(total, reverse=True)]


W_TERMS = _w_terms()


def root_rows(b):
    """the quartic for u2, divided by m1, and the linear equation for u3"""
    nu, a, tau, one, m1, m2, m3, tp, tm = _base(b)
    u2, u3 = b.fv(0), b.fv(1)
    mul, add = b.mul, b.add
    tp2 = mul(tp, tp)
    known = {}

    def pw(x, k, name):
        if (name, k) not in known:
            known[name, k] = x if k == 1 else mul(pw(x, k - 1, name), x)
        return known[name, k]

    w = None
    for (es, ea, et), re, im in W_TERMS:
        term = b.cst(int(re * ONE), int(im * ONE))
        for x, k, name in ((m1, es // 2, 'm'), (a, ea, 'a'), (tau, et, 't')):
            if k:
                term = mul(term, pw(x, k, name))
        w = term if w is None else add(w, term)
    m2s = mul(m2, m2)
    c0 = mul(mul(m1, m2), tp2)
    c1 = b.smul(2, mul(m2s, tp2))
    c2 = add(mul(mul(m1, m1), tp2), w)
    c3 = b.smul(2, c0)
    c4 = mul(m2s, tp2)
    u22 = mul(u2, u2)
    q = add(add(add(add(c0, mul(c1, u2)), mul(c2, u22)), mul(c3, mul(u22, u2))), mul(c4, mul(u22, u22)))
    return [q, add(add(mul(m1, tp), mul(mul(m2, tp), u2)), mul(mul(m3, tm), u3))]


def class_rows(rexp, cexp):
    def rows(b):
        nu, a_, tau, one, m1, m2, m3, tp, tm = _base(b)
        mul, add, sub = b.mul, b.add, b.sub
        u2, u3 = b.pv(3), b.pv(4)
        x, y, h12, h13, h = [mul(b.cst(power(e), 0), b.fv(j)) for j, e in enumerate(cexp)]
        a, c = mul(u2, u2), mul(u3, u3)
        a2, c2 = mul(a, a), mul(c, c)
        x2, y2 = mul(x, x), mul(y, y)
        x3, y3 = mul(x2, x), mul(y2, y)
        k12, k13, k = mul(mul(h12, h12), h12), mul(mul(h13, h13), h13), mul(mul(h, h), h)
        f1 = add(mul(c, add(a, mul(m2, x3))), mul(mul(m3, a), y3))
        nu2 = mul(nu, nu)
        qx, qy = mul(nu2, x2), mul(nu2, y2)
        f2 = sub(mul(mul(mul(h12, h12), sub(a, one)), sub(qx, a)), a)
        f3 = sub(mul(mul(mul(h13, h13), sub(c, one)), sub(qy, c)), c)
        f4 = sub(mul(mul(mul(h, h), sub(c, a)), sub(mul(a, y2), mul(c, x2))), mul(a, c))
        f5 = sub(sub(mul(mul(k12, x), sub(a2, qx)), mul(mul(k13, y), sub(c2, qy))), mul(mul(mul(k, x), y), sub(mul(a2, y2), mul(c2, x2))))
        return [mul(b.cst(power(e), 0), f) for e, f in zip(rexp, (f1, f2, f3, f4, f5))]
    return rows


# ---- the same equations as the library writes them (no node is shared), and the two expressions of the exclusion test
class _Plain:
    def __init__(self):
        self.nodes = []

    def put(self, *t):
        self.nodes.append(t)
        return len(self.nodes) - 1

    def __getattr__(self, op):
        def write(x, y):
            n = len(self.nodes)
            return self.put(op, n - x, n - y)
        return write


def library_class(rexp, cexp):
    """nodes and the places of the five rows"""
    b = _Plain()
    fv = [b.put('fv', j) for j in range(5)]
    nu, a_, _, u2, u3 = [b.put('pv', k) for k in range(5)]
    one, half = b.put('cst', ONE, 0), b.put('cst', ONE // 2, 0)
    kc = [b.put('cst', power(e), 0) for e in cexp]
    kr = [b.put('cst', power(e), 0) for e in rexp]
    mul, add, sub = b.mul, b.add, b.sub
    x, y, h12, h13, h = [mul(kc[j], fv[j]) for j in range(5)]
    nu2 = mul(nu, nu)
    m1 = mul(nu2, nu)
    hh = mul(m1, a_)
    rest = sub(one, m1)
    m2 = mul(mul(rest, add(one, hh)), half)
    m3 = mul(mul(rest, sub(one, hh)), half)
    a, c = mul(u2, u2), mul(u3, u3)
    a2, c2 = mul(a, a), mul(c, c)
    x2, y2 = mul(x, x), mul(y, y)
    x3, y3 = mul(x2, x), mul(y2, y)
    qx, qy = mul(nu2, x2), mul(nu2, y2)
    s12, s13, s = mul(h12, h12), mul(h13, h13), mul(h, h)
    k12, k13, k = mul(s12, h12), mul(s13, h13), mul(s, h)
    f1 = add(mul(c, add(a, mul(m2, x3))), mul(mul(m3, a), y3))
    f2 = sub(mul(mul(s12, sub(a, one)), sub(qx, a)), a)
    f3 = sub(mul(mul(s13, sub(c, one)), sub(qy, c)), c)
    f4 = sub(mul(mul(s, sub(c, a)), sub(mul(a, y2), mul(c, x2))), mul(a, c))
    f5 = sub(sub(mul(mul(k12, x), sub(a2, qx)), mul(mul(k13, y), sub(c2, qy))), mul(mul(mul(k, x), y), sub(mul(a2, y2), mul(c2, x2))))
    outs = [mul(kr[i], f) for i, f in enumerate((f1, f2, f3, f4, f5))]
    return b.nodes, outs


def exclusion(cexp, quotient=None):
    """nodes and places of  N = a b (nu^2 + m2 a X + m3 b Y)  and  L = m2 b h12^3 X (a^2 - nu^2 X^2) + m3 a h13^3 Y (b^2 - nu^2 Y^2)
    with a = u2^2, b = u3^2; with a quotient (two whole numbers) also N - quotient L"""
    b = _Plain()
    nu, a_, u2, u3 = [b.put('pv', k) for k in (0, 1, 3, 4)]
    one, half = b.put('cst', ONE, 0), b.put('cst', ONE // 2, 0)
    mul, add, sub = b.mul, b.add, b.sub
    nu2 = mul(nu, nu)
    m1 = mul(nu2, nu)
    h = mul(m1, a_)
    rest, plus, minus = sub(one, m1), add(one, h), sub(one, h)
    m2 = mul(mul(rest, plus), half)
    m3 = mul(mul(rest, minus), half)
    a, c = mul(u2, u2), mul(u3, u3)
    v = []
    for j in range(4):
        f = b.put('fv', j)
        v.append(mul(b.put('cst', power(cexp[j]), 0), f))
    x, y, h12, h13 = v
    p = mul(mul(m2, a), x)
    q = mul(mul(m3, c), y)
    s = add(add(nu2, p), q)
    n = mul(mul(a, c), s)
    k12 = mul(mul(h12, h12), h12)
    a2, x2 = mul(a, a), mul(x, x)
    dx = sub(a2, mul(nu2, x2))
    left = mul(mul(mul(mul(m2, c), k12), x), dx)
    k13 = mul(mul(h13, h13), h13)
    c2, y2 = mul(c, c), mul(y, y)
    dy = sub(c2, mul(nu2, y2))
    right = mul(mul(mul(mul(m3, a), k13), y), dy)
    low = add(left, right)
    if quotient is None:
        return b.nodes, [low, n]
    k = b.put('cst', *quotient)
    return b.nodes, [sub(n, mul(k, low))]
