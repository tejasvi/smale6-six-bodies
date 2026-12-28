import sys
import os
import json
from fractions import Fraction as Fr
S = os.environ['LEAF_TREE']

def w_terms():
    import sympy as sp
    s, A, U = sp.symbols('s A U')
    I = sp.I
    m1 = s ** 2
    m2 = (1 - m1) * (1 + A * m1) / 2
    m3 = (1 - m1) * (1 - A * m1) / 2
    T = 1 - U * m1
    E = sp.expand(m2 ** 3 * (T + I) ** 2 + m3 ** 3 * (T - I) ** 2)
    W = sp.expand(sp.cancel(E / s ** 2))
    assert sp.expand(W * s ** 2 - E) == 0
    out = []
    for mon, c in sp.Poly(W, s, A, U).terms():
        cr, ci = (sp.nsimplify(sp.re(c)), sp.nsimplify(sp.im(c)))
        assert mon[0] % 2 == 0
        out.append((mon, Fr(int(sp.numer(cr)), int(sp.denom(cr))), Fr(int(sp.numer(ci)), int(sp.denom(ci)))))
    return out

class Du:
    __slots__ = ('v0', 'v1')

    def __init__(self, v0, v1):
        self.v0, self.v1 = (v0, v1)

class DA:

    def __init__(self, G, e2):
        self.G, self.e2 = (G, e2)

    def a0(self, x, y):
        if x is None:
            return y
        if y is None:
            return x
        return self.G.add(x, y)

    def s0(self, x, y):
        if y is None:
            return x
        if x is None:
            return self.G.neg(y)
        return self.G.sub(x, y)

    def m0(self, x, y):
        if x is None or y is None:
            return None
        return self.G.mul(x, y)

    def full(self, f):
        return self.a0(f.v0, self.m0(self.e2, f.v1))

    def add(self, f, g):
        return Du(self.a0(f.v0, g.v0), self.a0(f.v1, g.v1))

    def sub(self, f, g):
        return Du(self.s0(f.v0, g.v0), self.s0(f.v1, g.v1))

    def mul(self, f, g):
        return Du(self.m0(f.v0, g.v0), self.a0(self.m0(f.v1, self.full(g)), self.m0(f.v0, g.v1)))

    def c(self, re, im=0):
        return Du(self.G.cst(Fr(re), Fr(im)), None)

    def sq(self, f):
        return self.mul(f, f)

    def pw(self, f, k):
        r = f
        for _ in range(k - 1):
            r = self.mul(r, f)
        return r

class SAlg:

    def __init__(self):
        import sympy as sp
        self.sp = sp

    def add(self, x, y):
        return x + y

    def sub(self, x, y):
        return x - y

    def neg(self, x):
        return -x

    def mul(self, x, y):
        return x * y

    def cst(self, re, im):
        return self.sp.Rational(re.numerator, re.denominator) + self.sp.I * self.sp.Rational(im.numerator, im.denominator)

class BAlg:

    def __init__(self, Bd):
        self.Bd = Bd

    def add(self, x, y):
        return self.Bd.add(x, y)

    def sub(self, x, y):
        return self.Bd.sub(x, y)

    def neg(self, x):
        return self.Bd.neg(x)

    def mul(self, x, y):
        return self.Bd.mul(x, y)

    def cst(self, re, im):
        r, i = (re * self.Bd.ONE, im * self.Bd.ONE)
        assert r.denominator == 1 and i.denominator == 1, 'constant not dyadic at ONE'
        return self.Bd.cst(int(r), int(i))

def base_B(D, G, eps, Dl, Ap, pE):
    e2 = D.e2
    e3 = G.mul(e2, eps)
    m1 = Du(None, e3)
    A = Du(Ap, None)
    I = D.c(0, 1)
    Tau = D.mul(D.c(0, -1), Du(G.sub(pE, G.mul(G.cst(Fr(3), Fr(0)), Ap)), Dl))
    one, half = (D.c(1), D.c(Fr(1, 2)))
    h = D.mul(m1, A)
    T = D.sub(one, D.mul(m1, Tau))
    om = D.sub(one, m1)
    m2 = D.mul(D.mul(om, D.add(one, h)), half)
    m3 = D.mul(D.mul(om, D.sub(one, h)), half)
    return dict(m1=m1, A=A, Tau=Tau, m2=m2, m3=m3, Tp=D.add(T, I), Tm=D.sub(T, I), e3=e3)

def w_dual(D, WT, m1, A, U):
    cache = {}

    def pw(f, k, key):
        if k == 0:
            return None
        if (key, k) not in cache:
            cache[key, k] = f if k == 1 else D.mul(pw(f, k - 1, key), f)
        return cache[key, k]
    acc = None
    for (es, ea, eu), cr, ci in WT:
        term = D.c(cr, ci)
        for f, k, key in ((m1, es // 2, 'm'), (A, ea, 'A'), (U, eu, 'U')):
            p = pw(f, k, key)
            if p is not None:
                term = D.mul(term, p)
        acc = term if acc is None else D.add(acc, term)
    return acc

def root_rows_B(G, eps, Dl, Ap, z, WT):
    pE, uE, h1, h3, K, rE, v2, v3 = z
    e2 = G.mul(eps, eps)
    D = DA(G, e2)
    bb = base_B(D, G, eps, Dl, Ap, pE)
    m1, m2, m3, Tp, Tm = (bb['m1'], bb['m2'], bb['m3'], bb['Tp'], bb['Tm'])
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    W = w_dual(D, WT, m1, bb['A'], bb['Tau'])
    Tp2 = D.sq(Tp)
    m2s = D.sq(m2)
    c0 = D.mul(D.mul(m1, m2), Tp2)
    c1 = D.mul(D.c(2), D.mul(m2s, Tp2))
    c2 = D.add(D.mul(D.sq(m1), Tp2), W)
    c3 = D.mul(D.c(2), c0)
    c4 = D.mul(m2s, Tp2)
    u22 = D.sq(u2)
    RQ = D.add(D.add(D.add(D.add(c0, D.mul(c1, u2)), D.mul(c2, u22)), D.mul(c3, D.mul(u22, u2))), D.mul(c4, D.sq(u22)))
    RA = D.add(D.add(D.mul(m1, Tp), D.mul(D.mul(m2, Tp), u2)), D.mul(D.mul(m3, Tm), u3))
    one, two = (G.cst(Fr(1), Fr(0)), G.cst(Fr(2), Fr(0)))
    aE = G.mul(uE, uE)
    E1 = G.add(G.add(G.mul(G.mul(uE, uE), uE), G.mul(pE, uE)), two)
    E3 = G.sub(G.mul(G.mul(h1, h1), G.sub(one, aE)), one)
    E4 = G.sub(G.mul(G.mul(h3, h3), G.add(one, aE)), one)
    rE2 = G.mul(rE, rE)
    E5 = G.sub(G.mul(G.mul(two, G.mul(K, K)), G.add(one, rE2)), one)
    E6 = G.sub(G.sub(G.mul(G.mul(h1, h1), h1), G.mul(rE, G.mul(G.mul(h3, h3), h3))), G.mul(G.mul(G.mul(G.mul(K, K), K), rE), G.sub(rE2, one)))
    Rr = G.add(G.add(rE2, rE), one)
    rows = [E1, E3, E4, E5, E6, Rr, RQ.v1, RA.v1]
    return (rows, dict(RQ=RQ, RA=RA, E=dict(E1=E1, E3=E3, E4=E4, E5=E5, E6=E6, Rr=Rr), base=bb, D=D, u2=u2, u3=u3))

def class_rows_B(G, eps, Dl, Ap, zr, zc):
    pE, uE, h1, h3, KE, rE, v2, v3 = zr
    xi, t, e12, e13, kap = zc
    e2 = G.mul(eps, eps)
    D = DA(G, e2)
    one = D.c(1)
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    a, b = (D.sq(u2), D.sq(u3))
    x2 = Du(None, G.mul(xi, xi))
    rho = Du(rE, t)
    h12, h13, K = (Du(h1, e12), Du(h3, e13), Du(KE, kap))
    rho2 = D.sq(rho)
    F2 = D.sub(D.mul(D.mul(D.sq(h12), D.sub(a, one)), D.sub(x2, a)), a)
    F3 = D.sub(D.mul(D.mul(D.sq(h13), D.sub(b, one)), D.sub(D.mul(rho2, x2), b)), b)
    F4 = D.sub(D.mul(D.mul(D.sq(K), D.sub(b, a)), D.sub(D.mul(a, rho2), b)), D.mul(a, b))
    a2, b2 = (D.sq(a), D.sq(b))
    F5x = D.sub(D.sub(D.mul(D.pw(h12, 3), D.sub(a2, x2)), D.mul(D.mul(D.pw(h13, 3), rho), D.sub(b2, D.mul(rho2, x2)))), D.mul(D.mul(D.pw(K, 3), rho), D.sub(D.mul(a2, rho2), b2)))
    af, bf = (D.full(a), D.full(b))
    e3 = G.mul(e2, eps)
    m1 = G.mul(e2, e3)
    c1, c3 = (G.cst(Fr(1), Fr(0)), G.cst(Fr(3), Fr(0)))
    m3 = G.mul(G.mul(G.sub(c1, m1), G.sub(c1, G.mul(m1, Ap))), G.cst(Fr(1, 2), Fr(0)))
    xi3 = G.mul(G.mul(xi, xi), xi)
    tt = G.mul(t, t)
    inner = G.add(G.add(G.mul(c3, G.mul(G.mul(rE, rE), t)), G.mul(c3, G.mul(G.mul(rE, e2), tt))), G.mul(G.mul(e2, e2), G.mul(tt, t)))
    GB = G.add(G.mul(G.mul(af, bf), G.sub(c1, G.mul(e3, xi3))), G.mul(G.mul(G.mul(m3, af), xi3), inner))
    rows = [GB, F2.v1, F3.v1, F4.v1, F5x.v1]
    return (rows, dict(F2=F2, F3=F3, F4=F4, F5x=F5x, D=D, a=a, b=b, rho=rho, m3=m3, m1=m1))
