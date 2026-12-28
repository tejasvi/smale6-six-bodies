"""the equations of one chart as a straight-line program"""
NX = 6
NP = 3
PARAMS = ('s', 'C_or_a', 'x')
XNAMES = ('a', 'E', 'F', 'W', 'p', 'q')
SG, SE, EW = 1, 1, -10
def rows(X, p, orders=None):
    s, c, x3 = p
    s2 = s * s
    s4 = s2 * s2
    s8 = s4 * s4
    s12 = s8 * s4
    class G:
        def __init__(self, v, b=0):
            self.v, self.b = v, b
        def add(self, b, sg):
            k = min(self.b, b.b)
            v = self.v if self.b == k else self.v * 2 ** (self.b - k)
            w = b.v if b.b == k else b.v * 2 ** (b.b - k)
            return G(v + w if sg > 0 else v - w, k)
        def __add__(self, b):
            return self.add(b, 1)
        def __sub__(self, b):
            return self.add(b, -1)
        def __mul__(self, b):
            return G(self.v * b.v, self.b + b.b)
    one, two, sg, se = G(1), G(1, 1), G(SG), G(SE)
    it = G(1j * x3)
    pl, mi = one + it, one - it
    a, E, F, W, p13, p23 = G(X[0]), G(X[1]), G(X[2]), G(X[3], EW), G(X[4]), G(X[5])
    C, S8, S12 = G(c), G(s8), G(s12)
    P = mi + pl * a
    Q = C * mi
    P2, Q2, a2 = P * P, Q * Q, a * a
    WE, WF = W * E, W * F
    e1, f1 = one + WE, one + WF
    e2, f2 = e1 * e1, f1 * f1
    D = P2 - Q2
    N = P2 * S8 - Q2 * a2
    T = a2 + S12
    out = [P2 * T + C * Q2 * a2,
           sg * (P2 * P) * (f2 * f1) * T - Q2 * Q * (a2 + se * a2 * a * (e2 * e1)),
           (a2 - S8) * E * (two + WE) - a2 * e2,
           p13 * p13 * D * F * (two + WF) - P2 * f2,
           p23 * p23 * N * (F - E) * (two + WE + WF) - P2 * a2 * e2 * f2,
           Q2 * f2 * (S8 * e2 - a2) - S8 * e2 * (Q2 * f2 - P2) * (p13 * p13 * p13) - (S8 * P2 * e2 - a2 * Q2 * f2) * (p23 * p23 * p23)]
    if orders is not None:
        orders[:] = [0] * 6
    return [r.v for r in out]
