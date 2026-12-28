"""A second test that tells two classes apart: products of an unknown with powers of w, q and s."""
import json
import math
import os
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
P20 = 1048576


def sep1(m0, m1, a, b, c, d):
    return P20 * b < min(m0 * c, m1 * c) or max(m0 * d, m1 * d) < P20 * a


class Scale:
    def __init__(self, fam, w0, w1, q0, q1, s0, s1):
        T = json.load(open(os.path.join(os.path.dirname(HERE), 'data', 'scale_%s.json' % fam)))
        self.T, self.keys = T, T['keys']
        lo, hi = (F(w0), F(q0), F(s0)), (F(w1), F(q1), F(s1))
        assert min(lo) >= 0
        self.M0 = [math.floor(P20 * lo[0] ** i * lo[1] ** j * lo[2] ** l) for i, j, l in T['mono']]
        self.M1 = [math.ceil(P20 * hi[0] ** i * hi[1] ** j * hi[2] ** l) for i, j, l in T['mono']]
        self.tab = {tuple(int(x) for x in k.split(',')): v for k, v in T['tab'].items()}

    def sep(self, t, RA, RB, neg):
        c, d, k, rv = t
        m0, m1, a, b = self.M0[k], self.M1[k], RA[c], RB[d]
        n = (-b[1], -b[0], -b[3], -b[2]) if neg else tuple(b)
        if rv:
            return sep1(m0, m1, n[0], n[1], a[0], a[1]) or sep1(m0, m1, n[2], n[3], a[2], a[3])
        return sep1(m0, m1, a[0], a[1], n[0], n[1]) or sep1(m0, m1, a[2], a[3], n[2], n[3])

    def slots(self, RA, RB, a, b):
        L = self.tab.get((a, b), [])
        return [(t[0], t[1]) for t in L if self.sep(t, RA, RB, False)], [(t[0], t[1]) for t in L if self.sep(t, RA, RB, t[1] >= 4)]

    def ok(self, RA, RB, a, b, SA=range(7), SB=range(7)):
        L1, L2 = self.slots(RA, RB, a, b)
        return any(c in SA and d in SB for c, d in L1) and any(c in SA and d in SB for c, d in L2)

    def alts(self, RA, RB, a, b):
        L1, L2 = self.slots(RA, RB, a, b)
        return [((1 << c) | (1 << e), (1 << d) | (1 << f)) for c, d in L1 for e, f in L2]

    def lean_args(self):
        g = lambda M: '(fun k => ([%s] : List Int).getD k 0)' % ', '.join(str(x) for x in M)
        return g(self.M0), g(self.M1)
