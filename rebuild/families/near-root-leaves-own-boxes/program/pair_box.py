#!/usr/bin/env python3
import sys
from fractions import Fraction as Fr
ONE = 1 << 60

class Tab:

    def __init__(self, tsv):
        L = open(tsv).read().rstrip('\n').split('\n')
        hd = L[0].split('\t')
        self.rows = []
        for ln in L[1:]:
            r = dict(zip(hd, ln.split('\t')))
            r['cs'], r['hs'] = ([int(x) for x in r['CS'].split()], [int(x) for x in r['HS'].split()])
            r['K'] = (int(r['C0']), int(r['S1']), int(r['S2']))
            self.rows.append(r)

    @staticmethod
    def digits(c, h):
        a = [Fr(x) * ONE for x in list(c) + list(h)]
        assert all((x.denominator == 1 for x in a)), 'box is not on the 2^-60 grid'
        return ([int(x) for x in a[:3]], [int(x) for x in a[3:]])

    def inside(self, r, c, h):
        cl, hl = self.digits(c, h)
        CS, HS, (C0, S1, S2) = (r['cs'], r['hs'], r['K'])
        if abs(cl[0] - CS[0]) + hl[0] > HS[0]:
            return False
        return all((abs((cl[i] - CS[i]) * ONE - s * (cl[0] - C0)) + hl[i] * ONE + abs(s) * hl[0] <= HS[i] * ONE for i, s in ((1, S1), (2, S2))))

    def touch(self, r, c, h):
        cl, hl = self.digits(c, h)
        CS, HS, (C0, S1, S2) = (r['cs'], r['hs'], r['K'])
        if abs(cl[0] - CS[0]) >= HS[0] + hl[0]:
            return False
        return all((abs((cl[i] - CS[i]) * ONE - s * (cl[0] - C0)) < (HS[i] + hl[i]) * ONE + abs(s) * hl[0] for i, s in ((1, S1), (2, S2))))

    @staticmethod
    def same(r, z):
        m = [complex(*map(float, x.split(','))) for x in r['mean'].split()]
        w = [abs(p - q) / max(1.0, abs(q)) for p, q in zip(z[:4], m[:4])]
        k = [max((abs(p - g * q) / max(1.0, abs(q)) for p, q in zip(z[4:7], m[4:7]))) for g in (1, -1)]
        return max(w + [min(k)])

    def at(self, lab, root, c, h, z=None, lim=0.2):
        return [r for r in self.rows if r['label'] == lab and r['root'] == str(root) and self.inside(r, c, h) and (z is None or self.same(r, z) < lim)]

    def pair(self, lab, root, a, b):
        k = {str(abs(int(a))), str(abs(int(b)))}
        return [r for r in self.rows if r['label'] == lab and r['root'] == str(root) and ({r['a'].lstrip('-'), r['b'].lstrip('-')} == k)]

    def find(self, lab, root, a, b, c, h):
        for r in self.pair(lab, root, a, b):
            if self.inside(r, c, h):
                return r['name']
        return None

def load(tsv):
    return Tab(tsv)
if __name__ == '__main__':
    T = load(sys.argv[1])
    q = [Fr(x) for x in sys.argv[6].split()]
    print(T.find(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], q[:3], q[3:]) or 'none', '| overlapping:', [r['name'] for r in T.pair(*sys.argv[2:6]) if T.touch(r, q[:3], q[3:])])
