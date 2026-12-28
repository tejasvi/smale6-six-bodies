"""The records of a corner piece: for one root over a box of three parameters the tubes of its 120 classes and the common tube U of the first unknown."""
import json
import math
import multiprocessing
import os
import subprocess
from fractions import Fraction

import atoms as KS
import centres as G
import checks as RB
import encode as FE
import linear
import models as B
import packing as RB2
import numpy as np
import starts
try:
    import fast
    fast.install(B, RB)
except ImportError:              # without python-flint: the same integers, some twenty times slower
    pass

SC, DEGREE, DEGREE_Y, POINTS = 60, 8, 4, 12
BAND = ('BA', 'BBp', 'BBm', 'BC', 'BX')
NUMBER = {'BA': 0, 'BBp': 1, 'BBm': 2, 'BC': 3, 'BX': 4, 'XEL': 11, 'XEC': 12, 'XC': 14, 'XBL': 16, 'XBC': 17, 'XLV': 18}
MENU = 'Kgt Kgt2 T3re T2 S T3ab kHd T2a T2ac T2c T2cc Kgt1 T3ab2 KillK2 SVim SVimc SVre SRim SRimc'.split()
SHORT_MENU = 'T3re T2a T2ac'.split()          # for the classes X E . and X B . of the pieces with E6 in their name


def corner_kinds(base):
    return ('XBL', 'XBC', 'XEL', 'XEC') if base == 'R' else ('XLV', 'XC', 'XEL', 'XEC')


class Piece:
    def __init__(self, data, base, box, short):
        T = json.loads(subprocess.run(['zstd', '-dcq', os.path.join(data, 'kinds', base + '.json.zst')], stdout=subprocess.PIPE, check=True).stdout)
        c, h = [Fraction(x) for x in box[:3]], [Fraction(x) for x in box[3:]]
        self.whole = [int(q * (1 << SC)) for q in c], [int(q * (1 << SC)) for q in h]
        self.ly = B.Lay(3, DEGREE, SC, 184)
        prog = lambda p: [tuple(x) for x in p or []]
        u = T['BU']
        self.U = RB.make_kind(self.ly, 1, prog(u['FP']), list(u['FO']), prog(u['KP']), list(u['KO']), [('fv', 0)], [0], [0])
        self.kinds = {}
        for name in BAND + corner_kinds(base):
            t = T[name]
            K = RB.make_kind(self.ly, t['m'], prog(t['FP']), list(t['FO']), prog(t['KP']), list(t['KO']), prog(t['YP']), list(t['YO']), list(t['nzI']))
            menu = SHORT_MENU if short and name[:2] in ('XE', 'XB') else MENU
            self.kinds[name] = dict(K=K, F=G.FSys(K, SC), menu=[(x, KS.parse(t['menu'][x])) for x in menu if x in t['menu']], common=set(t['common']), marks=t['xd'])
        self.FU = G.FSys(self.U, SC)
        self.pins = RB.pins(self.ly, *self.whole)
        self.c, self.h = [float(q) for q in c], [float(q) for q in h]
        self.middle = [np.array(complex(v)) for v in self.c]
        self.torus = G.torus(3, POINTS)

    def centre(self, F, z0):
        """centre of a tube: Taylor models, and coefficients in double precision"""
        z, _ = G.newton(F, [np.array(v) for v in z0], self.middle, iters=8)
        z, _, _ = G.track(F, [complex(v) for v in z], self.c, self.h, self.torus)
        co = [G.fft_coeffs(v, 3, POINTS, DEGREE)[0] for v in z]
        return [G.model_pair(self.ly, x, 52) for x in co], co

    def inverse(self, F, co):
        """models of the inverse of the matrix of derivatives along the centre; its values and the centre on the torus"""
        z = [G.peval(x, self.torus) for x in co]
        Y = linear.inverse(F.Jm(z, G.base_arrays(self.c, self.h, self.torus, 1.0)))
        return [[G.model_pair(self.ly, G.fft_coeffs(Y[:, i, j], 3, POINTS, DEGREE_Y)[0], 32) for j in range(F.m)] for i in range(F.m)], Y, z

    def first_radii(self, F, Y, z):
        V = np.einsum('sij,sj->si', Y, F.Fm(z, G.base_arrays(self.c, self.h, self.torus, 1.0)))
        return [max(1 << (SC - 50), int(8.0 * float(v) * (1 << SC)) + 1) for v in np.max(np.abs(V), axis=0)]

    def outputs(self, K, what, cen, rad):
        return RB.tubeOuts(self.ly, K[what + 'P'], K[what + 'O'], cen, rad, self.pins, [])

    def common_tube(self, first):
        cen, co = self.centre(self.FU, [np.array(first)])
        Y, _, _ = self.inverse(self.FU, co)
        ok, rad, _, why, _ = G.radii_loop(self.ly, self.U, cen, Y, self.pins, [1 << (SC - 40)])
        if not ok:
            raise ValueError('common tube: %s' % (why,))
        return cen, Y, rad

    def tube(self, name, z0, cU):
        kind = self.kinds[name]
        K, F = kind['K'], kind['F']
        cen, co = self.centre(F, z0)
        cen[0] = cU[0]
        Y, values, z = self.inverse(F, co)
        ok, rad, _, why, _ = G.radii_loop(self.ly, K, cen, Y, self.pins, self.first_radii(F, values, z))
        if not ok or not RB.nzB(self.ly, cen, rad, K['nzI']):
            raise ValueError('%s: no tube, %s' % (name, why))
        outs, good = self.outputs(K, 'K', cen, rad)
        found = None
        for _, template in kind['menu'] if good else ():
            found, _ = KS.instantiate(self.ly, outs, template)
            if found is not None:
                break
        keys, good = self.outputs(K, 'Y', cen, rad)
        if found is None or not good:
            raise ValueError('%s: no atom or no keys' % name)
        return dict(name=name, rad=rad, keys=keys, record=FE.enc_tube(self.ly, dict(kind=NUMBER[name], cen=cen, rad=rad, Y=Y, seed=[], atoms=found, keys=keys)))

    def apart(self, a, b):
        """the key that keeps two tubes apart; for two tubes of one kind also a pair of odd keys"""
        ka, kb, same = a['keys'], b['keys'], a['name'] == b['name']
        n = min(len(ka), len(kb))
        A, C = self.kinds[a['name']], self.kinds[b['name']]
        more = [k for k in range(13, n) if same or (k - 13 < len(A['marks']) and k - 13 < len(C['marks']) and A['marks'][k - 13] == C['marks'][k - 13])]
        for k in (list(range(5, 10)) + list(range(5)) if same else [k for k in range(5) if k in A['common'] and k in C['common']]) + more:
            if k < n and B.loGt(self.ly, B.sub(ka[k], kb[k]), 0):
                return k, None
        for p in (11, 12, 10) if same and n >= 13 else ():
            if B.loGt(self.ly, B.sub(ka[p], kb[p]), 0):
                for q in (10, 11, 12):
                    if q != p and B.loGt(self.ly, B.sub(ka[q], B.neg(kb[q])), 0):
                        return p, q
        raise ValueError('two tubes meet: %s, %s' % (a['name'], b['name']))


def one(args):
    return HERE.tube(*args)


def make(data, base, box, middle, root, short, lanes, which=None):
    """the common tube, the records and the keys of all pairs; which: only the first records (for a test)"""
    global HERE
    HERE = P = Piece(data, base, box, short)
    first, points = starts.all_points(*middle, root, corner_kinds(base))
    cen, Y, rad = P.common_tube(first)
    order = [(name, z, cen) for name in BAND + corner_kinds(base) for kind, z in points if kind == name][:which]
    with multiprocessing.get_context('fork').Pool(lanes) as pool:
        tubes = pool.map(one, order, chunksize=1)
    rad = [max([rad[0]] + [t['rad'][0] for t in tubes])]
    keys, good = P.outputs(P.U, 'Y', cen, rad)
    U = dict(kind=10, cen=cen, rad=rad, Y=Y, seed=[], atoms=[], keys=keys)
    if not good or not RB.tubeB(P.ly, P.U, P.pins, U):
        raise ValueError('the common tube does not pass')
    pairs, quads = [], []
    for i in range(len(tubes)):
        for j in range(i + 1, len(tubes)):
            k, q = P.apart(tubes[i], tubes[j])
            pairs.append((i, j, k))
            if q is not None:
                quads.append((i, j, q, True))
    return P.whole, FE.enc_tube(P.ly, U), [t['record'] for t in tubes], pairs, quads
