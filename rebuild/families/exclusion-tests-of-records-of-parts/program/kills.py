"""The files N3BOwnMK: for each record of N3BOwnMB the test that excludes the solutions in its tubes, in whole numbers (exact.c), as Lean repeats it.

Two numbers are made for each tube, N = m1 + m2 u2^2 x + m3 u3^2 y and L = m2 x h12^3 (u2^2 - x^2 / u2^2) + m3 y h13^3 (u3^2 - y^2 / u3^2), and four more
if they do not decide. The first test that holds is taken; its number goes into the list ms, the lower bound it needs into ls:
0: |N| < 9 |L|   1: 10 |L| < |N|   2, 3: N / L is not real   4, 5, 7, 8: other quotients are not real   6, 9: they are negative   10: an inequality
between A1, N5, B1 and E"""
import ctypes
from math import isqrt

import exact
from exact import ONE

# the numbers of one tube as a program, operands counted backwards: p parameter, k constant, f unknown, x5,10 = ten times the fifth last, /2,0 = 1 / the last but one
PROGRAM = """
    p0 p1 p3 p4 k0 k1 k2 k3 k4 f0 *6,1 f1 *7,1 f2 *8,1 f3 *9,1 f4 *10,1 k5 k6 *21,21 -3,1 *22,2 +5,1 *3,1 *6,1 -8,4 *6,1 *9,1 *28,28 *28,28 /2,0
    /2,1 *24,24 *23,23 *26,2 *23,23 *24,1 *23,23 *24,1 *31,3 *16,1 *31,3 *15,1 *15,3 *12,4 *15,1 -3,1 *18,5 *15,6 *18,1 -3,1 +5,1 *44,24 *29,1 +35,1
    *45,26 *29,1 +3,1 x7,10 *51,47 *50,46 *53,51 *46,1 *4,4 *5,1 *5,5 *6,1 *5,5 *6,1 -52,35 *41,1 -43,54 -43,55 *54,9 *46,45 *4,1 *3,1 *53,13 *49,44
    *8,1 *3,1 +5,1 *55,16 *55,49 *12,1 *3,1 *59,18 -59,58 *60,1 *3,1 +5,1 +10,1 *62,1 *63,22 *17,1 *64,23 *14,1 +3,1 *28,1 +7,1 ~1 *93,77 +83,1
    *93,76 +2,1 *86,81 *47,1 *88,80 *48,1 +3,1 *86,83 *49,1 +3,1 *43,1 *14,10 +2,1""".split()
N, L, L10, A1, N5, B1, E = 59, 53, 60, 72, 102, 94, 117       # the places of the results
FIRST = 61                                                    # N, L and 10 L stand among the first 61
CODE = {'f': 0, 'p': 1, 'k': 2, '+': 3, '-': 4, '~': 5, '*': 6, 'x': 7, '/': 8}
P2, P4 = 1 << 200, 1 << 400
NK = 84                                                       # coefficients of a polynomial of degree 6


def high(s):
    """an upper bound of the size"""
    return abs(s[0]) + abs(s[1]) + s[2] + s[3] + s[4]


def low(s):
    """a lower bound of the size, 0 if there is none"""
    return max(isqrt(s[0] ** 2 + s[1] ** 2) - s[2] - s[3] - s[4], 0)


def not_real(s):
    return s[3] + s[4] < abs(s[1])


def negative(s):
    return s[0] < 0 and s[2] + s[3] + s[4] < -s[0]


class Kills:
    """the test for the tubes of one record after the other"""

    def __init__(self, lib):
        self.lib, self.size = lib, 16 * (2 * NK + 2)
        code = [(CODE[w[0]], *map(int, (w[1:] + ',0').split(',')[:2])) for w in PROGRAM]
        self.code = (ctypes.c_int * (3 * len(code)))(*(v for t in code for v in t))
        self.room = ctypes.create_string_buffer(len(code) * self.size)
        self.more = [ctypes.create_string_buffer(self.size) for _ in range(6)]

    def node(self, i):
        return ctypes.byref(self.room, i * self.size)

    def sizes(self, a):
        out = ctypes.create_string_buffer(80)
        self.lib.sizes(a, out)
        return [int.from_bytes(out.raw[16 * i:16 * i + 16], 'little', signed=True) for i in range(5)]

    def product(self, k, a, b, how=0):
        """more[k] = a b, or a times the conjugate of b (1), or minus that (2); the answer: are the numbers small enough for the arithmetic of the check"""
        return bool(self.lib.product(a, b, how, self.more[k]))

    def seed(self, u):
        """an approximate inverse of u^2: eight Newton steps from the inverse of the constant term"""
        self.lib.product(u, u, 0, self.more[0])
        re, im = (v / ONE for v in self.sizes(self.more[0])[:2])
        if abs(re) >= abs(im):
            q = im / re
            d = re + im * q
            c = 1.0 / d, -q / d
        else:
            q = re / im
            d = re * q + im
            c = q / d, -1.0 / d
        r = ctypes.create_string_buffer(self.size)
        self.lib.seed(self.more[0], b''.join(round(v * ONE).to_bytes(16, 'little', signed=True) for v in c), 8, r)
        return r.raw

    def coefficients(self, a):
        """the two polynomials of a model"""
        v = [int.from_bytes(a[16 * i:16 * i + 16], 'little', signed=True) for i in range(2 * NK)]
        return v[:NK], v[NK:]

    def test(self, cexp, cen, rad, pins, seeds):
        """number and bound of the first test that holds"""
        cst = b''.join(v.to_bytes(16, 'little') for k in [ONE << e if e >= 0 else ONE >> -e for e in cexp] + [ONE, ONE // 2] for v in (k, 0))
        args = self.code, cst, b''.join(exact.model(c, r) for c, r in zip(cen, rad)), pins, seeds, self.room
        self.lib.run(0, FIRST, *args)
        n, l, l10 = (self.sizes(self.node(i)) for i in (N, L, L10))
        if high(n) < 9 * low(l):
            return 0, low(l)
        if high(l10) < low(n):
            return 1, low(n)
        more, sizes = self.more, self.sizes
        nl = self.product(0, self.node(N), self.node(L), 1)
        if nl and not_real(sizes(more[0])):
            return 2, 0
        if self.product(1, self.node(L), self.node(N), 1) and not_real(sizes(more[1])):
            return 3, 0
        self.lib.run(FIRST, len(PROGRAM), *args)
        a1, n5, b1, e = (self.node(i) for i in (A1, N5, B1, E))
        na = self.product(1, n5, a1, 1)
        if na and not_real(sizes(more[1])):
            return 4, 0
        if self.product(2, a1, n5, 1) and not_real(sizes(more[2])):
            return 5, 0
        if na and nl and self.product(2, more[1], more[0]) and negative(sizes(more[2])):
            return 6, 0
        if self.powers(a1, b1, e) and self.product(5, more[3], more[4], 2):
            q = sizes(more[5])
            if not_real(q):
                return 7, 0
            if negative(q):
                return 9, 0
        sa, sb, sn5, he = self.sizes(a1), self.sizes(b1), self.sizes(n5), high(self.sizes(e))
        la, lb, ln, ha, hn = low(sa), low(sb), low(sn5), high(sa), high(sn5)
        packed = la + P2 * lb + P4 * ln
        if 0 < lb < P2 and la < P2:
            if la and ln and (9 * hn + la) * he ** 3 * ha ** 6 < (24 * ln ** 2 + 9 * ln * ha) ** 3 * lb * la ** 3:
                return 10, packed
        raise SystemExit('no test excludes a solution')

    def powers(self, a1, b1, e):
        """more[3] = E^3, more[4] = B1 A1^2"""
        more = self.more
        return self.product(2, e, e) and self.product(3, more[2], e) and self.product(2, a1, a1) and self.product(4, b1, more[2])


def block(kills, packed, whole, name, u, pins, tubes, word):
    """the lines for one record; u: the tube around the root as two polynomials, pins: the three parameters; word: '' or 'noncomputable '"""
    seeds = [kills.seed(v) for v in u]
    pins = b''.join(pins + u)
    tests = [kills.test(cexp, cen, rad, pins, b''.join(seeds)) for cexp, cen, rad in tubes]
    rec, space = 'N3BOwnMB.%s.%s' % (whole, name), 'NPCORE1.N3KC7.OM.%s.%s' % (whole, name)
    pins = '(cpins %s.bx (decR %s.rl))' % (rec, rec)
    return space, [
        'namespace %s' % space, '', 'open PTM PT PTMF3Leaf D3PTM.N3B NPCORE1.N3K', '',
        '/-- the rcp seeds of u2 * u2 and u3 * u3 on this leaf, compact (re, im) components (PTM.Pack, POS6) -/',
        word + 'def sdl : List Nat := [%s]' % ', '.join('0x%x' % packed(p) for v in seeds for p in kills.coefficients(v)), '',
        'noncomputable def sd : List (Int × Int) := Pack.pairs 184 POS6 2 sdl', '',
        '/-- per class: 0 T3m, 1 K high, 2 / 3 phase, 4 / 5 T2, 6 KillS, 7 / 8 KillE Im, 9 KillE Re, 10 KillH slo 2 (NPCORE1.N3K.killB4) -/',
        word + 'def ms : List Nat := [%s]' % ', '.join(str(m) for m, _ in tests), '', '/-- per class: the certified lower bound `l` -/',
        word + 'def ls : List Nat := [%s]' % ', '.join(str(v) for _, v in tests), '',
        'theorem kill_all : killAllB4 %s %s.cs sd ms ls = true := by decide +kernel' % (pins, rec), '', 'theorem kill_get : ∀ i : Fin %s.cs.length,' % rec,
        '    killB4 %s (%s.cs.get i) sd (ms.getD i 0) (ls.getD i 0) = true :=' % (pins, rec), '  killAll4_get kill_all', '', 'end %s' % space, '']


def text(whole, names, blocks):
    """the file of a box; names: all its records, those with a block and those left out"""
    kept = {space.split('.')[-1] for space, _ in blocks}
    L = ['import NPCORE1.N3KillV4', 'import N3BOwnMB.%s' % whole, '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
         '/-! NPCORE1.N3KC7.OM.%s (generated by npcCoreL tools/n3k_lean_emit_v7.py child; do not edit): per leaf of the child' % whole,
         'records in N3BOwnMB.%s, one decide over all classes (`kill_all`) and `kill_get`; %d of %d leaves (left out: %s). -/'
         % (whole, len(blocks), len(names), ', '.join(n for n in names if n not in kept) or 'none'), '']
    for _, lines in blocks:
        L += lines
    return '\n'.join(L + ['#print axioms %s.kill_get' % space for space, _ in blocks] + ['']) + '\n'
