"""Reads the certificates of a module FLW494.KS.* (single roots, 6 a module) or FLW494.K.* (pairs, 3 a module) out of its finished Lean text."""
import re
import sys

sys.set_int_max_str_digits(0)              # the packed numbers are long

NUM = re.compile(r'-?\d+')
RXX = re.compile(r'\(pos (\d+) (\d+) \d+ \d+\) (\d+) 20\)$')
ROK = re.compile(r' : \w+ ((?:MixTMKitsW192\.)?)K(\d+) (?:MixTMKitsW192\.)?K(\d+) (?:MixTMKitsW192\.)?K(\d+) (?:MixTMKitsW192\.)?K(\d+) ')


def ints(s):
    return [int(x) for x in NUM.findall(s)]


def monos(D):
    """exponents of the monomials of degree at most D in three variables, in the order of the packed numbers"""
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


def digits(v, b, n):
    """n signed digits of b bits each"""
    assert v >> (b * n) == 0, 'length of a packed number'
    s = format(v, '0%db' % (b * n))
    o = 1 << (b - 1)
    return [int(s[e - b:e], 2) - o for e in range(b * n, 0, -b)]


def certs(s):
    """number in the module -> dict: pc, h (centre and half width of the box), rad (radii), X (digits of the polynomials, real and imaginary part, one list for each unknown), cfg (kits: Krawczyk, model, centre), W (word), px (prefix of the kits)"""
    R, at, a = {}, 0, 0

    def after(head, end, at):
        i = s.find(head, at)
        assert i >= 0, ('not found', head)
        i += len(head)
        j = s.index(end, i)
        return s[i:j], j
    while True:
        c = '\ndef c%d_' % a
        if s.find(c + 'pc : List Int := [', at) < 0:
            break
        pc, at = after(c + 'pc : List Int := [', ']\n', at)
        h, at = after(c + 'h : List Int := [', ']\n', at)
        rR, at = after(c + 'rR : List Nat := [', ']\n', at)
        rI, at = after(c + 'rI : List Nat := [', ']\n', at)
        xn, at = after(c + 'Xn : List (Nat × Nat) := [', ']\n', at)
        x, at = after('\nnoncomputable def c%d_X : List MixTM5.CT := c%d_Xn.map (ctN ' % (a, a), '\n', at)
        t, at = after('\ntheorem c%d_ok' % a, '\n', at)
        w, cd2, b = map(int, RXX.search(x).groups())
        px, gR, gM, cd, yd = ROK.match(t).groups()
        assert cd2 == int(cd), 'degree of the centre'
        n = (cd2 + 1) * (cd2 + 2) * (cd2 + 3) // 6
        q = [digits(v, b, n) for v in ints(xn)]
        R[a] = dict(pc=ints(pc), h=ints(h), rad=ints(rR) + ints(rI), X=[q[2 * j:2 * j + 2] for j in range(len(q) // 2)], cfg=(int(gR), int(gM), cd2), W=w, px=px)
        a += 1
    assert a == s.count('\ntheorem c'), 'number of certificates'
    return R
