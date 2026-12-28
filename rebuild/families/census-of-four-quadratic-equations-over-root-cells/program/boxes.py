"""boxes.py: the root cells and the boxes of the leaves.

A root cell R<k0>_<k1>_<k2> is the box  2^(k_t/8) <= rho_t <= 2^((k_t+1)/8)  with the ends rounded to multiples of 2^-28.
The path of a leaf is a word of 0 and 1: every step halves the relatively widest side of the box (the first one of the
three sides if two are equally wide); 0 is the lower half, 1 the upper half.  All ends are multiples of 2^-40."""
from decimal import Decimal, getcontext


def grid28(k):
    getcontext().prec = 60
    return int((Decimal(2) ** (Decimal(k) / Decimal(8)) * 2 ** 28).to_integral_value())


def root_box(root):
    """the root cell, integers in units of 2^-40"""
    return [grid28(k) << 12 for k in root], [grid28(k + 1) << 12 for k in root]


def halve(lo, hi):
    """side and middle of the next halving"""
    wide = [((hi[t] << 40) - (lo[t] << 40)) / (lo[t] << 40) for t in range(3)]
    side = max(range(3), key=lambda t: (wide[t], -t))
    return side, (lo[side] + hi[side]) // 2


def go(lo, hi, bit):
    """one step down: the lower ('0') or the upper ('1') half"""
    side, mid = halve(lo, hi)
    lo, hi = list(lo), list(hi)
    if bit == '1':
        lo[side] = mid
    else:
        hi[side] = mid
    return lo, hi


def leaf_box(start, path):
    """the box of a leaf in units of 2^-40; start = (lo, hi) of its root"""
    lo, hi = start
    for bit in path:
        lo, hi = go(lo, hi, bit)
    return lo, hi
