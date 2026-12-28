"""thr.py (maker02, 2026-12-24): integer thresholds (k1, k2, q0, C, T0) for R0SC.Box.szB, units 2^-20: szB sl q0 C T0 k1 k2 = true, sl = lower face of s in units 2^-64; k1 as small as allowed for the given k2.
thr(sl, lp2) : lp2 = largest log of the second size (must be <= -log(27 k2)); returns the tuple and the bound log(1 / (3 k1)) that the first size has to meet."""
import math
def szB(sl, q0, C, T0, k1, k2):
    return sl > 0 and 2 ** 148 <= (q0 - 2 ** 20) * sl * sl and q0 ** 3 <= C ** 2 * 2 ** 20 and T0 > 0 and T0 ** 3 * (2 * T0 + C) <= k2 * 2 ** 80 and 6400 * q0 ** 2 <= 282 * k1 * T0 * 2 ** 20 and 1156 * q0 ** 2 * (2 * T0 + C) < 528 * k1 * T0 * 2 ** 40
def thr(sl, lp2, k2max=10 ** 12):
    U = 2 ** 20; q0 = U + -(-2 ** 148 // (sl * sl)); C = math.isqrt(-(-q0 ** 3 // U)) + 1; k2 = max(1, min(k2max, int(math.exp(min(-lp2 - .05, 60.)) / 27)))
    lo, hi = 1, 2 ** 40
    while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (m, hi) if m ** 3 * (2 * m + C) <= k2 * 2 ** 80 else (lo, m)
    T0 = lo; k1 = max(-(-6400 * q0 ** 2 // (282 * T0 * U)), 1156 * q0 ** 2 * (2 * T0 + C) // (528 * T0 * 2 ** 40) + 1); assert szB(sl, q0, C, T0, k1, k2), (sl, q0, C, T0, k1, k2); return (q0, C, T0, k1, k2), -math.log(3 * k1)
if __name__ == '__main__':
    for s in (.22, .3, .4, .5, .6, .7, .8): sl = int(s * 2 ** 64); [print(s, 'lp2', l, thr(sl, l)) for l in (-6., -12.)]
