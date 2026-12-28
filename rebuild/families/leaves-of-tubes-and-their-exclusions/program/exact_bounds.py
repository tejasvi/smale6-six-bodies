"""lower bounds of absolute values"""
import math
import exact_polynomials as B
import exact_directions as GD

def lo_bound(ly, cm):
    r0, i0 = abs(B.dig0(ly, cm[0])), abs(B.dig0(ly, cm[1]))
    R = B.nsub(B.l1N(ly, cm[0]) + B.l1N(ly, cm[1]), r0 + i0) + cm[3]
    return max(0, int(math.isqrt(r0 * r0 + i0 * i0)) - R - 1)


def gedir_best_l(ly, y):
    if not GD.geDirOk(ly, y, 1):
        return 0
    lo, hi = 1, 2
    while GD.geDirOk(ly, y, hi) and hi < (1 << 200):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if GD.geDirOk(ly, y, mid):
            lo = mid
        else:
            hi = mid
    return lo


def lowb(ly, y):
    return max(lo_bound(ly, y), gedir_best_l(ly, y))
