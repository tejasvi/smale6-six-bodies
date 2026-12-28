"""joint.py: the numbers of a join of two boxes: the common box, and how it lies in each of the two (scale 2^60). The functions tag_box to ilist are the maker's."""
import math, re, sys
from fractions import Fraction as Fr
SC = 2 ** 60


def box(s):          # 9o64x127o256x23o64x1o64x1o256x1o64x: centres and half widths of three parameters
    v = [Fr(*map(int, x.split('o'))) * SC for x in s.rstrip('x').split('x')]; assert len(v) == 6 and all(x.denominator == 1 for x in v), s
    return [int(x) for x in v[:3]], [int(x) for x in v[3:]]


def joint(csB, hsB, csE, hsE, n):
    csJ, hsJ = [], []
    for i in range(n):
        bl, bh = csB[i] - hsB[i], csB[i] + hsB[i]
        el, eh = csE[i] - hsE[i], csE[i] + hsE[i]
        if el <= bl and bh <= eh:
            csJ.append(csB[i]); hsJ.append(hsB[i])
        elif bl <= el and eh <= bh:
            csJ.append(csE[i]); hsJ.append(hsE[i])
        else:
            lo, hi = max(bl, el), min(bh, eh); assert lo < hi and (hi - lo) % 2 == 0; csJ.append((lo + hi) // 2); hsJ.append((hi - lo) // 2)
    return csJ, hsJ


def isqrt_floor(x):
    return math.isqrt(x) if x > 0 else 0


def isqrt_ceil(x):
    if x <= 0:
        return 0
    r = math.isqrt(x)
    return r if r * r == x else r + 1


def grid_cover(lo, hi, flo, fhi, grid):
    """smallest [a, b] on the grid of [flo, fhi] (2^grid cells) with a <= lo, hi <= b, flo <= a, b <= fhi (integers)"""
    n = 2 ** grid
    w = fhi - flo
    assert w % n == 0, (w, n)
    q = w // n
    a = flo + ((lo - flo) // q) * q
    b = flo + (-((flo - hi) // q)) * q
    a = max(a, flo)
    b = min(b, fhi)
    assert a <= lo and hi <= b and (b - a) % 2 == 0
    return a, b


def affdata(cs, hs, cs2, hs2):
    for k in range(0, 80):
        cn = [Fr((cs2[i] - cs[i]) * 2 ** k, hs[i]) for i in range(3)]
        hn = [Fr(hs2[i] * 2 ** k, hs[i]) for i in range(3)]
        if all(x.denominator == 1 for x in cn + hn):
            return [int(x) for x in cn], [int(x) for x in hn], k
    sys.exit('no affine data')


def ilist(v):
    return '[' + ', '.join(('(%d)' % x) if x < 0 else str(x) for x in v) + ']'


def ilit(x):
    return ('(%d)' % x) if x < 0 else str(x)


def rel(a): return '%s %s %d' % (ilist(a[0]), ilist(a[1]), a[2])


def numbers(group, b, e, sig, grid=10):
    """the four texts that hang on the two boxes: common box, half widths, map of the last coordinate, how the common box lies in the two"""
    csB, hsB = box(b); csE, hsE = box(e)
    if not sig:
        J = joint(csB, hsB, csE, hsE, 3); B, E = rel(affdata(csB, hsB, *J)), rel(affdata(csE, hsE, *J)); two = (E, B) if group in ('KJG', 'KJF') else (B, E)
        return 'def CSJ : List ℤ := %s\n' % ilist(J[0]), 'def HSJ : List ℕ := %s\n' % ilist(J[1]), 'def PHI', 'CSJ HSJ %s %s ' % two
    csJ, hsJ = joint(csB, hsB, csE, hsE, 2)
    tlo, thi = csB[2] - hsB[2], csB[2] + hsB[2]
    slo, shi = max(csE[2] - hsE[2], 0), csE[2] + hsE[2]
    lo_t = tlo if slo * slo <= tlo * SC else (slo * slo) // SC
    hi_t = thi if shi * shi >= thi * SC else -((-shi * shi) // SC)
    bl, bh = grid_cover(lo_t, hi_t, tlo, thi, grid)
    b2c, b2h = (bl + bh) // 2, (bh - bl) // 2
    lo_s = slo if slo * slo >= tlo * SC else isqrt_floor(tlo * SC)
    hi_s = shi if shi * shi <= thi * SC else isqrt_ceil(thi * SC)
    elo_box, ehi_box = csE[2] - hsE[2], csE[2] + hsE[2]
    el, eh = grid_cover(max(lo_s, elo_box), min(hi_s, ehi_box), elo_box, ehi_box, grid)
    e2c, e2h = (el + eh) // 2, (eh - el) // 2
    B, E = rel(affdata(csB, hsB, csJ + [b2c], hsJ + [b2h])), rel(affdata(csE, hsE, csJ + [e2c], hsJ + [e2h]))
    return ('def CSJ : List ℤ := %s\n' % ilist(csJ), 'def HSJ : List ℕ := %s\n' % ilist(hsJ), 'def PHI : List ℤ := [%s * %s - 2 ^ 60 * %s, 2 * %s * %d, %d * %d]\n' % (ilit(e2c), ilit(e2c), ilit(b2c), ilit(e2c), e2h, e2h, e2h),
            'CSJ HSJ %s %d %s %d %s %s ' % (ilit(b2c), b2h, ilit(e2c), e2h, B, E))
