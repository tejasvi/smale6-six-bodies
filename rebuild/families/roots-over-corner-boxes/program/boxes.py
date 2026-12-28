"""boxes.py: boxes of the certificates of a tree, whole numbers at scale 2^80.

The tree cuts the chart box of a corner box: first parameter sig4^(4/k), second -mt, third v4.  With k = 6 a cut of the first parameter is the cube root of a square, no whole number;
the tree holds one of its two neighbours, the boxes take the lower one on their left side and the upper one on their right side."""
from math import isqrt

import r6p_text as T

SC = T.SC


def neighbours(m):
    """(floor, ceiling) of the exact cut next to m: the cut is y^(2/3) with a short binary fraction y"""
    y = ((isqrt(m ** 3 // SC) + (1 << 39)) >> 40) << 40
    return T.icbrt_floor(y * y * SC), T.icbrt_ceil(y * y * SC)


def spans(r):
    """{number of the leaf: (lo, hi)}: box around all places of the leaf in the tree of the record r"""
    k = T.KEXP[r['tag'][2:]]
    lo, hi = T.chart_of_base(k, *r['box'])
    out, st = {}, [(r['tree'], tuple(lo), tuple(hi))]
    while st:
        t, a, b = st.pop()
        if t[0] == 'cert':
            if t[1] in out:
                p, q = out[t[1]]
                a, b = tuple(map(min, p, a)), tuple(map(max, q, b))
            out[t[1]] = a, b
        elif t[0] == 'node':
            d, m = t[1], t[2]
            left, right = neighbours(m) if k == 6 and d == 0 else (m, m)
            st.append((t[4], a[:d] + (left,) + a[d + 1:], b))
            st.append((t[3], a, b[:d] + (right,) + b[d + 1:]))
    return out


def certificate_box(lo, hi):
    """(pc, h): centre and half widths, margin one part in 10,000"""
    pc = [(lo[t] + hi[t]) // 2 for t in range(3)]
    h = [max(pc[t] - lo[t], hi[t] - pc[t]) for t in range(3)]
    return pc, [v + v // 10000 + 1 for v in h]
