"""numbers_of_parts.py: the long numbers of the K and P files.

One number packs one record: the certificate that a parent, a box over a rectangle, has over one of the S x S parts of this rectangle. It holds 159
fields of w1 bits (0, centre and half widths of the part, the polynomials of the 14 centres, the 14 radii) and behind them 588 fields of w2 bits (the
approximate inverse and its two derivatives), each moved up by half its range so that nothing is negative.
The record itself is calculated by corner_polyc_v4.py. The last digits of its approximate inverse once came from the linear algebra library of numpy and
hung on the kind of processor; plain_matrix.py writes out both kinds, and data/families.tsv says which one a family needs."""
import corner_polyc_v4 as C
import plain_matrix

mp = C.mp
SC, N = C.SC, C.N
MONO = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
CHARTS = {}


def kind(name):
    """the kind of the last digits: SkylakeX or Haswell"""
    plain_matrix.SKY = {'SkylakeX': True, 'Haswell': False}[name]


def pack(fields, w, base=0):
    r = 0
    for i, v in enumerate(fields):
        u = int(v) + (1 << (w - 1))
        if not 0 <= u < 1 << w:
            raise ValueError('a field is too wide')
        r |= u << (base + w * i)
    return r


class Start:
    """what the parts of one parent share: the solution at the centre and its Taylor polynomial of the given degree"""

    def __init__(self, line, degree):
        """line: the fields of the parent in data/parents.tsv.zst from the seventh on"""
        pc, h, chart, cr, ci, v, rr, ri = line
        ints = lambda t: [int(x) for x in t.split(',')]
        self.pc, self.h, cr, ci = ints(pc), ints(h), ints(cr), ints(ci)
        chart = None if chart == '-' else int(chart)
        if chart not in CHARTS:
            CHARTS[chart] = C.NChart(chart)
        self.chart, self.degree = CHARTS[chart], degree
        x = [mp.mpc(mp.mpf(cr[j]) / SC, mp.mpf(ci[j]) / SC) for j in range(N)]
        p = (mp.mpf(self.pc[0]) / SC, mp.mpf(self.pc[1]) / SC)
        x = self.chart.refine(x, p[0], p[1])
        self.root = C.taylor_root(self.chart, x, p, degree)

    def number(self, s, j, w1, w2):
        """the packed record over part j of s x s"""
        pc, h = self.pc, self.h
        a, b, c, d = pc[0] - h[0], pc[0] + h[0], pc[1] - h[1], pc[1] + h[1]
        ex = [a + i * (b - a) // s for i in range(s)] + [b]
        ey = [c + i * (d - c) // s for i in range(s)] + [d]
        k, l = divmod(j, s)
        centre = [(ex[k] + ex[k + 1]) // 2, (ey[l] + ey[l + 1]) // 2]
        half = [ex[k + 1] - centre[0], ey[l + 1] - centre[1]]
        q = (mp.mpf(centre[0] - pc[0]) / SC, mp.mpf(centre[1] - pc[1]) / SC)
        ok, poly, rad, _, y, y1 = C.certify_sub(self.chart, C.peval(self.root, q), centre, half, self.degree)
        if not ok:
            raise ValueError('no record over this part')
        first = [0] + centre + half + [p.get(m, 0) for p in poly for m in MONO] + list(rad)
        second = [v >> 40 if v >= 0 else -(-v >> 40) for m in [y] + list(y1) for row in m for v in map(int, row)]
        return pack(first, w1) | pack(second, w2, 159 * w1)
