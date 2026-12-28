""
import math, os
LIM = 2. ** 12


def on(D):
    if os.environ.get('SCALEON', '1') == '0' or getattr(D, '_scale_on', False): return False
    old = D.fit_

    def fit_(j, v, bx, om, und=False):
        r = old(j, v, bx, om, und)
        if r is None or r[1] is None or r[1][1] == -2: return r
        c4 = list(r[0]); pc, h = bx; m = max([abs(c4[0])] + [abs(c4[i + 1]) * (abs(pc[i]) + abs(h[i])) for i in range(3)])
        if m > LIM * 2 ** 10: k = 2. ** -math.ceil(math.log2(m / LIM)); c4 = [x * k for x in c4]
        return (c4,) + tuple(r[1:])
    D.fit_ = fit_; D._scale_on = True; return True
