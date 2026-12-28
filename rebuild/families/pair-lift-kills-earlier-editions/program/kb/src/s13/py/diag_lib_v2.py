#!/usr/bin/env python3
""
import math

from diag_lib_v1 import NAMES, all_points, diag_root, e0_skip_branches, factored  # noqa: F401

TUBE_THR = 0.144

# and pole-family roots) were certified 'full' and every root deferred (B8_8 / B9_9, 450 s per cell); the assembly checks coverage.
E0_THR = 0.04
E0_STRIP = 0.36

E_LO, E_HI = 0.25, 1.0


def branch_rules(G, cls, i2, i3, js, s_of_js, cw=0.04):
    """returns (rules, info): rules[b] in {'tube_x2', 'tube_x3', 'e0skip', 'e0partial', 'full'} for b in the centre sort order;
    info[b] = sampled maxima dict(x2=max|x2|, rx2=max (rho2 + rho3)|x2|, t2=max|1 - x2|, t3=max|1 - x3|)."""
    l2c, l3c = (i2 + 0.5) * cw, (i3 + 0.5) * cw
    sc = s_of_js(js + 0.5)

    def a2s(l2, l3, s):
        return [complex(z) for z in G.BK.quartic_roots(math.exp(l2), math.exp(l3), G.BK.class_weights(cls, G.beta_of_s(s)))]

    ctr = sorted(a2s(l2c, l3c, sc), key=lambda z: (round(z.real, 9), z.imag))
    nb = len(ctr)
    mx = [dict(x2=0.0, rx2=0.0, t2=0.0, t3=0.0) for _ in range(nb)]

    def upd(b, z, r2, r3):
        x2 = 1 / z ** 2
        x3 = -(1 + r2 * x2) / r3
        m = mx[b]
        m['x2'] = max(m['x2'], abs(x2))
        m['rx2'] = max(m['rx2'], (r2 + r3) * abs(x2))
        m['t2'] = max(m['t2'], abs(1 - x2))
        m['t3'] = max(m['t3'], abs(1 - x3))

    for b, z in enumerate(ctr):
        upd(b, z, math.exp(l2c), math.exp(l3c))
    for d2 in (0, 1):
        for d3 in (0, 1):
            for ds in (0, 1):
                l2, l3 = (i2 + d2) * cw, (i3 + d3) * cw
                pts = a2s(l2, l3, s_of_js(js + ds))
                for b, z0 in enumerate(ctr):
                    z = min(pts, key=lambda w: abs(w - z0))
                    upd(b, z, math.exp(l2), math.exp(l3))
    rules = []
    for b in range(nb):
        m = mx[b]
        if m['t2'] <= TUBE_THR:
            rules.append('tube_x2')
        elif m['t3'] <= TUBE_THR:
            rules.append('tube_x3')
        elif m['x2'] <= E0_THR and m['rx2'] < E0_STRIP:
            rules.append('e0skip')
        elif m['x2'] <= E0_THR:
            rules.append('e0partial')
        else:
            rules.append('full')
    return rules, [{k: round(v, 4) for k, v in m.items()} for m in mx]


def e_in_strip(e):
    return E_LO < abs(e) <= E_HI
