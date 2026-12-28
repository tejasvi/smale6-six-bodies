#!/usr/bin/env python3
""
import math

from diag_lib_v3 import (E0_STRIP, E0_THR, EXCL_FILE, NAMES, S3_E1, S3_E4, S3_RATIO, S3_X2MIN, TUBE_THR, a2_double_rel,  # noqa: F401
                         all_points, diag_root, e_in_strip, excl_match, load_excl, s3_skip)

E0A_SKIP = 0.9
E0B_SKIP = 0.2
SIG_THR = 9.0 / 16.0 * 1.1


def branch_rules(G, cls, i2, i3, js, s_of_js, cw=0.04):
    l2c, l3c = (i2 + 0.5) * cw, (i3 + 0.5) * cw
    sc = s_of_js(js + 0.5)

    def a2s(l2, l3, s):
        return [complex(z) for z in G.BK.quartic_roots(math.exp(l2), math.exp(l3), G.BK.class_weights(cls, G.beta_of_s(s)))]

    ctr = sorted(a2s(l2c, l3c, sc), key=lambda z: (round(z.real, 9), z.imag))
    nb = len(ctr)
    mx = [dict(x2=0.0, rx2=0.0, t2=0.0, t3=0.0, x2min=float('inf'), s3max=0.0, sigmin=float('inf')) for _ in range(nb)]

    def upd(b, z, r2, r3):
        x2 = 1 / z ** 2
        x3 = -(1 + r2 * x2) / r3
        m = mx[b]
        ax2 = abs(x2)
        m['x2'] = max(m['x2'], ax2)
        m['rx2'] = max(m['rx2'], (r2 + r3) * ax2)
        m['t2'] = max(m['t2'], abs(1 - x2))
        m['t3'] = max(m['t3'], abs(1 - x3))
        m['x2min'] = min(m['x2min'], ax2)
        m['s3max'] = max(m['s3max'], ((1 + r3) / r2) ** 2 / (0.1296 * ax2 ** 2) if ax2 > 0 else float('inf'))
        m['sigmin'] = min(m['sigmin'], abs(1 + (r2 + r3) * x2))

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
        elif m['x2'] <= E0_THR and m['sigmin'] <= SIG_THR:
            rules.append('e0sig')
        elif m['x2'] <= E0_THR and m['rx2'] < E0_STRIP:
            rules.append('e0A')
        elif m['x2'] <= E0_THR:
            rules.append('e0B')
        elif m['x2min'] >= S3_X2MIN:
            rules.append('s3region')
        else:
            rules.append('full')
    return rules, [{k: (round(v, 4) if math.isfinite(v) else str(v)) for k, v in m.items()} for m in mx]


def e0_root_skip(rule, e):
    ""
    ae = abs(e)
    if rule == 'e0A':
        return ae <= E0A_SKIP
    if rule == 'e0B':
        return ae <= E0B_SKIP
    return False
