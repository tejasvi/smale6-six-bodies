#!/usr/bin/env python3
""
import math

import numpy as np

from diag_lib_v2 import (E0_STRIP, E0_THR, E_HI, E_LO, NAMES, TUBE_THR, all_points, diag_root, e0_skip_branches, e_in_strip,  # noqa: F401
                         factored)

S3_X2MIN = 27.5
S3_RATIO = 0.9
S3_E1 = 1.2
S3_E4 = 4.4
EXCL_FILE = '@KIT@/kb/src/s21/out/thin_s_pairs_bal_v1.tsv'


def branch_rules(G, cls, i2, i3, js, s_of_js, cw=0.04):
    """as diag_lib_v2.branch_rules plus per-branch S3 data: x2min = min |x2|, s3max = max ((1 + rho3)/rho2)^2 / (0.1296 |x2|^2)."""
    l2c, l3c = (i2 + 0.5) * cw, (i3 + 0.5) * cw
    sc = s_of_js(js + 0.5)

    def a2s(l2, l3, s):
        return [complex(z) for z in G.BK.quartic_roots(math.exp(l2), math.exp(l3), G.BK.class_weights(cls, G.beta_of_s(s)))]

    ctr = sorted(a2s(l2c, l3c, sc), key=lambda z: (round(z.real, 9), z.imag))
    nb = len(ctr)
    mx = [dict(x2=0.0, rx2=0.0, t2=0.0, t3=0.0, x2min=float('inf'), s3max=0.0) for _ in range(nb)]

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
        elif m['x2min'] >= S3_X2MIN:
            rules.append('s3region')
        else:
            rules.append('full')
    return rules, [{k: (round(v, 4) if math.isfinite(v) else str(v)) for k, v in m.items()} for m in mx]


def s3_skip(e, info_b):
    """True if the root (centre e) is S3's in an s3region branch (info_b = branch_rules info for its branch)."""
    ae = abs(e)
    if ae < S3_E1:
        return False
    s3max = info_b['s3max'] if isinstance(info_b['s3max'], (int, float)) else float('inf')
    return s3max < S3_RATIO or ae >= S3_E4


def load_excl(path=EXCL_FILE):
    """{(i2, i3, js, br): [abs_e, ...]} for pair_level == strict."""
    out = {}
    try:
        with open(path) as f:
            hdr = f.readline().rstrip('\n').split('\t')
            ic, ib, ie, ip = hdr.index('cell'), hdr.index('br'), hdr.index('abs_e'), hdr.index('pair_level')
            for ln in f:
                v = ln.rstrip('\n').split('\t')
                if len(v) <= ip or v[ip] != 'strict':
                    continue
                c = tuple(int(x) for x in v[ic].split(','))
                out.setdefault((c[0], c[1], c[2], int(v[ib])), []).append(float(v[ie]))
    except OSError:
        return {}
    return out


def excl_match(excl, cell, br, e):
    lst = excl.get((cell[0], cell[1], cell[2], br))
    if not lst:
        return False
    ae = abs(e)
    return any(abs(ae - x) <= 1e-6 * (1 + ae) for x in lst)


def a2_double_rel(G, cls, r2, r3, s, a2):
    c1, c2, c3 = (complex(c) for c in G.BK.class_weights(cls, G.beta_of_s(s)))
    p = np.poly1d([c2 * r2, c1])
    p2 = p * p
    q = np.poly1d([1.0, 0.0, 0.0]) * p2 + r2 * p2 + np.poly1d([c3 * c3 * r3 ** 3, 0.0, 0.0])
    dq = q.deriv()
    co = q.coeffs[::-1]
    scale = sum(k * abs(co[k]) * abs(a2) ** (k - 1) for k in range(1, len(co)))
    return float(abs(dq(a2)) / scale) if scale > 0 else float('inf')
