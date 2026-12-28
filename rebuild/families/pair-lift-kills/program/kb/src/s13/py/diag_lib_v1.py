#!/usr/bin/env python3
""
import math

import mpmath as mp
import numpy as np

NAMES = ['a2', 'e', 'd35', 'r12', 'r13', 'r23']


def factored(chF, x):
    return np.array([complex(v) for v in chF.from_plain([mp.mpc(z) for z in x])], dtype=complex)


def all_points(G, cls, r2, r3, sc, chF):
    roots, _ = G.roots_at(cls, r2, r3, sc)
    return [(rt, factored(chF, G.plain(rt)), factored(chF, G.neg_plain(rt and G.plain(rt)))) for rt in roots]


def diag_root(G, cs, cls, cell, par0, rt, pts, cfg, box_of_quarter):
    chF = cs.get('factored')[0]
    r2, r3 = float(par0[0]), float(par0[1])
    a2, e, d35 = rt['a2'], rt['e'], rt['d35']
    x2 = 1 / a2 ** 2
    x3 = -(1 + r2 * x2) / r3
    estar = -x2 / r2
    X = factored(chF, G.plain(rt))
    Xn = factored(chF, G.neg_plain(G.plain(rt)))
    best = None
    for rt2, Y, Yn in pts:
        same = rt2['br'] == rt['br'] and abs(rt2['e'] - e) < 1e-12 and abs(rt2['d35'] - d35) < 1e-12
        for tag, Z in (('plain', Y), ('negD', Yn)):
            if same:
                continue
            dvec = np.abs(X - Z)
            dist = float(np.max(dvec))
            if best is None or dist < best[0]:
                best = (dist, rt2['br'], tag, dvec)
    near = None
    if best is not None:
        dist, brn, tagn, dvec = best
        mn = float(np.min(dvec))
        near = dict(dist=dist, br=brn, img=tagn, diffs={NAMES[j]: float(dvec[j]) for j in range(6)},
                    close=[NAMES[j] for j in range(6) if dvec[j] <= 2 * mn + 1e-12 or dvec[j] < 0.05])
    fr = {}
    for cid in dict.fromkeys(G.chart_candidates(rt, par0, cls) + ['factored', 'huge']):
        ch = cs.get(cid)[0]
        try:
            X0 = np.array([complex(z) for z in G.refine(ch, G.to_chart(cid, ch, [mp.mpc(z) for z in G.plain(rt)], par0), par0)])
            ok, ratio, _ = G.fcheck(cs, cid, X0, par0, box_of_quarter, cfg)
            fr[cid] = round(ratio, 3) if ratio < 1e9 else 'inf'
        except Exception as ex:  # noqa: BLE001
            fr[cid] = 'err ' + repr(ex)[:40]
    pf = [float(v) for v in par0]
    try:
        J = G._cmat(chF.fJn(*pf, *X), (6, 6))
        Pm = G._cmat(chF.fPn(*pf, *X), (6, 3))
        dz = -np.linalg.solve(J, Pm)
        dz[:, 0] *= pf[0]
        dz[:, 1] *= pf[1]
        sv = np.linalg.svd(J, compute_uv=False)
        dzdp = [float(np.max(np.abs(dz[:, t]))) for t in range(3)]
        jsv = [float(sv[0]), float(sv[-1])]
    except Exception:  # noqa: BLE001
        dzdp, jsv = None, None
    return dict(abs_e_over_a2=abs(e / a2), abs_x2_m1=abs(x2 - 1), abs_x3_m1=abs(x3 - 1), flag_x2tube=abs(x2 - 1) < 0.2,
                flag_x3tube=abs(x3 - 1) < 0.2, abs_d35=abs(d35), abs_e_m_estar=abs(e - estar), nearest=near,
                own_negD_dist=float(np.max(np.abs(X - Xn))), float_ratio_quarter=fr, dzdp_max=dzdp, J_sv=jsv)


def e0_skip_branches(G, cls, i2, i3, js, s_of_js, cw=0.04, thr=0.036):
    """branches (indices in the cell-centre sort order) whose |x2| <= thr at all 8 corners and the centre."""
    l2c, l3c = (i2 + 0.5) * cw, (i3 + 0.5) * cw
    sc = s_of_js(js + 0.5)
    def a2s(l2, l3, s):
        return [complex(z) for z in G.BK.quartic_roots(math.exp(l2), math.exp(l3), G.BK.class_weights(cls, G.beta_of_s(s)))]
    ctr = sorted(a2s(l2c, l3c, sc), key=lambda z: (round(z.real, 9), z.imag))
    mx = [abs(1 / z ** 2) for z in ctr]
    for d2 in (0, 1):
        for d3 in (0, 1):
            for ds in (0, 1):
                pts = a2s((i2 + d2) * cw, (i3 + d3) * cw, s_of_js(js + ds))
                for b, z0 in enumerate(ctr):
                    z = min(pts, key=lambda w: abs(w - z0))
                    mx[b] = max(mx[b], abs(1 / z ** 2))
    return [b for b in range(len(ctr)) if mx[b] <= thr], mx
