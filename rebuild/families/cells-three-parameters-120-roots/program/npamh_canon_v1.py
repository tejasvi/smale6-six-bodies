#!/usr/bin/env python3
"""npamh_canon_v1.py: the radii of a record for the check with collected terms.
canon_tune(D4, rows, Q) searches the radii again as npa_kt4_core_v1.build does, with centre, slopes and matrices kept. The part of the bound
that does not depend on the radii comes from kt43c_twin_v2.py (rows evaluated plainly, like terms collected once after the sum), so that
Lean's check HKD.P43C.ellOK4PPE holds for the result. Returns {'ok', 'rR', 'rI', 'ell', 'worst'}; ok means ell < r in every row."""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import kt43c_twin_v2 as KC  # noqa: E402
import numpy as np  # noqa: E402

SC = KC.SC
T2 = KC.T2
GA = KC.GA


def d3(D4, rows, Q):
    """the k = 3 record of an npa_kt4_core_v1 D4 record (dummy parameter 3 dropped), rows shifted by Q (unknowns at var 3 + j)"""
    assert D4['k'] == 4 and D4['h'][3] == 0 and D4['pc'][3] == 0
    Qt = [KC.tup(q) for q in Q]
    n = D4['n']
    F = [KC.sh3q(KC.tup(r), Qt) for r in rows]
    return {'k': 3, 'n': n, 'F': F, 'pc': D4['pc'][:3], 'h': D4['h'][:3], 'cR': D4['cR'], 'cI': D4['cI'],
            'V': [row[:3] for row in D4['V']], 'rR': list(D4['rR']), 'rI': list(D4['rI']), 'Y': D4['Y'], 'Y1': D4['Y1'][:3]}


def canon_tune(D4, rows, Q):
    D = d3(D4, rows, Q)
    n = D['n']
    m2 = 2 * n
    slopes = [[GA.slope3(D['F'][i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
    D['rR'], D['rI'] = [0] * n, [0] * n
    _, Mm0 = T2.parts(D, slopes)
    yq = KC.rowq(D, Mm0, True, rows_canon=False)
    assert all(y % SC == 0 for y in yq)
    yfm = [y // SC for y in yq]

    def rowq_at(r):
        D['rR'], D['rI'] = r[:n], r[n:]
        _, Mm = T2.parts(D, slopes)
        return [yfm[a] * SC + sum(Mm[a][b] * r[b] for b in range(m2)) for a in range(m2)], Mm

    def ratio(rq, r):
        return max(min(rq[a] * 10 ** 6 // max(r[a] * SC, 1), 10 ** 30) / 10 ** 6 for a in range(m2))
    ok, best, rq, r = False, None, None, None
    for mg in (1.3, 1.05, 2.0):
        r = [max(2 * yfm[a], 1) for a in range(m2)]
        for it in range(12):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            Mf = np.array([[Mm[a][b] / SC for b in range(m2)] for a in range(m2)])
            rho = float(np.max(np.abs(np.linalg.eigvals(Mf))))
            if not np.isfinite(rho) or rho >= 0.999:
                break
            try:
                rn = np.linalg.solve(np.eye(m2) - Mf, mg * np.array([yfm[a] / SC for a in range(m2)]) + 1e-30)
            except np.linalg.LinAlgError:
                break
            if not np.all(np.isfinite(rn)) or np.any(rn <= 0):
                break
            r = [max(int(rn[a] * SC) + 1, 1) for a in range(m2)]
        if ok:
            break
    if not ok:
        r = [max(yfm[a], 1) for a in range(m2)]
        r0 = max(r)
        for it in range(80):
            rq, Mm = rowq_at(r)
            w = ratio(rq, r)
            if best is None or w < best[0]:
                best = (w, list(r), rq)
            if all(rq[a] < r[a] * SC for a in range(m2)):
                ok = True
                break
            rn = [max(r[a], (105 * rq[a]) // (100 * SC) + 1) for a in range(m2)]
            if max(rn) > 10 ** 8 * r0 or rn == r:
                break
            r = rn
    if ok:
        worst = ratio(rq, r)
    else:
        worst, r, rq = best
    D['rR'], D['rI'] = r[:n], r[n:]
    _, Mm = T2.parts(D, slopes)
    e = KC.rowq(D, Mm, True, rows_canon=False)
    ell = [KC.cdiv(x, SC) for x in e]
    okc = bool(ok and all(ell[a] < r[a] for a in range(m2)) and all(x > 0 for x in r))
    return {'ok': okc, 'rR': list(r[:n]), 'rI': list(r[n:]), 'ell': ell, 'worst': worst}
