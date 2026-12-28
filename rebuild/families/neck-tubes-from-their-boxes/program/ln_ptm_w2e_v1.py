#!/usr/bin/env python3
"""ln_ptm_w2e_v1.py: weights x.. = e^2, w = e^-6 / Wi) on the
STANDARD LN pins (pv0 = e, pv1 = s = q^4, pv2 = v;
  prog_U_w2e() = ln_ptm_v2.prog_U() (the LN U kind);  prog_F_w2e(): U3 = i U2 + G V3, rows fam_corner_v1.rows_W2 on V = {g = e (k = 1), Q12 = s^3, m2, m3, U2, U3, X, Y, C12, C13, C23, Wi};
  box_pins_w2e = ln_ptm_v2.box_pins, base_outs_w2e = prog_base_outs (captured at import)."""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'lnc'))
import ln_ptm_v2 as LN2  # noqa: E402
import fam_corner_v1 as FC  # noqa: E402



def prog_U_w2e():
    return LN2.prog_U()


def prog_F_w2e(ch='W2'):
    assert ch == 'W2', ch
    P = LN2.Prog()
    Bq = LN2.base_trace(P)
    U2, V3 = LN2.pv(P, 3), LN2.pv(P, 4)
    Z = [LN2.fv(P, j) for j in range(6)]
    U3 = Bq['iu'] * U2 + Bq['G'] * V3
    Q12 = Bq['s2'] * Bq['s']
    V = dict(g=Bq['e'], Q12=Q12, m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1], C12=Z[2], C13=Z[3], C23=Z[4], Wi=Z[5])
    rows = FC.rows_W2(V)
    assert len(rows) == 6 and all(hasattr(x, 'i') for x in rows), ch
    return P.nodes, [x.i for x in rows]


box_pins_w2e = LN2.box_pins
_LN_BASE_OUTS = LN2.prog_base_outs          # captured at import: rec_any_v1 patches LN.prog_base_outs


def base_outs_w2e(names):
    return _LN_BASE_OUTS(names)


if __name__ == '__main__':
    LN2.set_sc(96)
    FU, OU = prog_U_w2e()
    print('U_LN: FP %d nodes' % len(FU), flush=True)
    F2, O2 = prog_F_w2e('W2')
    print('W2: FP %d nodes (rows %d)' % (len(F2), len(O2)), flush=True)
