#!/usr/bin/env python3
"""ln_ptm_ses_v1.py: PTM programs of the chart S with the atlas weights e^2 q^4 (Ses, rows fam_ses_v1 of
ses_codegen_v1) on the STANDARD LN pins (pv0 = e, pv1 = s = q^4, pv2 = v;
(ln_ptm_v2.base_trace, unchanged):
  prog_U_ses():   = ln_ptm_v2.prog_U() (the LN U kind, rows Q', B');
  prog_F_ses(ch): F kind Ses: U3 = i U2 + G V3, rows fam_ses_v1.rows_Ses on V = {g = e, s = s_LN, m2, m3, U2, U3, X, Y, C12, C13, C23, Wi}
                  (the emitted ring-op rows are used directly: 6 short rows);
  box_pins_ses = ln_ptm_v2.box_pins (LN boxes [[ea, eb, ek], [qa, qb, qk], [vc, vh, vk]], s = q^4), base_outs_ses = prog_base_outs."""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import ln_ptm_v2 as LN2  # noqa: E402
import fam_ses_v1 as FS  # noqa: E402



def prog_U_ses():
    return LN2.prog_U()


def prog_F_ses(ch='Ses'):
    assert ch == 'Ses', ch
    P = LN2.Prog()
    Bq = LN2.base_trace(P)
    U2, V3 = LN2.pv(P, 3), LN2.pv(P, 4)
    Z = [LN2.fv(P, j) for j in range(6)]
    U3 = Bq['iu'] * U2 + Bq['G'] * V3
    V = dict(g=Bq['e'], s=Bq['s'], m2=Bq['m2'], m3=Bq['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1], C12=Z[2], C13=Z[3], C23=Z[4], Wi=Z[5])
    rows = FS.rows_Ses(V)
    assert len(rows) == 6 and all(hasattr(x, 'i') for x in rows), ch
    return P.nodes, [x.i for x in rows]


box_pins_ses = LN2.box_pins
_LN_BASE_OUTS = LN2.prog_base_outs          # captured at import: rec_any_v1 patches LN.prog_base_outs to base_outs_ses


def base_outs_ses(names):
    return _LN_BASE_OUTS(names)


if __name__ == '__main__':
    LN2.set_sc(96)
    FU, OU = prog_U_ses()
    print('U_LN: FP %d nodes' % len(FU), flush=True)
    F2, O2 = prog_F_ses('Ses')
    print('Ses: FP %d nodes (rows %d)' % (len(F2), len(O2)), flush=True)
