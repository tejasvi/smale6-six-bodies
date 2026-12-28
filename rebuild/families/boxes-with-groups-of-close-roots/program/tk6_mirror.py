"""tk6_mirror.py: the functions of tra2_mirror over Taylor models of order 6 (TRA1/K6)."""
import sys
import tk_mirror as TK
from tra2_mirror import (pt_add, pt_neg, pt_sub, pt_conj, pt_mul, pt_mod, pt_inv, pt_ofNat, pt_smul, cdivP, lsAdd, lsNeg, lsMul,
                         lsScale, lsBound)
from tra1_mirror import cb_up, cb_lo2, ndiv, nsub

KC = 6
PT0 = (0, 0, 0, 0)
D0 = (0, 0, [])


def cbRad(P, D, f): return TK.cbRad(P, D, f)
def cen(f): return TK.cen(f)


