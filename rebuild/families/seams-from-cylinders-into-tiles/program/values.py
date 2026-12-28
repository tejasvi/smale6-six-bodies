"""Values and derivatives of the equations in double precision."""
import numpy as np
import equations as CC
IUF = 1j
RATF = lambda p, q: p / q
FJ = {'Cmm': CC.FJ_Cmm}


def fj_float(chart, z, p):
    F, J, Fp = FJ[chart](list(z), p, IUF, RATF)
    return (np.array(F, dtype=complex), np.array(J, dtype=complex).reshape(7, 7), np.array(Fp, dtype=complex).reshape(7, 2))
