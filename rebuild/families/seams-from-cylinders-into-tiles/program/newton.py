"""Newton steps for six of the seven equations, one unknown held fixed, in double precision."""
import linear
import numpy as np
import values as E


def newton6(ch, z_init, x, s, dr, dc, z_dc_val):
    keep_r = [r for r in range(7) if r != dr]
    keep_c = [c for c in range(7) if c != dc]
    z = np.array(z_init, dtype=np.complex128)
    z[dc] = z_dc_val
    for _ in range(15):
        F, J, _ = E.fj_float(ch, z, (x, s))
        if np.max(np.abs(F[keep_r])) < 1e-13:
            return (z, True)
        try:
            dz6 = np.array(linear.solve(J[np.ix_(keep_r, keep_c)].tolist(), (-F[keep_r]).tolist(), linear.FORM))
        except ZeroDivisionError:
            return (z, False)
        z[keep_c] += dz6
        if np.max(np.abs(dz6)) < 1e-13:
            F2, _, _ = E.fj_float(ch, z, (x, s))
            return (z, np.max(np.abs(F2[keep_r])) < 1e-11)
    F2, _, _ = E.fj_float(ch, z, (x, s))
    return (z, np.max(np.abs(F2[keep_r])) < 1e-11)
