"""near small D of the layer chart the Jacobian has a singular value of 1e-6 (unknown 9), and Newton with two half steps from the centre jumps to another zero at some nodes, so that good cells came out as 'inf'.
Here the two-step result is kept only if the nodes agree with the polynomial through the 27 start nodes; otherwise 8 small steps."""
import numpy as np
from pk2fast_v3 import *
import pk2fast_v3 as _V3


class Kernel(_V3.Kernel):
    def nodes(s, p0, H, x0):
        p0, H = np.array(p0, float), np.array(H, float)
        for n in (2, 8):
            Z = np.tile(x0, (27, 1)); bad = False; m0 = None
            for k in range(1, n + 1):
                Zn, r, _ = s.newton(Z, p0 + H * (k / n) * s.U27, 12, 1e-12)
                if not np.all(np.isfinite(Zn)) or np.max(r) > 1e-6: bad = True; break
                Z = Zn
            if bad: continue
            Z0 = s.Q @ (s.P27 @ Z); A = s.newton(Z0, p0 + H * s.U, 8, 1e-14)
            if not np.all(np.isfinite(A[0])) or np.max(A[1]) > 1e-6 * max(1., np.max(np.abs(A[0]))): continue
            e, m = np.max(np.abs(A[0] - Z0)), np.max(np.abs(Z0 - x0))
            if n == 8 or e <= .1 * m + 1e-9: return A
        return None
