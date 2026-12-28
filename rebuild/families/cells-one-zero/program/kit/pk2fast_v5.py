"""pk2fast_v4 with relative residuals: the residual of a row is divided by the size of the row.  The limits serve only to refuse a wrong start; the certificate is checked exactly."""
import numpy as np
from pk2fast_v4 import *
import pk2fast_v4 as _V4


class Kernel(_V4.Kernel):
    def newton(s, Xb, Pm, its=30, tol=1e-15):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm); d = np.linalg.solve(J, f[..., None])[..., 0]; Xb = Xb - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(Xb), 1))): break
            if not np.all(np.isfinite(Xb)): break
        f, J = s.FJ(Xb, Pm); z = np.maximum(1., np.max(np.abs(J) * np.abs(Xb)[:, None, :], 2)); return Xb, np.max(np.abs(f) / z, 1), J
