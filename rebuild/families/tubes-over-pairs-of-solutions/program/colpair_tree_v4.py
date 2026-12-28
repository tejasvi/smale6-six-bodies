"""As version 3, with a Newton step that also works for badly conditioned solutions."""
#!/usr/bin/env python3
import os
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v3 as V3c  # noqa: E402
V2 = V3c.V2
FD = V2.FD
FALLBACK = os.environ.get("COL_SEED_FALLBACK", "0") == "1"


def newton_ic(z, x2, x3, iters=10):
    """Fdef Newton tolerant of ill-conditioning: returns (z, converged)."""
    z = z.copy()
    for it in range(iters):
        F, J = FD.fdef_point(z, x2, x3)
        try:
            dz = np.linalg.solve(J, F)
        except np.linalg.LinAlgError:
            return z, False
        z = z - dz
        if not np.all(np.isfinite(z)):
            return z, False
        nz = 1 + np.max(np.abs(z))
        ndz = np.max(np.abs(dz))
        if ndz <= 1e-11 * nz:
            return z, True
        if it >= 1 and ndz <= 1e-7 * nz:
            F2, _ = FD.fdef_point(z, x2, x3)
            if np.max(np.abs(F2)) <= 1e-12:
                return z, True
    return z, False


def continue_root(z, p0, p1, hmin=2.0 ** -40):
    p0 = np.array(p0, dtype=float)
    p1 = np.array(p1, dtype=float)
    dp = p1 - p0
    if np.max(np.abs(dp)) == 0.0:
        zz, ok = newton_ic(z, p1[0], p1[1])
        return zz if ok else None
    t, h = 0.0, 0.5
    z = z.copy()
    nloc = 0
    while t < 1.0:
        nloc += 1
        if nloc > 200000:
            V2.STAT["fails"] += 1
            return FD.newton_fdef(z.copy(), p1[0], p1[1]) if FALLBACK else None
        h = min(h, 1.0 - t)
        pt = p0 + t * dp
        tg = V3c.tangent(z, pt[0], pt[1], dp)
        pa = p0 + (t + h) * dp
        pm = p0 + (t + h / 2) * dp
        zf, okf = newton_ic(z + h * tg, pa[0], pa[1])
        good = okf
        if good:
            zm, okm = newton_ic(z + (h / 2) * tg, pm[0], pm[1])
            if okm:
                tg2 = V3c.tangent(zm, pm[0], pm[1], dp)
                zh, okh = newton_ic(zm + (h / 2) * tg2, pa[0], pa[1])
            else:
                okh = False
            good = okm and okh and np.max(np.abs(zh - zf)) <= 1e-7 * (1 + np.max(np.abs(zf)))
        V2.STAT["steps"] += 1
        if good:
            t += h
            z = zf
            h = min(2 * h, 0.5)
        else:
            h /= 2
            if h < hmin:
                V2.STAT["fails"] += 1
                return FD.newton_fdef(z.copy(), p1[0], p1[1]) if FALLBACK else None
    return z


V2.continue_root = continue_root
V3c.continue_root = continue_root
if __name__ == "__main__":
    V2.main()
