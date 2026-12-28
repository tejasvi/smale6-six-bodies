"""As version 2, with a tangent step before each Newton step."""
#!/usr/bin/env python3
import os
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v2 as V2  # noqa: E402
FD = V2.FD
FALLBACK = os.environ.get("COL_SEED_FALLBACK", "0") == "1"


def newton_count(z, x2, x3, iters=8):
    return V2.newton_count(z, x2, x3, iters=iters)


def tangent(z, x2, x3, d):
    """dz along the parameter direction d = (dx2, dx3): -J^-1 (dF/dx2 dx2 + dF/dx3 dx3), central differences."""
    e = 1e-7
    Fp, J = FD.fdef_point(z, x2 + e * d[0], x3 + e * d[1])
    Fm, _ = FD.fdef_point(z, x2 - e * d[0], x3 - e * d[1])
    _, J0 = FD.fdef_point(z, x2, x3)
    try:
        return -np.linalg.solve(J0, (Fp - Fm) / (2 * e))
    except np.linalg.LinAlgError:
        return np.zeros_like(z)


def continue_root(z, p0, p1, hmin=2.0 ** -40):
    p0 = np.array(p0, dtype=float)
    p1 = np.array(p1, dtype=float)
    dp = p1 - p0
    if np.max(np.abs(dp)) == 0.0:
        zz, ok = newton_count(z, p1[0], p1[1])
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
        tg = tangent(z, pt[0], pt[1], dp)
        pa = p0 + (t + h) * dp
        pm = p0 + (t + h / 2) * dp
        zf, okf = newton_count(z + h * tg, pa[0], pa[1])
        good = okf
        if good:
            zm, okm = newton_count(z + (h / 2) * tg, pm[0], pm[1])
            if okm:
                tg2 = tangent(zm, pm[0], pm[1], dp)
                zh, okh = newton_count(zm + (h / 2) * tg2, pa[0], pa[1])
            else:
                okh = False
            good = okm and okh and np.max(np.abs(zh - zf)) <= 1e-9 * (1 + np.max(np.abs(zf)))
        V2.STAT["steps"] += 1
        if good:
            t += h
            z = zf
            h = min(2 * h, 0.5)
        else:
            h /= 2
            if h < hmin:
                V2.STAT["fails"] += 1
                if FALLBACK:
                    zz = FD.newton_fdef(z.copy(), p1[0], p1[1])
                    return zz
                return None
    return z


V2.continue_root = continue_root
if __name__ == "__main__":
    V2.main()
