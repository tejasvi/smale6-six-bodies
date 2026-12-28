"""As version 4, with a bound on each step, so that the path cannot jump to another solution."""
#!/usr/bin/env python3
import os
import sys
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import colpair_tree_v4 as V4  # noqa: E402
V3c, V2, FD = V4.V3c, V4.V2, V4.FD
FALLBACK = os.environ.get("COL_SEED_FALLBACK", "0") == "1"
CORR_ABS = float(os.environ.get("COL_CORR_ABS", "1e-3"))
HMAX = float(os.environ.get("COL_HMAX", "0.5"))   # max continuation step (fraction of the segment); contexp3 validated 1/8


def step_ok(z, zp, zn, h, tg):
    return np.max(np.abs(zn - zp)) <= min(CORR_ABS, 0.5 * h * np.max(np.abs(tg)) + 1e-12)


def continue_root(z, p0, p1, hmin=2.0 ** -44):
    p0 = np.array(p0, dtype=float)
    p1 = np.array(p1, dtype=float)
    dp = p1 - p0
    if np.max(np.abs(dp)) == 0.0:
        zz, ok = V4.newton_ic(z, p1[0], p1[1])
        return zz if ok else None
    t, h = 0.0, HMAX
    z = z.copy()
    nloc = 0
    while t < 1.0:
        nloc += 1
        if nloc > 400000:
            V2.STAT["fails"] += 1
            return FD.newton_fdef(z.copy(), p1[0], p1[1]) if FALLBACK else None
        h = min(h, 1.0 - t)
        pt = p0 + t * dp
        tg = V3c.tangent(z, pt[0], pt[1], dp)
        pa = p0 + (t + h) * dp
        pm = p0 + (t + h / 2) * dp
        zp = z + h * tg
        zf, okf = V4.newton_ic(zp, pa[0], pa[1])
        good = okf and step_ok(z, zp, zf, h, tg)
        if good:
            zpm = z + (h / 2) * tg
            zm, okm = V4.newton_ic(zpm, pm[0], pm[1])
            good = okm and step_ok(z, zpm, zm, h / 2, tg)
            if good:
                tg2 = V3c.tangent(zm, pm[0], pm[1], dp)
                zph = zm + (h / 2) * tg2
                zh, okh = V4.newton_ic(zph, pa[0], pa[1])
                good = okh and step_ok(zm, zph, zh, h / 2, tg2) and np.max(np.abs(zh - zf)) <= 1e-7 * (1 + np.max(np.abs(zf)))
        V2.STAT["steps"] += 1
        if good:
            t += h
            z = zf
            h = min(2 * h, HMAX)
        else:
            h /= 2
            if h < hmin:
                V2.STAT["fails"] += 1
                return FD.newton_fdef(z.copy(), p1[0], p1[1]) if FALLBACK else None
    return z


V2.continue_root = continue_root
V3c.continue_root = continue_root
V4.continue_root = continue_root
if __name__ == "__main__":
    V2.main()
