"""roots.py: all roots of a polynomial of degree 60 and more at once (Aberth and Ehrlich), in place of mpmath's own solver, which was very slow on some boxes.
Some tiles were written with this solver (option solver=all-at-once); the two find the same roots in another order, and the texts keep that order."""
import math
import mpmath as mp
_plain = mp.polyroots


def starts(p_desc):
    """start points on circles whose radii are read off the sizes of the coefficients"""
    n = len(p_desc) - 1; inc = list(reversed(p_desc))
    lg = [float(mp.log10(abs(c))) if c != 0 else -1e300 for c in inc]
    hull = []
    for j in range(n + 1):
        if lg[j] < -1e299: continue
        while len(hull) >= 2 and (hull[-1][1] - hull[-2][1]) * (j - hull[-2][0]) <= (lg[j] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]): hull.pop()
        hull.append((j, lg[j]))
    z0 = []; off = 0.37
    for (j1, l1), (j2, l2) in zip(hull[:-1], hull[1:]):
        cnt = j2 - j1; r = 10 ** ((l1 - l2) / cnt)
        for i in range(cnt): ang = 2 * math.pi * i / cnt + off; z0.append(mp.mpc(r * math.cos(ang), r * math.sin(ang)))
        off += 0.71
    return z0


def improve(cd, z, maxit, tol):
    dd = [cd[i] * (len(cd) - 1 - i) for i in range(len(cd) - 1)]; m = len(z); live = [True] * m; mx = mp.mpf(1)
    for it in range(1, maxit + 1):
        mx = mp.mpf(0)
        for k in range(m):
            if not live[k]: continue
            pv = mp.polyval(cd, z[k])
            if pv == 0: live[k] = False; continue
            w = pv / mp.polyval(dd, z[k]); s = mp.fsum(1 / (z[k] - z[j]) for j in range(m) if j != k); corr = w / (1 - w * s); z[k] -= corr
            rel = abs(corr) / max(abs(z[k]), mp.mpf("1e-30"))
            if rel > mx: mx = rel
            if rel < tol: live[k] = False
        if mx < tol or not any(live): break
    return z, mx


def polyroots(coeffs, *args, **kw):
    a = dict(zip(("maxsteps", "cleanup", "extraprec", "error"), args)); a.update(kw); n = len(coeffs) - 1
    if n >= 60:
        for turn in (0, "0.21"):
            try:
                with mp.workdps(max(mp.mp.dps + int(a.get("extraprec", 10)), 320)):
                    cd = [mp.mpc(c) for c in coeffs]; z = starts(cd)
                    if turn: z = [x * mp.expj(mp.mpf(turn)) for x in z]
                    z, mx = improve(cd, z, 250, mp.mpf("1e-170")); ok = mx < mp.mpf("1e-150") and len(z) == n and min(abs(z[i] - z[j]) for i in range(n) for j in range(i + 1, n)) > mp.mpf("1e-100")
            except (ZeroDivisionError, ValueError, OverflowError): ok = False
            if ok: z = [+x for x in z]; return (z, mp.mpf("1e-150")) if a.get("error") else z
    return _plain(coeffs, *args, **kw)
