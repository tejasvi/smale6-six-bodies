"""Interval arithmetic in double precision for the unknowns of the problem, used by e4est_v4.py."""
import sys, time
import numpy as np


def sqi(l, h):
    a = l * l; b = h * h
    lo = np.where((l <= 0) & (h >= 0), 0.0, np.minimum(a, b))
    return lo, np.maximum(a, b)


def imul(al, ah, bl, bh):
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    return (np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))


class CB:
    __slots__ = ('rl', 'rh', 'il', 'ih')

    def __init__(s, rl, rh, il, ih):
        s.rl = rl; s.rh = rh; s.il = il; s.ih = ih

    def __add__(s, o):
        return CB(s.rl + o.rl, s.rh + o.rh, s.il + o.il, s.ih + o.ih)

    def __sub__(s, o):
        return CB(s.rl - o.rh, s.rh - o.rl, s.il - o.ih, s.ih - o.il)

    def __neg__(s):
        return CB(-s.rh, -s.rl, -s.ih, -s.il)

    def __mul__(s, o):
        a, b = imul(s.rl, s.rh, o.rl, o.rh); c, d = imul(s.il, s.ih, o.il, o.ih)
        e, f = imul(s.rl, s.rh, o.il, o.ih); g, h = imul(s.il, s.ih, o.rl, o.rh)
        return CB(a - d, b - c, e + g, f + h)

    def conj(s):
        return CB(s.rl, s.rh, -s.ih, -s.il)

    def abs2(s):
        a, b = sqi(s.rl, s.rh); c, d = sqi(s.il, s.ih)
        return a + c, b + d

    def excl0(s):
        return (s.rl > 0) | (s.rh < 0) | (s.il > 0) | (s.ih < 0)

    def scale(s, k):  # real scalar k (float)
        if k >= 0:
            return CB(s.rl * k, s.rh * k, s.il * k, s.ih * k)
        return CB(s.rh * k, s.rl * k, s.ih * k, s.il * k)

    def sel(s, m):
        return CB(s.rl[m], s.rh[m], s.il[m], s.ih[m])


def cdiv(z, w):
    """z / w; returns (box, ok) with ok = |w| > 0 on the box."""
    lo, hi = w.abs2()
    ok = lo > 0
    lo = np.where(ok, lo, 1.0)
    p = z * w.conj()
    il, ih = 1.0 / hi, 1.0 / lo
    a, b = imul(p.rl, p.rh, il, ih); c, d = imul(p.il, p.ih, il, ih)
    return CB(a, b, c, d), ok


def const(N, re, im=0.0):
    return CB(np.full(N, re), np.full(N, re), np.full(N, im), np.full(N, im))


def realiv(l, h):
    z = np.zeros_like(l)
    return CB(l, h, z, z)


def sqrt_branch(z):
    """Box S with: v^2 in z  =>  v in S or v in -S.  ok False when undecidable (box meets 0 or straddles)."""
    a2l, a2h = z.abs2()
    ml = np.sqrt(np.maximum(a2l, 0)); mh = np.sqrt(a2h)
    p2l = np.maximum((ml + z.rl) / 2, 0); p2h = np.maximum((mh + z.rh) / 2, 0)
    q2l = np.maximum((ml - z.rh) / 2, 0); q2h = np.maximum((mh - z.rl) / 2, 0)
    pl, ph = np.sqrt(p2l), np.sqrt(p2h); ql, qh = np.sqrt(q2l), np.sqrt(q2h)
    N = len(z.rl)
    rl = np.zeros(N); rh = np.zeros(N); il = np.zeros(N); ih = np.zeros(N)
    ok = np.zeros(N, dtype=bool)
    # case Im > 0: p >= 0, q >= 0
    m = (z.il > 0) & (a2l > 0)
    rl[m] = pl[m]; rh[m] = ph[m]; il[m] = ql[m]; ih[m] = qh[m]; ok |= m
    m2 = (z.ih < 0) & (a2l > 0) & ~ok
    rl[m2] = pl[m2]; rh[m2] = ph[m2]; il[m2] = -qh[m2]; ih[m2] = -ql[m2]; ok |= m2
    m3 = (z.rl > 0) & ~ok  # Im straddles 0, Re > 0: p > 0, q in [-qh, qh]
    rl[m3] = pl[m3]; rh[m3] = ph[m3]; il[m3] = -qh[m3]; ih[m3] = qh[m3]; ok |= m3
    m4 = (z.rh < 0) & ~ok  # Re < 0, Im straddles: q > 0, p in [-ph, ph]
    rl[m4] = -ph[m4]; rh[m4] = ph[m4]; il[m4] = ql[m4]; ih[m4] = qh[m4]; ok |= m4
    return CB(rl, rh, il, ih), ok


def inter(z, w):
    r = CB(np.maximum(z.rl, w.rl), np.minimum(z.rh, w.rh), np.maximum(z.il, w.il), np.minimum(z.ih, w.ih))
    nonempty = (r.rl <= r.rh) & (r.il <= r.ih)
    return r, nonempty


def evaluate(C, sandwich=False):
    """C: array (N, 12): x2l x2h x3l x3h W2rl W2rh W2il W2ih W3rl W3rh W3il W3ih.  Returns kill code per cell:
    0 = survive, 1 = all masks dead, -1 = undecidable (branch / division failed for some mask)."""
    N = C.shape[0]
    x2 = realiv(C[:, 0], C[:, 1]); x3 = realiv(C[:, 2], C[:, 3])
    t = realiv(C[:, 2] - C[:, 1], C[:, 3] - C[:, 0])
    W2 = CB(C[:, 4], C[:, 5], C[:, 6], C[:, 7]); W3 = CB(C[:, 8], C[:, 9], C[:, 10], C[:, 11])
    I = const(N, 0.0, 1.0); one = const(N, 1.0)
    m4 = const(N, -4.0)
    L02 = (I - x2) * (I - W2); L12 = (-I - x2) * (-I - W2)
    L03 = (I - x3) * (I - W3); L13 = (-I - x3) * (-I - W3)
    L23 = (-t) * (W2 - W3)
    okall = np.ones(N, dtype=bool)
    roots = []
    for L in (L02, L12, L03, L13, L23):
        z, ok1 = cdiv(m4, L)
        S, ok2 = sqrt_branch(z)
        roots.append(S * S * S)
        okall &= ok1 & ok2
    a0, b0, c0, dd0, e0 = roots
    ix3 = CB(np.ones(N), np.ones(N), C[:, 2], C[:, 3]); ix2 = CB(np.ones(N), np.ones(N), C[:, 0], C[:, 1])
    jx3 = CB(np.ones(N), np.ones(N), -C[:, 3], -C[:, 2]); jx2 = CB(np.ones(N), np.ones(N), -C[:, 1], -C[:, 0])
    d1 = (ix3 * W2 - ix2 * W3 + t).scale(0.5)
    d0 = (jx3 * W2 - jx2 * W3 + t).scale(0.5)
    d2 = W3 - x3; d3 = x2 - W2
    iB = I * (x3 * W2 - x2 * W3)
    tl = C[:, 2] - C[:, 1]; x2h = C[:, 1]
    # y candidates
    y1 = {}; y2 = {}; y3 = {}
    for sa in (1, -1):
        for sb in (1, -1):
            y1[(sa, sb)] = cdiv(a0.scale(sa) * d1 - b0.scale(sb) * d0, iB)
    for sc in (1, -1):
        for sd in (1, -1):
            y2[(sc, sd)] = cdiv(c0.scale(sc) * d1 - dd0.scale(sd) * d0, iB)
    for sa in (1, -1):
        for sd in (1, -1):
            for se in (1, -1):
                num = e0.scale(se) - (a0 * dd0).scale(sa * sd)
                den = one + e0.scale(se) - a0.scale(sa) - dd0.scale(sd)
                y3[(sa, sd, se)] = cdiv(num, den)
    alive = np.zeros(N, dtype=bool)
    undec = np.zeros(N, dtype=bool)
    stats = np.zeros(6, dtype=np.int64)
    for sa in (1, -1):
        for sb in (1, -1):
            for sc in (1, -1):
                for sd in (1, -1):
                    for se in (1, -1):
                        Ya, oka = y1[(sa, sb)]; Yb, okb = y2[(sc, sd)]; Yc, okc = y3[(sa, sd, se)]
                        # intersect available boxes
                        big = 1e300
                        Y = CB(np.full(N, -big), np.full(N, big), np.full(N, -big), np.full(N, big))
                        ne = np.ones(N, dtype=bool)
                        for Yx, okx in ((Ya, oka), (Yb, okb), (Yc, okc)):
                            Yn, nen = inter(Y, Yx)
                            Y = CB(np.where(okx, Yn.rl, Y.rl), np.where(okx, Yn.rh, Y.rh), np.where(okx, Yn.il, Y.il), np.where(okx, Yn.ih, Y.ih))
                            ne &= np.where(okx, nen, True)
                        anyy = oka | okb | okc
                        dead = ~ne
                        stats[0] += np.count_nonzero(dead & okall)
                        # mass tests on live masks
                        a = a0.scale(sa); b = b0.scale(sb); c = c0.scale(sc); d = dd0.scale(sd)
                        N2 = d2 * (one - Y); N3 = d3 * (one - Y)
                        D2 = d1 * (a - Y); D2p = d0 * (b - Y); D3 = d1 * (c - Y); D3p = d0 * (d - Y)
                        k = np.zeros(N, dtype=bool)
                        for Nn, Dd in ((N2, D2), (N2, D2p), (N3, D3), (N3, D3p)):
                            P = Nn * Dd.conj()
                            k |= (P.rh < 0) | (P.il > 0) | (P.ih < 0)
                        kmass = k.copy()
                        n3l, _ = N3.abs2(); _, D3h = D3.abs2(); _, D3ph = D3p.abs2()
                        ksc = (np.sqrt(n3l) * tl >= 2 * x2h * np.sqrt(D3h)) | (np.sqrt(n3l) * tl >= 2 * x2h * np.sqrt(D3ph))
                        k |= ksc
                        R = (d2 * (c - Y)) * (d3 * (a - Y)).conj(); Rp = (d2 * (d - Y)) * (d3 * (b - Y)).conj()
                        krat = (R.rh < 0) | (R.il > 0) | (R.ih < 0) | (Rp.rh < 0) | (Rp.il > 0) | (Rp.ih < 0)
                        k |= krat
                        dead |= (k & anyy)
                        stats[1] += np.count_nonzero(kmass & ~(~ne) & anyy & okall)
                        stats[2] += np.count_nonzero(ksc & ~kmass & ne & anyy & okall)
                        stats[3] += np.count_nonzero(krat & ~kmass & ~ksc & ne & anyy & okall)
                        alive |= ~dead
                        undec |= ~anyy
    code = np.where(okall & ~alive, 1, np.where(~okall | undec, -1, 0))
    return code, stats


def run(x2, x3, R2, R3, maxdepth, x2w=0.0, x3w=0.0, W2c=0j, W3c=0j, maxcells=4_000_000, verbose=True):
    C = np.array([[x2 - x2w / 2, x2 + x2w / 2, x3 - x3w / 2, x3 + x3w / 2,
                   W2c.real - R2, W2c.real + R2, W2c.imag - R2, W2c.imag + R2,
                   W3c.real - R3, W3c.real + R3, W3c.imag - R3, W3c.imag + R3]])
    killed = 0; esc = []
    tot_stats = np.zeros(6, dtype=np.int64)
    t0 = time.time()
    perdepth = []
    for depth in range(maxdepth + 1):
        if C.shape[0] == 0:
            break
        code, st = evaluate(C)
        tot_stats += st
        nk = int(np.count_nonzero(code == 1))
        killed += nk
        surv = C[code != 1]
        perdepth.append((depth, C.shape[0], nk))
        if depth == maxdepth or surv.shape[0] > maxcells:
            esc = surv
            break
        # split widest W dim (absolute width)
        w = surv[:, [5, 7, 9, 11]] - surv[:, [4, 6, 8, 10]]
        j = np.argmax(w, axis=1)
        lo_idx = np.array([4, 6, 8, 10])[j]
        n = surv.shape[0]
        mid = (surv[np.arange(n), lo_idx] + surv[np.arange(n), lo_idx + 1]) / 2
        A = surv.copy(); B = surv.copy()
        A[np.arange(n), lo_idx + 1] = mid
        B[np.arange(n), lo_idx] = mid
        C = np.vstack([A, B])
    el = time.time() - t0
    if verbose:
        print('x2 %g x3 %g R2 %g R3 %g depth %d: killed leaves %d, escapes %d, time %.1fs' % (x2, x3, R2, R3, maxdepth, killed, len(esc), el))
        print('  per depth (depth, cells, killed):', perdepth)
        print('  mask-kill stats [yinc, mass, scope, ratio]:', tot_stats[:4].tolist())
    return killed, esc, perdepth


if __name__ == '__main__':
    x2 = float(sys.argv[1]); x3 = float(sys.argv[2]); R2 = float(sys.argv[3]); R3 = float(sys.argv[4]); md = int(sys.argv[5])
    x2w = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
    x3w = float(sys.argv[7]) if len(sys.argv) > 7 else 0.0
    W2c = complex(float(sys.argv[8]), float(sys.argv[9])) if len(sys.argv) > 9 else 0j
    k, esc, pdp = run(x2, x3, R2, R3, md, x2w, x3w, W2c)
    if len(esc):
        e = np.asarray(esc)
        W2m = (e[:, 4] + e[:, 5]) / 2 + 1j * (e[:, 6] + e[:, 7]) / 2
        W3m = (e[:, 8] + e[:, 9]) / 2 + 1j * (e[:, 10] + e[:, 11]) / 2
        print('  escape centres: |W2-i| min %.3g, |W2+i| min %.3g, |W3-i| min %.3g, |W3+i| min %.3g, |W2-W3| min %.3g' % (
            np.abs(W2m - 1j).min(), np.abs(W2m + 1j).min(), np.abs(W3m - 1j).min(), np.abs(W3m + 1j).min(), np.abs(W2m - W3m).min()))
        # cluster summary
        near = lambda z, c, r: np.abs(z - c) < r
        zones = {'pole2+': near(W2m, 1j, 0.3), 'pole2-': near(W2m, -1j, 0.3), 'pole3+': near(W3m, 1j, 0.3), 'pole3-': near(W3m, -1j, 0.3),
                 'coll': np.abs(W2m - W3m) < 0.3}
        other = np.ones(len(e), dtype=bool)
        for zn, m in zones.items():
            other &= ~m
        print('  escape zones:', {zn: int(m.sum()) for zn, m in zones.items()}, 'other', int(other.sum()))
        if other.sum():
            idx = np.nonzero(other)[0][:10]
            for i in idx:
                print('    other esc W2 %.4f%+.4fi W3 %.4f%+.4fi' % (W2m[i].real, W2m[i].imag, W3m[i].real, W3m[i].imag))
