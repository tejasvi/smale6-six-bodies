import numpy as np

import mma_grpn_v3 as G3

Stop = G3.Stop

def track_q(P, sysm, z0, move=0.3, smin=1.0 / 64, h0=0.125, nmax=36, full=False):

    from ptm_pp_gen_v1 import newton
    N = P.G['N']
    M = 8 if N >= 16 and not full else N
    st = N // M
    T = tuple(t.reshape(N, N, N)[::st, ::st, ::st].ravel() for t in P.G['T'])
    shp = T[0].shape
    scale = [max(abs(v), 0.05) for v in z0]
    z = [np.full(shp, v, dtype=complex) for v in z0]
    with np.errstate(all='ignore'):
        try:
            z, _ = newton(sysm, z, P.base(0.0, 0.0, T), iters=3)
        except np.linalg.LinAlgError:
            return None
    s, h, good, prev, n = 0.0, h0, 0, None, 0
    while s < 1 - 1e-12:
        h = min(h, 1 - s)
        n += 1
        if n > nmax:
            return None
        g = z if prev is None else [v + (v - w) * (h / prev[1]) for v, w in zip(z, prev[0])]
        ok = False
        with np.errstate(all='ignore'):
            try:
                z1, _ = newton(sysm, [v.copy() for v in g], P.base(s + h, s + h, T), iters=4)
                z2, _ = newton(sysm, [v.copy() for v in z1], P.base(s + h, s + h, T), iters=1)
                if all(np.all(np.isfinite(v)) for v in z2):
                    rel = max(float(np.max(np.abs(u - v))) / c for u, v, c in zip(z2, z1, scale))
                    mv = max(float(np.max(np.abs(u - v))) / c for u, v, c in zip(z2, z, scale))
                    ok = rel < 1e-8 and mv < move
            except np.linalg.LinAlgError:
                ok = False
        if ok:
            prev, z, s, good = (z, h), z2, s + h, good + 1
            if good >= 2:
                h, good = 2 * h, 0
        else:
            h, good = h / 2, 0
            if h < smin:
                return None
    if M == N:
        return z
    a0, a1, a2 = np.meshgrid(np.arange(M), np.arange(M), np.arange(M), indexing='ij')
    keep = a0 + a1 + a2 < M
    big = []
    for v in z:
        C = np.fft.fftn(v.reshape(M, M, M)) / M ** 3 * keep
        F = np.zeros((N, N, N), dtype=complex)
        F[:M, :M, :M] = C
        big.append((np.fft.ifftn(F) * N ** 3).ravel())
    with np.errstate(all='ignore'):
        try:
            z1, _ = newton(sysm, [v.copy() for v in big], P.base(1.0, 1.0), iters=4)
            z2, _ = newton(sysm, [v.copy() for v in z1], P.base(1.0, 1.0), iters=1)
        except np.linalg.LinAlgError:
            return track_q(P, sysm, z0, move, smin, h0, 24, True)
    if not all(np.all(np.isfinite(v)) for v in z2):
        return track_q(P, sysm, z0, move, smin, h0, 24, True)
    rel = max(float(np.max(np.abs(u - v))) / c for u, v, c in zip(z2, z1, scale))
    mv = max(float(np.max(np.abs(u - v))) / c for u, v, c in zip(z2, big, scale))
    return z2 if rel < 1e-8 and mv < move else track_q(P, sysm, z0, move, smin, h0, 24, True)

class QuickSDA:

    def __init__(self, sda):
        self.sda, self.gr = sda, None

    def radii(self, l6, sysm, cen, Yr, pins, rho, maxit=9):
        R, O, S = self.sda.R, l6.ONE, self.sda
        Ym = [[R.cm_mk(l6, *m) for m in row] for row in Yr]
        if not all(o for row in Ym for _, o in row):
            return None
        Ym = [[m for m, _ in row] for row in Ym]
        n = sysm.n
        rad, last = [r * 27 // 20 + 64 for r in rho], None
        for it in range(maxit):
            g, _, Bm = S.PG.tube_check_models(l6, sysm, cen, Ym, pins, rad)
            tot = [rho[i] + sum(Bm[i][k] * rad[k] for k in range(n)) // O for i in range(n)]
            tot = [t + t // 100 + 8 for t in tot]
            if all(a < b for a, b in zip(tot, rad)):
                return [int(v) for v in rad], max(sum(Bm[i]) / O for i in range(n))
            self.gr = gr = max(t / r for t, r in zip(tot, rad))
            if max(tot) > O // 2 or gr > 60 or (last is not None and gr > 1.3 and gr > 0.98 * last):
                return None
            last = gr
            rad = [t * 27 // 20 + 1 for t in tot]
        return None

    def tube(self, l6, sysm, zt, pins, h, after, ladder=((24, 4, 14), (20, 6, 18), (14, 6, 28))):
        S = self.sda
        V4 = S.V4
        try:
            cen0, Y0 = S.fit(l6, sysm, zt)
        except (AssertionError, np.linalg.LinAlgError):
            return None, 'sharp fit'
        s_, DM = l6.s, V4.deg_map(l6)
        why = 'sharp tube'
        for lev, (cE, yT, yK) in enumerate(ladder):
            cen = [(V4.rnd_abs(p, s_, cE), V4.rnd_abs(q, s_, cE)) for p, q in cen0]
            Yr = [[(V4.rnd_rel(m[0], s_, DM, yT, yK), V4.rnd_rel(m[1], s_, DM, yT, yK)) for m in row] for row in Y0]
            rho = S.resid(l6, sysm, cen, Yr, h)
            self.gr = None
            got = self.radii(l6, sysm, cen, Yr, pins, rho) if rho is not None else None
            if got is None:
                if self.gr is not None and self.gr > 1.15:
                    return None, why
                continue
            k = after(cen, got[0])
            if k is None:
                return None, 'sharp kill'
            return dict(cen=cen, rad=got[0], Y=Yr, level=lev, maxB=got[1], kill=k), None
        return None, why

class GroupN(G3.GroupN):
    def __init__(self, *args):
        super().__init__(*args)
        self.track = track_q
        self.SDA = QuickSDA(self.SDA)

    def exclN(self, ly, n, l, w, klh, num=None):

        if klh[1] > 0:
            return super().exclN(ly, n, l, w, klh, num)
        R, T60 = self.R, G3.T60
        q = (1 << 69) // klh[0]
        K = R.cm_adde(R.cm_cst(ly, q, 0), q + 2)
        out, hs = [], []
        for sg in (0, 1):
            e = []
            for x, y in zip(l, n):
                m, g = R.cm_mul(ly, K, y)
                if not g:
                    return False, None, 'guard nu'
                e.append((R.cm_add if sg else R.cm_sub)(x, m))
            N = self.nrm(ly, w, e)
            if N is None:
                return False, None, 'norm guard'
            out.append(self.size(ly, N))
            if self.KL.lo_ok(ly, N, 1 << 20):
                hs.append((T60, 0))
                continue
            J = self.hint(ly, num[1], num[0], num[2], (1 if sg else -1) * q / T60) if num is not None else None
            if J is None:
                return False, None, 'norm nu %s %.1e +- %.1e no hint' % ('+-'[sg == 0], *out[-1])
            p, g = R.cm_mul(ly, N, R.cm_mk(ly, *J)[0])
            out[-1] = self.size(ly, p)
            if not g or not p[2] < ly.HALF or not self.KL.lo_ok(ly, p, 1 << 20):
                return False, None, 'norm times hint nu %s %.1e +- %.1e' % ('+-'[sg == 0], *out[-1])
            hs.append(J)
        return True, hs, 'nu ' + ' '.join('%.1e+-%.1e' % v for v in out)
