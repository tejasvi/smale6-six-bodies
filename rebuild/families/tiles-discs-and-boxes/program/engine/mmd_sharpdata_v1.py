import numpy as np

import mmd_pins_v2 as PN

DH = 10
PN.NG[DH] = 24

class SharpData:
    def __init__(self, P, R, KL, V4, PG, N1, E1, L):
        self.P, self.R, self.KL, self.V4, self.PG, self.N1, self.E1, self.L = P, R, KL, V4, PG, N1, E1, L

    def pins(self, cell, uc):

        P, R, V4, PG = self.P, self.R, self.V4, self.PG
        r = PN.root8(P, self.E1, self.L, cell, uc, DH)
        if r is None:
            return None
        lh = r['ly']
        Ue = R.cm_adde(r['um'], r['rad'])
        PA, oka = R.cm_mul(lh, Ue, Ue)
        T0, T1, T2 = P.G['T']
        m1v, m2v = cell[0] / PN.Q + cell[2] / PN.Q * T0, cell[1] / PN.Q + cell[2] / PN.Q * T1
        av = P.base(1.0, 1.0)[3]
        S, DM = lh.s, V4.deg_map(lh)
        S0 = PG.to_model(lh, P.taylor3(1 / (m1v * av + m2v), P.G['N'], DH)[0])[1]
        SB = (V4.rnd_rel(S0[0], S, DM, DH, 46), V4.rnd_rel(S0[1], S, DM, DH, 46))
        pm = r['pm']
        resb, okb = R.eval_prog(lh, self.N1.PBP, [], [pm[0], pm[1], pm[2], PA], [R.cm_mk(lh, *SB)[0]])
        if not (oka and okb):
            return None
        PB = R.node_at(resb, 9)
        self.pins_last = dict(ly=lh, r=r, SB=SB, PINSH=[tuple(p) for p in tuple(pm) + (PA, PB)], a_err=PA[3] / lh.ONE, b_err=PB[3] / lh.ONE)
        return self.pins_last

    def up(self, l6, lh, p):
        return self.R.cm_mk(lh, lh.pack(l6.unpack(p[0])), lh.pack(l6.unpack(p[1])))[0]

    def resid(self, l6, sysm, cen, Yr, h):

        R, lh = self.R, h['ly']
        c = [self.up(l6, lh, p) for p in cen]
        res, ok = R.eval_prog(lh, sysm.Fprog, c, h['PINSH'], [])
        if not ok:
            return None
        F = [R.node_at(res, k) for k in sysm.Fo]
        out = []
        for row in Yr:
            acc = R.cm_cst(lh, 0, 0)
            for m, f in zip(row, F):
                t, o = R.cm_mul(lh, self.up(l6, lh, m), f)
                if not o:
                    return None
                acc = R.cm_add(acc, t)
            acc, o = R.cm_norm(lh, acc)
            if not o:
                return None
            v = R.cm_hi(acc)
            out.append(int(v) + int(v) // 100 + 16)
        return out

    def radii(self, l6, sysm, cen, Yr, pins, rho, maxit=9):

        R, O = self.R, l6.ONE
        Ym = [[R.cm_mk(l6, *m) for m in row] for row in Yr]
        if not all(o for row in Ym for _, o in row):
            return None
        Ym = [[m for m, _ in row] for row in Ym]
        n = sysm.n
        rad, last = [r * 27 // 20 + 64 for r in rho], None
        for it in range(maxit):
            g, _, Bm = self.PG.tube_check_models(l6, sysm, cen, Ym, pins, rad)
            tot = [rho[i] + sum(Bm[i][k] * rad[k] for k in range(n)) // O for i in range(n)]
            tot = [t + t // 100 + 8 for t in tot]
            if all(a < b for a, b in zip(tot, rad)):
                return [int(v) for v in rad], max(sum(Bm[i]) / O for i in range(n))
            gr = max(t / r for t, r in zip(tot, rad))
            if max(tot) > O // 2 or gr > 60 or (last is not None and gr > 1.3 and gr > 0.98 * last):
                return None
            last = gr
            rad = [t * 27 // 20 + 1 for t in tot]
        return None

    def fit(self, l6, sysm, zt):

        P, PG = self.P, self.PG
        N, n = P.G['N'], sysm.n
        T0, T1, T2 = P.G['T']
        cos = [P.taylor3(z, N, 6)[0] for z in zt]
        cen0 = [PG.to_model(l6, co)[1] for co in cos]
        cv = [P.peval3(co, T0, T1, T2) for co in cos]
        Jv = sysm.Jnum(cv, P.base(1.0, 1.0))
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(n)], -1) for i in range(n)], -2)
        Yv = np.linalg.inv(Jm)
        return cen0, [[PG.to_model(l6, P.taylor3(Yv[..., i, j], N, 6)[0])[1] for j in range(n)] for i in range(n)]

    def tube(self, l6, sysm, zt, pins, h, after, ladder=((24, 4, 14), (20, 6, 18), (14, 6, 28))):

        V4 = self.V4
        try:
            cen0, Y0 = self.fit(l6, sysm, zt)
        except (AssertionError, np.linalg.LinAlgError):
            return None, 'sharp fit'
        S, DM = l6.s, V4.deg_map(l6)
        why = 'sharp tube'
        for lev, (cE, yT, yK) in enumerate(ladder):
            cen = [(V4.rnd_abs(p, S, cE), V4.rnd_abs(q, S, cE)) for p, q in cen0]
            Yr = [[(V4.rnd_rel(m[0], S, DM, yT, yK), V4.rnd_rel(m[1], S, DM, yT, yK)) for m in row] for row in Y0]
            rho = self.resid(l6, sysm, cen, Yr, h)
            got = self.radii(l6, sysm, cen, Yr, pins, rho) if rho is not None else None
            if got is None:
                continue
            k = after(cen, got[0])
            if k is None:
                why = 'sharp kill'
                continue
            return dict(cen=cen, rad=got[0], Y=Yr, level=lev, maxB=got[1], kill=k), None
        return None, why
