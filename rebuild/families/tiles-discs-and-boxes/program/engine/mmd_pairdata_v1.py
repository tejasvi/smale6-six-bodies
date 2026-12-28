import math

import numpy as np

import mmd_pairtube_v2 as PT

T60 = 1 << 60

def kq(Bd, p12, p13):

    x, y, z2, z3 = (Bd.fv(j) for j in range(4))
    m1, m2, m3, U2, U3 = (Bd.pv(k) for k in range(5))
    mul, add, sub = Bd.mul, Bd.add, Bd.sub
    e12 = mul(x, sub(mul(U2, U2), mul(x, x)))
    e13 = mul(y, sub(mul(U3, U3), mul(y, y)))
    a, c = mul(mul(m2, U3), e12), mul(mul(m3, U2), e13)
    c2, c3 = mul(mul(z2, z2), z2), mul(mul(z3, z3), z3)
    n = mul(add(add(m1, mul(mul(m2, U2), x)), mul(mul(m3, U3), y)), mul(U2, U3))
    if not p12 and not p13:
        return n, add(mul(a, c2), mul(c, c3))
    if p12 and not p13:
        return mul(n, c2), add(a, mul(mul(c, c3), c2))
    if p13 and not p12:
        return mul(n, c3), add(mul(mul(a, c2), c3), c)
    return mul(n, mul(c2, c3)), add(mul(a, c3), mul(c, c2))

class PairData:
    def __init__(self, P, R, KL, V4, PG):
        self.P, self.R, self.KL, self.V4, self.PG = P, R, KL, V4, PG
        self.kit = PT.PairKit(P, R, KL)
        self.kp = {}

    def kprog(self, chart, sep):
        P, ly = self.P, self.P.G['ly']
        k = (chart, sep, ly.ONE)
        if k not in self.kp:
            Bk = P.Builder(ly.ONE, 10)
            pb = PT.PairBd(Bk, sep)
            n, l = kq(pb, '12' in chart, '13' in chart)
            fl = [v if v is not None else Bk.cst(0, 0) for v in (n.a, n.b, l.a, l.b)]
            prog, pos = Bk.emit(fl)
            self.kp[k] = (prog, [pos[o] for o in fl])
        return self.kp[k]

    def make(self, chart, sep, w0, pins, kl, kh):

        P, R, KL, V4, PG, kit = self.P, self.R, self.KL, self.V4, self.PG, self.kit
        ly, N = P.G['ly'], P.G['N']
        S, DM, ONE = ly.s, V4.deg_map(ly), ly.ONE
        sysm = kit.system(chart, sep)
        zt = PT.track_sys(P, sysm, w0)
        if zt is None:
            return None, 'pair track'
        cos = [P.taylor3(z, N, 6)[0] for z in zt]
        T0, T1, T2 = P.G['T']
        cv = [P.peval3(co, T0, T1, T2) for co in cos]
        try:
            cen0 = [PG.to_model(ly, co)[1] for co in cos]
            Jv = sysm.Jnum(cv, P.base(1.0, 1.0))
            Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(10)], -1) for i in range(10)], -2)
            Yv = np.linalg.inv(Jm)
            Y0 = [[PG.to_model(ly, P.taylor3(Yv[..., i, j], N, 6)[0])[1] for j in range(10)] for i in range(10)]
        except (AssertionError, np.linalg.LinAlgError):
            return None, 'pair fit'
        got = None
        for lev, (cE, yT, yK) in enumerate(((24, 2, 14), (20, 3, 20), (14, 4, 28), (10, 6, 40))):
            cen = [(V4.rnd_abs(p, S, cE), V4.rnd_abs(q, S, cE)) for p, q in cen0]
            Yr = [[(V4.rnd_rel(m[0], S, DM, yT, yK), V4.rnd_rel(m[1], S, DM, yT, yK)) for m in row] for row in Y0]
            Ym = [[R.cm_mk(ly, *m) for m in row] for row in Yr]
            if not all(o for row in Ym for _, o in row):
                continue
            Ym = [[m for m, _ in row] for row in Ym]
            ok, rad, rho, Bm, its = PG.krawczyk_radii(ly, sysm, cen, Ym, pins, [1 << 20] * 10)
            if not ok:
                continue
            rad = [int(r) + int(r) // 4 + 64 for r in rad]
            if PG.tube_check_models(ly, sysm, cen, Ym, pins, rad)[0]:
                got = (lev, cen, rad, Yr, max(sum(Bm[i]) / ONE for i in range(10)))
                k = self.kill(chart, sep, cen, rad, pins, kl, kh)
                if k[0] is not None:
                    return dict(chart=chart, sep=sep, cen=cen, rad=rad, Y=Yr, level=lev, maxB=got[4], **k[0]), None
        return None, 'pair tube' if got is None else 'pair kill ' + str(k[1])

    def qkill(self, chart, cen, rad, pins, kl, kh):

        P, R, KL = self.P, self.R, self.KL
        ly = P.G['ly']
        up = lambda v: v + (v >> 24) + 1
        dn = lambda v: max(v - (v >> 24) - 1, 0)
        k = (chart, None, ly.ONE)
        if k not in self.kp:
            Bk = P.Builder(ly.ONE, 5)
            n, l = kq(Bk, '12' in chart, '13' in chart)
            prog, pos = Bk.emit([n, l])
            self.kp[k] = (prog, [pos[n], pos[l]])
        prog, KO = self.kp[k]
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return None
        N, L = R.node_at(res, KO[0]), R.node_at(res, KO[1])
        if N[2] >= ly.HALF or L[2] >= ly.HALF:
            return None
        lN, lL, hN, hL = dn(KL.lo_best(ly, N)), dn(KL.lo_best(ly, L)), up(KL.hiv(ly, N)), up(KL.hiv(ly, L))
        if lL > 0 and hN * 1024 < kl * lL:
            return dict(kd=0, l=lL, lm=0)
        if kh and lN > 0 and hL * kh < 1024 * lN:
            return dict(kd=1, l=lN, lm=0)
        if kh:
            ls = []
            for sg in (1, -1):
                A = R.cm_add(R.cm_smul(2048, N), R.cm_smul(-sg * (kl + kh), L))
                l = dn(KL.lo_best(ly, A)) if A[2] < ly.HALF else 0
                if l <= (kh - kl) * hL:
                    return None
                ls.append(l)
            return dict(kd=2, l=ls[0], lm=ls[1])
        return None

    def kill(self, chart, sep, cen, rad, pins, kl, kh):
        P, R, KL = self.P, self.R, self.KL
        ly = P.G['ly']
        up = lambda v: v + (v >> 24) + 1
        dn = lambda v: max(v - (v >> 24) - 1, 0)
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
        r0, r1 = f[0], f[1]
        q, ok = R.cm_mul(ly, r1, r1)
        D4 = R.cm_add(q, R.cm_smul(4, r0))
        if not ok or D4[2] >= ly.HALF:
            return None, 'rho'
        rho = up(math.isqrt(KL.hiv(ly, D4) * T60) + 1)
        pos = lambda j: 2 * ((j if j < sep else j - 1) + 1)
        zero, one = R.cm_cst(ly, 0, 0), R.cm_cst(ly, T60, 0)
        co = lambda j: (zero, one) if j == sep else (f[pos(j)], f[pos(j) + 1])

        def mid(c0, c1):
            m, o = R.cm_mul(ly, c1, r1)
            return R.cm_add(R.cm_smul(2, c0), m), o
        nzi = [0, 1] + [{'12': 2, '13': 3, '23': 4}[k] for k in chart]
        nl = [0] * 5
        for j in nzi:
            c0, c1 = co(j)
            m, o = mid(c0, c1)
            l = dn(KL.lo_best(ly, m))
            if o and up(KL.hiv(ly, c1)) * rho < l * T60:
                nl[j] = l
            elif not (j == sep and KL.lo_ok(ly, r0, 1)):
                return None, 'coordinate %d may vanish' % j
        if not (KL.lo_ok(ly, co(0)[1], 1) or KL.lo_ok(ly, co(1)[1], 1)):
            return None, 'x and y constant'
        prog, KO = self.kprog(chart, sep)
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return None, 'guard'
        n0, n1, l0, l1 = [R.node_at(res, k) for k in KO]
        (A, oa), (B, ob) = mid(n0, n1), mid(l0, l1)
        if not (oa and ob) or any(m[2] >= ly.HALF for m in (A, B, n1, l1)):
            return None, 'size'
        hN, hL = up(KL.hiv(ly, A)) * T60 + up(KL.hiv(ly, n1)) * rho, up(KL.hiv(ly, B)) * T60 + up(KL.hiv(ly, l1)) * rho
        lN, lL = dn(KL.lo_best(ly, A)), dn(KL.lo_best(ly, B))
        bN, bL = lN * T60 - up(KL.hiv(ly, n1)) * rho, lL * T60 - up(KL.hiv(ly, l1)) * rho
        out = dict(rho=rho, nl=nl, ratio=[round(bN / hL, 3) if hL else None, round(hN / bL, 3) if bL > 0 else None])
        if bL > 0 and hN * 1024 < kl * bL:
            return dict(out, kd=0, l=lL, lm=0), None
        if kh and bN > 0 and hL * kh < 1024 * bN:
            return dict(out, kd=1, l=lN, lm=0), None
        if kh:
            ls, room = [], []
            for sg in (1, -1):
                c0 = R.cm_add(R.cm_smul(2048, n0), R.cm_smul(-sg * (kl + kh), l0))
                c1 = R.cm_add(R.cm_smul(2048, n1), R.cm_smul(-sg * (kl + kh), l1))
                m, o = mid(c0, c1)
                if not o or m[2] >= ly.HALF or c1[2] >= ly.HALF:
                    return None, 'size K3'
                l = dn(KL.lo_best(ly, m))
                b = l * T60 - up(KL.hiv(ly, c1)) * rho
                ls.append(l)
                room.append(round((b - (kh - kl) * hL) / T60 / T60 / 2048 / 2, 4))
                if b <= (kh - kl) * hL:
                    ls = None
                    break
            if ls:
                return dict(out, kd=2, l=ls[0], lm=ls[1], room=room), None
            return None, 'K3 room %s, num / L0 in %s, kap %.3f %.3f' % (room, out['ratio'], kl / 1024, kh / 1024)
        return None, 'num / L0 in %s, kap %.3f' % (out['ratio'], kl / 1024)
