from mmd_pairdata_v2 import *
import mmd_pairdata_v2 as V2M

V1 = V2M.V1
PT = V2M.PT
T60 = 1 << 60

class PairData(V2M.PairData):
    def k3n(self, chart, sep, f, pins, rho, kl, kh):
        R, KL = self.R, self.KL
        ly = self.P.G['ly']
        up = lambda v: v + (v >> 24) + 1
        dn = lambda v: max(v - (v >> 24) - 1, 0)
        mul = lambda a, b: R.cm_mul(ly, a, b)
        prog, KO = self.kprog(chart, sep)
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return None, 'guard'
        n0, n1, l0, l1 = [R.node_at(res, k) for k in KO]
        r0, r1 = f[0], f[1]

        def hi(c0, c1):
            m, o = mul(c1, r1)
            m = R.cm_add(R.cm_smul(2, c0), m)
            return (up(KL.hiv(ly, m)) * T60 + up(KL.hiv(ly, c1)) * rho) if o and m[2] < ly.HALF and c1[2] < ly.HALF else None
        HL = hi(l0, l1)
        if HL is None:
            return None, 'size'
        B, ls, room = (kh - kl) * HL, [], []
        for sg in (1, -1):
            c0 = R.cm_add(R.cm_smul(2048, n0), R.cm_smul(-sg * (kl + kh), l0))
            c1 = R.cm_add(R.cm_smul(2048, n1), R.cm_smul(-sg * (kl + kh), l1))
            H = hi(c0, c1)
            (aa, o1), (ab, o2), (bb, o3) = mul(c0, c0), mul(c0, c1), mul(c1, c1)
            (abr, o4), (bbr, o5) = mul(ab, r1), mul(bb, r0)
            nv = R.cm_sub(R.cm_add(aa, abr), bbr)
            if H is None or not all((o1, o2, o3, o4, o5)) or nv[2] >= ly.HALF:
                return None, 'size'
            l = dn(KL.lo_best(ly, nv))
            room.append(round(l * 2 ** 182 / max(1, B * H), 3))
            if not B * H < l << 182:
                return None, 'K3n %s' % room
            ls.append(l)
        return (ls[0], ls[1], room), None

    def kill(self, chart, sep, cen, rad, pins, kl, kh):
        out, why = V1.PairData.kill(self, chart, sep, cen, rad, pins, kl, kh)
        if out is not None:
            return out, why
        P, R = self.P, self.R
        ly = P.G['ly']
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
        b = self.base2(chart, sep, f)
        if b is None:
            return None, why
        w = None
        if kh:
            k, w = self.k3n(chart, sep, f, pins, b['rho'], kl, kh)
            if k is not None:
                return dict(b, kd=4, l=k[0], lm=k[1], ratio=k[2]), None
        h, w2 = self.hkill2(chart, sep, f, pins, b['rho'], kl)
        if h is None:
            return None, '%s; %s; %s' % (why, w, w2)
        (la, ld, ln, ls, sn), ratio = h
        return dict(b, kd=3, l=la + (ld << 100) + (ln << 200), lm=ls + (sn << 100), ratio=[None, round(float(ratio), 6)]), None
