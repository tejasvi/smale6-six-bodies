import mmd_kh_v1 as KH
import mmd_khgen_v1 as GN
from mmd_pairdata_v1 import *
import mmd_pairdata_v1 as V1

PT = V1.PT
T60 = 1 << 60

class PairData(V1.PairData):
    def hprog(self, chart, sep):
        P, ly = self.P, self.P.G['ly']
        k = ('H', chart, sep, ly.ONE)
        if k not in self.kp:
            Bk = P.Builder(ly.ONE, 10)
            pb = PT.PairBd(Bk, sep)
            b, o = GN.compact(*GN.prog(*[q in chart for q in ('12', '13', '23')]))
            v = []
            for t in b.n:
                v.append(pb.fv(t[1]) if t[0] == 'fv' else pb.pv(t[1]) if t[0] == 'pv' else pb.one() if t[0] == 'cst' else getattr(pb, t[0])(v[t[1]], v[t[2]]))
            fl = []
            for i in o:
                fl += [v[i].a if v[i].a is not None else Bk.cst(0, 0), v[i].b if v[i].b is not None else Bk.cst(0, 0)]
            prog, pos = Bk.emit(fl)
            self.kp[k] = (prog, [pos[q] for q in fl])
        return self.kp[k]

    def hkill2(self, chart, sep, f, pins, rho, kl):

        P, R, KL = self.P, self.R, self.KL
        ly = P.G['ly']
        up = lambda v: v + (v >> 24) + 1
        dn = lambda v: max(v - (v >> 24) - 1, 0)
        prog, KO = self.hprog(chart, sep)
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return None, 'guard H'
        W = [R.node_at(res, k) for k in KO]
        lo, hi = [], []
        for q in range(5):
            a, b = W[2 * q], W[2 * q + 1]
            m, o = R.cm_mul(ly, b, f[1])
            m = R.cm_add(R.cm_smul(2, a), m)
            if not o or m[2] >= ly.HALF or b[2] >= ly.HALF:
                return None, 'size H'
            s = up(KL.hiv(ly, b)) * rho
            lo.append((dn(KL.lo_best(ly, m)), (dn(KL.lo_best(ly, m)) * T60 - s) // T60))
            hi.append((up(KL.hiv(ly, m)) * T60 + s) // T60 + 1)
        U = pins[3]
        if U[2] >= ly.HALF:
            return None, 'size H'
        la, ln, ld, ls = lo[0][1], max(lo[1][1], 0), lo[2][1], lo[4][1] // 2
        if la <= 0 or ld <= 0 or ls <= 0:
            return None, 'H: A1 or B1 may vanish'
        sn = KH.sn_of(kl)
        good, ratio = KH.ineq(la, hi[0], ln, ld, hi[3], up(KL.hiv(ly, U)), ls, sn)
        if not good:
            return None, 'H ratio %.3g' % ratio

        return ((lo[0][0], lo[2][0], lo[1][0] if lo[1][1] > 0 else 0, lo[4][0], sn), ratio), None

    def kill(self, chart, sep, cen, rad, pins, kl, kh):
        out, why = V1.PairData.kill(self, chart, sep, cen, rad, pins, kl, kh)
        if out is not None or why == 'rho' or str(why).startswith('coordinate') or why == 'x and y constant':
            return out, why
        P, R, KL = self.P, self.R, self.KL
        ly = P.G['ly']
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
        b = self.base2(chart, sep, f)
        if b is None:
            return None, why
        h, w = self.hkill2(chart, sep, f, pins, b['rho'], kl)
        if h is None:
            return None, '%s; %s' % (why, w)
        (la, ld, ln, ls, sn), ratio = h
        return dict(b, kd=3, l=la + (ld << 100) + (ln << 200), lm=ls + (sn << 100), ratio=[None, round(float(ratio), 6)]), None

    def base2(self, chart, sep, f):

        import math
        R, KL = self.R, self.KL
        ly = self.P.G['ly']
        up = lambda v: v + (v >> 24) + 1
        dn = lambda v: max(v - (v >> 24) - 1, 0)
        r0, r1 = f[0], f[1]
        q, ok = R.cm_mul(ly, r1, r1)
        D4 = R.cm_add(q, R.cm_smul(4, r0))
        if not ok or D4[2] >= ly.HALF:
            return None
        rho = up(math.isqrt(KL.hiv(ly, D4) * T60) + 1)
        pos = lambda j: 2 * ((j if j < sep else j - 1) + 1)
        zero, one = R.cm_cst(ly, 0, 0), R.cm_cst(ly, T60, 0)
        co = lambda j: (zero, one) if j == sep else (f[pos(j)], f[pos(j) + 1])
        nl = [0] * 5
        for j in [0, 1] + [{'12': 2, '13': 3, '23': 4}[k] for k in chart]:
            c0, c1 = co(j)
            m, o = R.cm_mul(ly, c1, r1)
            m = R.cm_add(R.cm_smul(2, c0), m)
            l = dn(KL.lo_best(ly, m))
            if o and up(KL.hiv(ly, c1)) * rho < l * T60:
                nl[j] = l
            elif not (j == sep and KL.lo_ok(ly, r0, 1)):
                return None
        if not (KL.lo_ok(ly, co(0)[1], 1) or KL.lo_ok(ly, co(1)[1], 1)):
            return None
        return dict(rho=rho, nl=nl)
