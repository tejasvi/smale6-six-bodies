import math

import numpy as np

class Pair:
    __slots__ = ('a', 'b')

    def __init__(self, a, b):
        self.a, self.b = a, b

class PairBd:

    def __init__(self, Bd, sep, seeds=None):
        self.B, self.sep = Bd, sep
        self.r0, self.r1 = Bd.fv(0), Bd.fv(1)
        self.oth = [j for j in range(5) if j != sep]
        self.one_ = Bd.one()
        self.norms = {}
        self.ns = 0

    def fv(self, j):
        if j == self.sep:
            return Pair(None, self.one_)
        k = self.oth.index(j)
        return Pair(self.B.fv(2 + 2 * k), self.B.fv(3 + 2 * k))

    def pv(self, k):
        return Pair(self.B.pv(k), None)

    def one(self):
        return Pair(self.one_, None)

    def _m(self, a, b):
        if a is None or b is None:
            return None
        if a is self.one_ or a == self.one_:
            return b
        if b is self.one_ or b == self.one_:
            return a
        return self.B.mul(a, b)

    def _a(self, a, b):
        return b if a is None else (a if b is None else self.B.add(a, b))

    def _n(self, a):
        return None if a is None else self.B.neg(a)

    def add(self, p, q):
        return Pair(self._a(p.a, q.a), self._a(p.b, q.b))

    def neg(self, p):
        return Pair(self._n(p.a), self._n(p.b))

    def sub(self, p, q):
        s = lambda a, b: a if b is None else (self._n(b) if a is None else self.B.sub(a, b))
        return Pair(s(p.a, q.a), s(p.b, q.b))

    def mul(self, p, q):
        bb = self._m(p.b, q.b)
        return Pair(self._a(self._m(p.a, q.a), self._m(bb, self.r0)),
                    self._a(self._a(self._m(p.a, q.b), self._m(p.b, q.a)), self._m(bb, self.r1)))

    def rcp(self, p, seed):
        B = self.B
        if p.b is None:
            n = B.rcp(p.a, self.ns)
            self.norms[self.ns] = p.a
            self.ns += 1
            return Pair(n, None)
        nn = B.sub(self._a(None if p.a is None else B.mul(p.a, p.a), self._m(self._m(p.a, p.b), self.r1)) or B.cst(0, 0), B.mul(B.mul(p.b, p.b), self.r0))
        n = B.rcp(nn, self.ns)
        self.norms[self.ns] = nn
        self.ns += 1
        return Pair(B.mul(self._a(p.a, self._m(p.b, self.r1)), n), B.neg(B.mul(p.b, n)))

class PairKit:
    def __init__(self, P, R, KL):
        self.P, self.R, self.KL = P, R, KL
        self.sys, self.kill = {}, {}

    def system(self, chart, sep):
        ly = self.P.G['ly']
        k = (chart, sep, ly.ONE)
        if k not in self.sys:
            def f(Bd):
                rs = self.P.rows_a(PairBd(Bd, sep), chart)
                return [v if v is not None else Bd.cst(0, 0) for r in rs for v in (r.a, r.b)]
            self.sys[k] = self.P.System(ly.ONE, 10, f)
        return self.sys[k]

    def killprog(self, chart, sep):
        ly = self.P.G['ly']
        k = (chart, sep, ly.ONE)
        if k not in self.kill:
            Bk = self.P.Builder(ly.ONE, 10)
            pb = PairBd(Bk, sep)
            outs, _ = self.P.kill_prog_a(pb, chart)
            half = lambda o: o
            fl = []
            for o in outs[:4]:
                a, b = o.a if o.a is not None else Bk.cst(0, 0), o.b if o.b is not None else Bk.cst(0, 0)
                fl += [Bk.add(Bk.smul(2, a), Bk.mul(b, pb.r1)), b]
            D4 = Bk.add(Bk.mul(pb.r1, pb.r1), Bk.smul(4, pb.r0))
            fl.append(D4)
            prog, pos = Bk.emit(fl)
            used = sorted(set(t[2] for t in prog if t[0] == 'rcp'))
            prog = [(t[0], t[1], used.index(t[2])) if t[0] == 'rcp' else t for t in prog]
            self.kill[k] = (Bk, [pb.norms[u] for u in used], prog, [pos[o] for o in fl])
        return self.kill[k]

def sym(zi, zj, sep):

    ti, tj = zi[sep], zj[sep]
    out = [-ti * tj, ti + tj]
    for k in range(5):
        if k != sep:
            c1 = (zi[k] - zj[k]) / (ti - tj)
            out += [zi[k] - c1 * ti, c1]
    return out

def common_chart(fi, fj):
    ch = tuple(k for k, a, b in zip(('12', '13', '23'), fi[2:], fj[2:]) if abs(a * b) > 1.0 and min(abs(a), abs(b)) > 0.35)
    cv = lambda f: [f[0], f[1]] + [(1 / v if k in ch else v) for k, v in zip(('12', '13', '23'), f[2:])]
    return ch, cv(fi), cv(fj)

def track_sys(P, sysm, z0, move=0.3, smin=1.0 / 256, h0=0.125):

    from ptm_pp_gen_v1 import newton
    shp = P.G['T'][0].shape
    scale = [max(abs(v), 0.05) for v in z0]
    z = [np.full(shp, v, dtype=complex) for v in z0]
    z, _ = newton(sysm, z, P.base(0.0, 0.0), iters=3)
    s, h, good, prev, n = 0.0, h0, 0, None, 0
    while s < 1 - 1e-12:
        h = min(h, 1 - s)
        n += 1
        if n > 200:
            return None
        g = z if prev is None else [v + (v - w) * (h / prev[1]) for v, w in zip(z, prev[0])]
        ok = False
        with np.errstate(all='ignore'):
            try:
                z1, _ = newton(sysm, [v.copy() for v in g], P.base(s + h, s + h), iters=4)
                z2, _ = newton(sysm, [v.copy() for v in z1], P.base(s + h, s + h), iters=1)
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
    return z

def lo_hi(KL, ly, m):
    return KL.lo_best(ly, m), KL.hiv(ly, m) if m[2] < ly.HALF else None

def pair_kill(kit, prog, cv, bv, cenD, rad, pins, T0q, T1q, kap_bounds):

    P, R, KL = kit.P, kit.R, kit.KL
    from ptm_pp_gen_v1 import to_model
    ly, N, d = P.G['ly'], P.G['N'], P.G['d']
    Bk, sargs, kp, KO = prog
    T0, T1, T2 = P.G['T']
    sv = Bk.evaluate(sargs, cv, bv, [T0, T1, T2]) if sargs else []
    seeds = []
    for v in sv:
        try:
            seeds.append(R.cm_mk(ly, *to_model(ly, P.taylor3(1 / np.broadcast_to(np.asarray(v, dtype=complex), T0.shape), N, d)[0])[1])[0])
        except AssertionError:
            return [], dict(why='seed layout')
    fins = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(cenD, rad)]
    ONE = ly.ONE
    f = lambda x: x / ONE

    last = max(KO[4], KO[5], KO[6], KO[7], KO[8])
    res, ok = R.eval_prog(ly, kp[:last + 1], fins, pins, seeds)
    out = []
    info = {}
    if ok:
        L2, L1, N2, N1, D4 = [R.node_at(res, k) for k in (KO[4], KO[5], KO[6], KO[7], KO[8])]
        rD = math.isqrt(KL.hiv(ly, D4) * ONE) + 1 if D4[2] < ly.HALF else None
        if rD is not None and all(m[2] < ly.HALF for m in (L2, L1, N2, N1)):
            wl, wn = KL.hiv(ly, L1) * rD // ONE + 1, KL.hiv(ly, N1) * rD // ONE + 1
            loL, hiL = KL.lo_best(ly, L2) - wl, KL.hiv(ly, L2) + wl
            loN, hiN = KL.lo_best(ly, N2) - wn, KL.hiv(ly, N2) + wn
            lo, hi = kap_bounds(T0q / 2 ** 30, T1q / 2 ** 30)
            info = dict(w=round(f(rD) / 2, 4), L=[round(f(loL) / 2, 4), round(f(hiL) / 2, 4)], N=[round(f(loN) / 2, 4), round(f(hiN) / 2, 4)], kap=[lo / 1024, None if hi is None else hi / 1024])
            if loL > 0 and hiN * 1024 < lo * loL:
                out.append('K1')
            if hi is not None and loN > 0 and hiL * hi < 1024 * loN:
                out.append('K2')
            if loL > 0 and hiN < 9 * loL:
                out.append('4')
    else:
        info = dict(why='guard')
    if not out:
        res, ok = R.eval_prog(ly, kp, fins, pins, seeds)
        if ok:
            A2, A1, M2, M1, L2, L1, N2, N1, D4 = [R.node_at(res, k) for k in KO]
            rD = math.isqrt(KL.hiv(ly, D4) * ONE) + 1 if D4[2] < ly.HALF else None
            if rD is not None and all(m[2] < ly.HALF for m in (A2, A1, M2, M1, L2, L1, N2, N1)):
                wid = lambda m, k: R.cm_adde(m, KL.hiv(ly, k) * rD // ONE + 1)
                A, M, L, Nm = wid(A2, A1), wid(M2, M1), wid(L2, L1), wid(N2, N1)
                if KL.lo_ok(ly, A, 1) and P.im_gt_c(ly, M, 0):
                    out.append('1')
    return out, info

def pair_test(kit, E, cell, uc, fi, fj, deg, kap_bounds, pins=None, tries=1, seps=None):

    P = kit.P
    chart, zi, zj = common_chart(fi, fj)
    rel = [abs(a - b) for a, b in zip(zi, zj)]
    order = sorted(range(5), key=lambda k: -rel[k])
    if seps is not None:
        order, tries = seps, len(seps)
    ans = dict(chart=chart, dist=max(rel), rel=[round(v, 4) for v in rel])
    for sep in order[:tries]:
        if rel[sep] < 1e-7:
            break
        sysm = kit.system(chart, sep)
        w0 = sym(zi, zj, sep)
        zt = track_sys(P, sysm, w0)
        if zt is None:
            ans.setdefault('why', 'track')
            continue
        c = dict(chart=chart, z0=w0)
        try:
            res, fit = P.tube_for(c, zt, 1.0, pins or P.G['pins_r'][1.0], sysm=sysm)
        except Exception as ex:
            ans['why'] = 'exception ' + str(ex)[:60]
            continue
        if not res.get('ok'):
            ans.update(why=res.get('reason'), sep=sep, maxB=res.get('maxBrow'))
            continue
        cos, cenD, cv, bv = fit
        t, info = pair_kill(kit, kit.killprog(chart, sep), cv, bv, cenD, res['rad'], pins or P.G['pins_r'][1.0], cell[3], cell[4], kap_bounds)
        ans.update(ok=True, w0=[[complex(v).real, complex(v).imag] for v in w0], sep=sep, maxB=round(res['maxBrow'], 4), relr=res['relr'], tests=t, info=info, why=None if t else 'kill')
        return ans
    return ans
