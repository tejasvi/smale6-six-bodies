import math

import numpy as np

T60 = 1 << 60

class KBd:

    def __init__(self, Bd, k, sep, x0=(0, 0)):
        self.B, self.k, self.sep, self.x0 = Bd, k, sep, x0
        self.r = [Bd.fv(i) for i in range(k)]
        self.o = Bd.one()
        self.oth = [j for j in range(5) if j != sep]

    def fv(self, j):
        if j == self.sep:
            return [None if self.x0 == (0, 0) else self.B.cst(*self.x0), self.o] + [None] * (self.k - 2)
        q = self.oth.index(j) + 1
        return [self.B.fv(self.k * q + i) for i in range(self.k)]

    def pv(self, i):
        return [self.B.pv(i)] + [None] * (self.k - 1)

    def one(self):
        return [self.o] + [None] * (self.k - 1)

    def _m(self, a, b):
        if a is None or b is None:
            return None
        if a is self.o:
            return b
        if b is self.o:
            return a
        return self.B.mul(a, b)

    def _a(self, a, b):
        return b if a is None else (a if b is None else self.B.add(a, b))

    def add(self, p, q):
        return [self._a(a, b) for a, b in zip(p, q)]

    def neg(self, p):
        return [None if a is None else self.B.neg(a) for a in p]

    def sub(self, p, q):
        return [a if b is None else (self.B.neg(b) if a is None else self.B.sub(a, b)) for a, b in zip(p, q)]

    def smul(self, c, p):
        return [None if a is None else self.B.smul(c, a) for a in p]

    def mul(self, p, q):
        k = self.k
        c = [None] * (2 * k - 1)
        for i in range(k):
            for j in range(k):
                c[i + j] = self._a(c[i + j], self._m(p[i], q[j]))
        for d in range(2 * k - 2, k - 1, -1):
            if c[d] is not None:
                for i in range(k):
                    c[d - k + i] = self._a(c[d - k + i], self._m(c[d], self.r[i]))
        return c[:k]

class Num:

    def __init__(self, f, p):
        self.f, self.p, self.u = f, p, np.ones_like(f[0])

    def fv(self, i): return self.f[i]
    def pv(self, i): return self.p[i]
    def one(self): return self.u
    def cst(self, a, b): return complex(a / T60, b / T60) * self.u
    def mul(self, a, b): return a * b
    def add(self, a, b): return a + b
    def sub(self, a, b): return a - b
    def neg(self, a): return -a
    def smul(self, c, a): return c * a

class GroupKit:
    def __init__(self, P, R, KL, V4, PG, SDA, kq, track_sys):
        self.P, self.R, self.KL, self.V4, self.PG, self.SDA, self.kq, self.track = P, R, KL, V4, PG, SDA, kq, track_sys
        self.sys, self.kp = {}, {}

    def system(self, chart, k, sep, x0=(0, 0)):
        key = (chart, k, sep, x0, self.P.G['ly'].ONE)
        if key not in self.sys:
            def f(Bd):
                rs = self.P.rows_a(KBd(Bd, k, sep, x0), chart)
                return [v if v is not None else Bd.cst(0, 0) for r in rs for v in r]
            self.sys[key] = self.P.System(self.P.G['ly'].ONE, 5 * k, f)
        return self.sys[key]

    def kprog(self, chart, k, sep, x0=(0, 0)):
        key = (chart, k, sep, x0, self.P.G['ly'].ONE)
        if key not in self.kp:
            Bk = self.P.Builder(self.P.G['ly'].ONE, 5 * k)
            n, l = self.kq(KBd(Bk, k, sep, x0), '12' in chart, '13' in chart)
            fl = [v if v is not None else Bk.cst(0, 0) for v in list(n) + list(l)]
            prog, pos = Bk.emit(fl)
            self.kp[key] = (prog, [pos[o] for o in fl])
        return self.kp[key]

    @staticmethod
    def lift(Z, sep, x0=(0, 0)):
        k = len(Z)
        t = np.array([z[sep] for z in Z], dtype=complex) - complex(x0[0] / T60, x0[1] / T60)
        c = np.poly(t)
        out = [-c[k - i] for i in range(k)]
        V = np.vander(t, k, increasing=True)
        for j in range(5):
            if j != sep:
                out += list(np.linalg.solve(V, np.array([z[j] for z in Z], dtype=complex)))
        return [complex(v) for v in out]

    def hiL(self, ly, rho, M):
        h, ok = 0, True
        for m in reversed(M):
            h = int(self.KL.hiv(ly, m)) + (h * rho // T60 + 1)
            h += 2
            ok = ok and m[2] < ly.HALF
        return h, ok

    def linC(self, ly, t0, c, M):
        R = self.R
        out, ok = [], True
        cur = c
        for s in M:
            p, o = R.cm_mul(ly, t0, s)
            ok = ok and o
            out.append(R.cm_add(cur, p))
            cur = s
        out.append(cur)
        return out, ok

    def shC(self, ly, t0, M):
        out, ok = [], True
        for c in reversed(M):
            out, o = self.linC(ly, t0, c, out)
            ok = ok and o
        return out, ok

    def smC(self, ly, t0, M):
        R = self.R
        out, ok = [], True
        for c in reversed(M):
            if not out:
                out = [R.cm_add(c, t0)]
                continue
            new, cur = [], c
            for s in out:
                p, o = R.cm_mul(ly, t0, s)
                ok = ok and o
                new.append(R.cm_add(cur, p))
                cur = s
            new.append(R.cm_add(cur, t0))
            out = new
        return out, ok

    def mulC(self, ly, r, a, b):
        R = self.R
        zero = R.cm_cst(ly, 0, 0)
        acc, ok = [zero] * len(b), True
        for z in reversed(a):
            la = acc[-1]
            u = []
            for i in range(len(b)):
                q, o = R.cm_mul(ly, la, r[i])
                ok = ok and o
                u.append(R.cm_add(zero if i == 0 else acc[i - 1], q))
            new = []
            for i, y in enumerate(b):
                q, o = R.cm_mul(ly, z, y)
                ok = ok and o
                new.append(R.cm_add(q, u[i]))
            acc = new
        return acc, ok

    def coM(self, ly, f, k, sep, j, x0=(0, 0)):
        R = self.R
        if j == sep:
            return [R.cm_cst(ly, *x0), R.cm_cst(ly, T60, 0)]
        q = (j if j < sep else j - 1) + 1
        return [f[k * q + i] for i in range(k)]

    def hull(self, ly, f, k):
        R = self.R
        c = f[k - 1]
        t0 = tuple(int(round(self.KL.dig0(ly, c[i]) / k / (1 << 40))) << 40 for i in (0, 1))
        tm = R.cm_cst(ly, *t0)
        G, ok = self.smC(ly, tm, [R.cm_smul(-1, f[i]) for i in range(k)])
        if not ok:
            return None
        hi = [self.KL.hiv(ly, m) / T60 for m in G]
        lo_, up = 1e-9, 1.0
        F = lambda r: sum(h * r ** j for j, h in enumerate(hi)) - r ** k
        while F(up) >= 0 and up < 64:
            up *= 2
        if up >= 64:
            return None
        for _ in range(80):
            md = (lo_ + up) / 2
            lo_, up = (md, up) if F(md) >= 0 else (lo_, md)
        rho = int(up * (1 + 1e-7) * T60) + (1 << 20)
        h, ok = self.hiL(ly, rho, G)
        if not ok or not h * 2 ** (60 * (k - 1)) < rho ** k:
            return None
        return dict(t0=t0, tm=tm, rho=rho)

    def check(self, ly, f, pins, chart, k, sep, kl, kh, H, zt, base, x0=(0, 0)):

        R, KL, V4, PG, P = self.R, self.KL, self.V4, self.PG, self.P
        dn = lambda v: max(int(v) - (int(v) >> 24) - 1, 0)
        nl = [0] * 5
        for j in [0, 1] + [{'12': 2, '13': 3, '23': 4}[z] for z in chart]:
            S, ok = self.shC(ly, H['tm'], self.coM(ly, f, k, sep, j, x0))
            l = dn(KL.lo_best(ly, S[0]))
            h, o = self.hiL(ly, H['rho'], S[1:])
            if not ok or not o or not h * H['rho'] // T60 + 1 < l:
                return None, 'coordinate %d may vanish' % j
            nl[j] = l
        prog, KO = self.kprog(chart, k, sep, x0)
        res, ok = R.eval_prog(ly, prog, f, pins, [])
        if not ok:
            return None, 'guard'
        X = [R.node_at(res, q) for q in KO]
        Nm, Lm = X[:k], X[k:]
        n, l = self.kq(KBd(Num(zt, base), k, sep, x0), '12' in chart, '13' in chart)
        sh = zt[0].shape
        z0 = np.zeros(sh, dtype=complex)
        n, l = [np.broadcast_to(z0 if v is None else v, sh) for v in n], [np.broadcast_to(z0 if v is None else v, sh) for v in l]
        r = [f[i] for i in range(k)]
        hints, room = [], []
        for c in (-(kl + kh), kl + kh):
            V = [2048 * a + c * b for a, b in zip(n, l)]
            cols, cur = [], V
            for _ in range(k):
                cols.append(np.stack(cur, -1))
                la = cur[-1]
                cur = [la * zt[0]] + [cur[i - 1] + la * zt[i] for i in range(1, k)]
            M = np.stack(cols, -1)
            e0 = np.zeros(sh + (k, 1), dtype=complex); e0[..., 0, 0] = 1
            try:
                I = np.linalg.solve(M, e0)[..., 0]
                co = [PG.to_model(ly, P.taylor3(I[..., i], P.G['N'], 6)[0])[1] for i in range(k)]
            except (AssertionError, np.linalg.LinAlgError):
                return None, 'hint'
            hi = [(V4.rnd_abs(p, ly.s, 20), V4.rnd_abs(q, ly.s, 20)) for p, q in co]
            J = [R.cm_mk(ly, *p) for p in hi]
            if not all(o for _, o in J):
                return None, 'hint layout'
            J = [m for m, _ in J]
            VM = [R.cm_add(R.cm_smul(2048, a), R.cm_smul(c, b)) for a, b in zip(Nm, Lm)]
            E, o1 = self.mulC(ly, r, VM, J)
            G, o2 = self.mulC(ly, r, Lm, J)
            E = [R.cm_sub(E[0], R.cm_cst(ly, T60, 0))] + E[1:]
            S, o3 = self.shC(ly, H['tm'], E)
            U, o4 = self.shC(ly, H['tm'], G)
            hS, o5 = self.hiL(ly, H['rho'], S)
            hU, o6 = self.hiL(ly, H['rho'], U)
            v = (hS + (kh - kl) * hU) / T60
            room.append(round(v, 4))
            if not all((o1, o2, o3, o4, o5, o6)) or not hS + (kh - kl) * hU < T60 - (1 << 40):
                return None, 'kill %s (part of V I - 1: %.1e)' % (room, hS / T60)
            hints.append(hi)
        return dict(nl=nl, hm=hints[0], hp=hints[1], room=room), None

    @staticmethod
    def shift_of(Z, sep, grid=16):

        v = np.array([z[sep] for z in Z], dtype=complex)
        m = v.mean()
        return (int(round(m.real * grid)) * (T60 // grid), int(round(m.imag * grid)) * (T60 // grid))

    def tube(self, c, h, chart, sep, Z, kl, kh, pre=None, x0=(0, 0)):

        P, R = self.P, self.R
        ly, k = c['ly'], len(Z)
        sysm = self.system(chart, k, sep, x0)
        zt = self.track(P, sysm, self.lift(Z, sep, x0))
        if zt is None:
            return None, 'group track'
        tail = max(float(P.taylor3(z, P.G['N'], 6)[1]) / (float(np.mean(np.abs(z))) + .05) for z in zt)
        if pre is not None and tail > pre:
            return None, 'group tail %.1e' % tail
        base = [np.broadcast_to(np.asarray(v, dtype=complex), zt[0].shape) for v in P.base(1.0, 1.0)]
        why = {}

        def after(cen, rad):
            f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(cen, rad)]
            H = self.hull(ly, f, k)
            if H is None:
                why['w'] = 'hull'
                return None
            q, w = self.check(ly, f, c['PINS'], chart, k, sep, kl, kh, H, zt, base, x0)
            why['w'] = w
            why['rho'] = H['rho'] / T60
            return None if q is None else dict(q, t0=H['t0'], rho=H['rho'])
        try:
            t, w = self.SDA.tube(ly, sysm, zt, c['PINS'], h, after)
        except Exception as ex:
            return None, 'exception group %s %s' % (type(ex).__name__, str(ex)[:100])
        if t is None:
            return None, '%s %s rho %s tail %.1e' % (w, why.get('w'), why.get('rho'), tail)
        return dict(grp=k, chart=chart, sep=sep, x0=x0, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], tail=tail, **t['kill']), None

    def discs(self, ly, t, lin_model, unp, LIN, kind_of):
        R = self.R
        k, sep, tm = t['grp'], t['sep'], R.cm_cst(ly, *t['t0'])
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(t['cen'], t['rad'])]
        out = []
        for j in range(5):
            M = self.coM(ly, f, k, sep, j, t.get('x0', (0, 0)))
            S, _ = self.shC(ly, tm, M)
            m = unp(ly, S[0])
            q = [m.get(e, (0, 0)) for e in LIN]
            S2, ok = self.shC(ly, tm, [R.cm_sub(M[0], lin_model(ly, q))] + M[1:])
            r, o = self.hiL(ly, t['rho'], S2)
            if not (ok and o):
                return None
            out.append((kind_of(j, t['chart']), q[0], q[1], q[2], q[3], int(r + (r >> 24) + 4096)))
        return out
