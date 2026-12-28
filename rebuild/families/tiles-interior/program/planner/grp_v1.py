import math

import numpy as np

import fast_lib_v1 as F
from fastplan_v2 import TOP, half, leaf_data
from treep_v1 import table

T60 = 1 << 60
KEYS = ('12', '13', '23')
SG = np.array([1, 1, -1, -1, -1])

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

def substC(ly, M, P):

    if P == TOP:
        return M
    k = P[2]
    Q = 1 << (3 * k * ly.d)
    tab = table(ly, P)
    parts, L, err = [], 0, 0
    for c in (M[0], M[1]):
        T = {}
        for a, v0 in (ly.unpack(c) if c else {}).items():
            if v0:
                for q, v in tab[tuple(a)]:
                    T[q] = T.get(q, 0) + v0 * v
        nd = {q: (2 * v + Q) // (2 * Q) for q, v in T.items()}
        L += sum(abs(v) for v in nd.values())
        err += sum(abs(v - Q * nd[q]) for q, v in T.items())
        parts.append(ly.pack(nd) if nd else 0)
    return parts[0], parts[1], L, M[3] + -(-err // Q)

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

class Grp:
    def __init__(self, X):
        self.X = X
        self.sys, self.kp = {}, {}

    def system(self, ch, k, s, tau):
        P = self.X.P
        key = (ch, k, s, tau, P.G['ly'].ONE)
        if key not in self.sys:
            def f(Bd):
                rs = P.rows_a(KBd(Bd, k, s, tau), ch)
                return [v if v is not None else Bd.cst(0, 0) for r in rs for v in r]
            self.sys[key] = P.System(P.G['ly'].ONE, 5 * k, f)
        return self.sys[key]

    def kprog(self, ch, k, s, tau):
        P = self.X.P
        key = (ch, k, s, tau)
        if key not in self.kp:
            Bk = P.Builder(T60, 5 * k)
            n, l = self.X.PDT.V1.kq(KBd(Bk, k, s, tau), '12' in ch, '13' in ch)
            fl = [v if v is not None else Bk.cst(0, 0) for v in list(n) + list(l)]
            prog, pos = Bk.emit(fl)
            self.kp[key] = (prog, [pos[o] for o in fl])
        return self.kp[key]

    @staticmethod
    def chart_of(Fs):

        ch = tuple(c for q, c in enumerate(KEYS) if np.prod([abs(f[2 + q]) for f in Fs]) > 1.0 and min(abs(f[2 + q]) for f in Fs) > 0.35)
        return ch, [np.array([f[0], f[1]] + [(1 / v if c in ch else v) for c, v in zip(KEYS, f[2:])], dtype=complex) for f in Fs]

    @staticmethod
    def lift(Z, s, tau):
        k = len(Z)
        t = np.array([z[s] for z in Z], dtype=complex) - complex(tau[0] / T60, tau[1] / T60)
        c = np.poly(t)
        out = [-c[k - i] for i in range(k)]
        V = np.vander(t, k, increasing=True)
        for q in range(5):
            if q != s:
                out += list(np.linalg.solve(V, np.array([z[q] for z in Z], dtype=complex)))
        return [complex(v) for v in out]

    def rho_min(self, ly, w):

        k = len(w)
        if any(not m[2] < ly.HALF for m in w):
            return None
        h = [self.X.KL.hiv(ly, m) + 4 for m in w]
        f = lambda r: sum(v / T60 * r ** i for i, v in enumerate(h)) - r ** k
        up = 1e-9
        while f(up) >= 0:
            up *= 2
            if up > 16:
                return None
        lo = up / 2
        for _ in range(70):
            md = (lo + up) / 2
            lo, up = (md, up) if f(md) >= 0 else (lo, md)
        rho = int(up * (1 + 2e-6) * T60) + 16
        ok = h[0] * T60 + h[1] * rho <= rho * rho if k == 2 else h[0] * T60 ** 2 + h[1] * rho * T60 + h[2] * rho * rho <= rho ** 3
        return rho if ok else None

    def hull(self, ly, v, rho):

        if any(not m[2] < ly.HALF for m in v[1:]):
            return None
        h = [self.X.KL.hiv(ly, m) for m in v]
        e = h[1] * rho // T60 + 1 if len(v) == 2 else (h[1] * rho * T60 + h[2] * rho * rho) // T60 ** 2 + 1
        return self.X.R.cm_adde(v[0], e)

    def coef(self, ly, f, k, s, tau, q):
        R = self.X.R
        if q == s:
            return [R.cm_cst(ly, *tau), R.cm_cst(ly, T60, 0)] + [R.cm_cst(ly, 0, 0)] * (k - 2)
        p = (q if q < s else q - 1) + 1
        return [f[k * p + i] for i in range(k)]

    def kill(self, ly, N, L, d):

        R, KL = self.X.R, self.X.KL
        kd, _, _, kl, _, _, kh = d
        conj = lambda M: (M[0], -M[1], M[2], M[3])
        if kd == 1:
            p, ok = R.cm_mul(ly, N, conj(L))
            return ok and p[2] < ly.HALF and bool(KL.lo_ok(ly, (p[1], 0, p[2], p[3]), 1 << 20))
        (a, oa), (b, ob) = R.cm_mul(ly, N, conj(N)), R.cm_mul(ly, L, conj(L))
        if not (oa and ob) or kd == 3 and kh == 0:
            return False
        M = R.cm_sub(R.cm_smul(kl * kl, b), R.cm_smul(1 << 20, a)) if kd == 2 else R.cm_sub(R.cm_smul(1 << 20, a), R.cm_smul(kh * kh, b))
        M = (M[0], 0, M[2], M[3])
        c0 = KL.dig0(ly, M[0])
        Df = R.cm_sub((c0, 0, abs(c0), 0), M)
        return Df[2] < ly.HALF and KL.hiv(ly, Df) * (1 + 1e-6) + (1 << 24) < max(c0, 0)

    def tree(self, ly, N, L, w, Tc, dT, most=24, deep=7):

        cnt, last = [0], ['']

        def rec(P, dep):
            if cnt[0] > most:
                return None
            n, l, v = [[substC(ly, m, P) for m in q] for q in (N, L, w)]
            rho = self.rho_min(ly, v)
            hn, hl = (self.hull(ly, n, rho), self.hull(ly, l, rho)) if rho else (None, None)
            if hn is not None and hl is not None:
                for kd in (2, 1, 3):
                    T0 = Tc + ((dT * (P[0][2] - P[1][2])) >> P[2])
                    if kd == 3 and T0 <= 1 << 12:
                        continue
                    d = leaf_data(kd, P, Tc, dT)
                    if self.kill(ly, hn, hl, d):
                        cnt[0] += 1
                        return ('leaf', d, rho)
            if dep >= deep:
                last[0] = 'rho %.3f' % (rho / T60 if rho else -1)
                if hn is not None and hl is not None:
                    dg = lambda m: complex(self.X.KL.dig0(ly, m[0]), self.X.KL.dig0(ly, m[1])) / T60
                    n0, l0 = dg(hn), dg(hl)
                    rn, rl = self.X.KL.hiv(ly, hn) / T60 - abs(n0), self.X.KL.hiv(ly, hl) / T60 - abs(l0)
                    d2, d3 = leaf_data(2, P, Tc, dT), leaf_data(3, P, Tc, dT)
                    last[0] += ' num %.3e+-%.1e L0x %.3e+-%.1e quotient %.3f limits %.3f %.3f sin %.3f' % (abs(n0), rn, abs(l0), rl, abs(n0 / l0), d2[3] / 2.0 ** 10, d3[6] / 2.0 ** 10, abs((n0 * l0.conjugate()).imag) / abs(n0 * l0))
                return None
            var = [0.0, 0.0, 0.0]
            for ms in (n, l, v):
                sz = sum(abs(complex(self.X.KL.dig0(ly, m[0]), self.X.KL.dig0(ly, m[1]))) for m in ms) + 1.0
                for m in ms:
                    for c in (m[0], m[1]):
                        for a, x in (ly.unpack(c) if c else {}).items():
                            for ax in range(3):
                                if a[ax]:
                                    var[ax] += abs(x) / sz
            ax = int(np.argmax(var))
            lo = rec(half(P, ax, -1), dep + 1)
            if lo is None:
                return None
            up = rec(half(P, ax, 1), dep + 1)
            return None if up is None else (ax, lo, up)
        t = rec(TOP, 0)
        return (t, None) if t is not None else (None, 'no tree (%d leaves, %s)' % (cnt[0], last[0]))

    def check(self, c, ch, k, s, tau, cen, rad):

        X = self.X
        R, KL, ly = X.R, X.KL, c['ly']
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(cen, rad)]
        rho = self.rho_min(ly, f[:k])
        if rho is None:
            return None, 'roots'
        for q in [0, 1] + [2 + KEYS.index(z) for z in ch]:
            h = self.hull(ly, self.coef(ly, f, k, s, tau, q), rho)
            if h is None or not KL.lo_ok(ly, h, 1 << 30):
                return None, 'coordinate %d may vanish' % q
        good = False
        for q in (0, 1):
            m = self.coef(ly, f, k, s, tau, q)
            c1 = m[1] if k == 2 else R.cm_adde(m[1], KL.hiv(ly, m[2]) * 2 * rho // T60 + 1)
            good = good or (m[-1][2] < ly.HALF and bool(KL.lo_ok(ly, c1, 1 << 20)))
        if not good:
            return None, 'x and y may agree at two members'
        prog, KO = self.kprog(ch, k, s, tau)
        res, ok = R.eval_prog(ly, prog, f, c['PINS'], [])
        if not ok:
            return None, 'guard'
        V = [R.node_at(res, q) for q in KO]
        if any(not m[2] < ly.HALF for m in V):
            return None, 'size'
        t, w = self.tree(ly, V[:k], V[k:], f[:k], c['Tcq'], c['dTq'])
        return (dict(rho=rho, tree=t), None) if t is not None else (None, w)

    def room(self, ch, k, s, tau, Z, pins, kap):

        zt = [np.array([v]) for v in self.lift(Z, s, tau)]
        n, l = self.X.PDT.V1.kq(KBd(Num(zt, pins), k, s, tau), '12' in ch, '13' in ch)
        n, l = [[complex(np.ravel(v)[0]) if v is not None else 0j for v in q] for q in (n, l)]
        h, r = [abs(v[0]) for v in zt[:k]], 1e-6
        while sum(v * r ** i for i, v in enumerate(h)) >= r ** k:
            r *= 1.02
        vn, vl = [sum(abs(c) * r ** i for i, c in enumerate(q) if i) for q in (n, l)]
        a, b = abs(n[0]), abs(l[0])
        q = [(a + vn) / (kap * (b - vl)) if b > vl else 99.0, kap * (b + vl) / (a - vn) if a > vn else 99.0]
        im = abs((n[0] * np.conj(l[0])).imag)
        q.append((a * vl + b * vn + vn * vl) / im if im > 0 else 99.0)
        return min(q), r

    def tube(self, c, Fs, N, seps=3):

        X, P = self.X, self.X.P
        k = len(Fs)
        ch, Z = self.chart_of(Fs)
        sp = [min(abs(Z[u][q] - Z[v][q]) for u in range(k) for v in range(u)) for q in range(5)]
        b0 = [np.array([complex(np.ravel(v)[0])]) for v in P.base(0.0, 0.0)]
        Tm = c['Tcq'] / 2.0 ** 30
        kap = 1 + (Tm ** (1 / 3) + Tm ** (-1 / 3)) ** 3 if Tm > 0 else 1e9
        tau_of = lambda q: tuple(int(round(v * 64)) * (T60 // 64) for v in (lambda m: (m.real, m.imag))(complex(np.mean([z[q] for z in Z]))))
        rm = {}
        for q in range(5):
            try:
                rm[q] = self.room(ch, k, q, tau_of(q), Z, b0, kap)[0] if sp[q] > 1e-9 else 99.0
            except np.linalg.LinAlgError:
                rm[q] = 99.0
        order = sorted(range(5), key=lambda q: rm[q])
        if rm[order[0]] >= 1.0:
            return None, 'exclusion fails over the members (%.2f)' % rm[order[0]]
        out = 'no separating coordinate'
        for s in order[:seps]:
            if rm[s] >= 1.0:
                continue
            tau = tau_of(s)
            sysm = self.system(ch, k, s, tau)
            st = F.series_track(P, ch, np.array([self.lift(Z, s, tau)], dtype=complex), N, sysm=sysm, jmax=0.9)
            if not st['ok'][0]:
                out = 's%d track' % s
                continue
            w2, _ = F.newton_b(sysm, [np.asarray(st['z'][q][0])[None, :].copy() for q in range(5 * k)], P.base(1.0, 1.0), 2)
            zt = [v[0] for v in w2]
            why = {}

            def after(cen, rad):
                r, w = self.check(c, ch, k, s, tau, cen, rad)
                why['w'] = w
                return r
            try:
                t, w = X.SDA.tube(c['ly'], sysm, zt, c['PINS'], c['H'], after)
            except Exception as ex:
                out = 's%d exception %s %s' % (s, type(ex).__name__, str(ex)[:60])
                continue
            if t is None:
                out = 's%d %s %s' % (s, w, why.get('w'))
                continue
            return dict(k=k, chart=ch, sep=s, tau=tau, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], rho=t['kill']['rho'], tree=t['kill']['tree']), None
        return None, out

def nleaf(t):
    return 1 if t[0] == 'leaf' else nleaf(t[1]) + nleaf(t[2])
