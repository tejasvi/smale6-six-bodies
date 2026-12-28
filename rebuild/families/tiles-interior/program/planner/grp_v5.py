import numpy as np

import cell_v1 as C1
import fast_lib_v1 as F
import fmir_v1 as M
from fastplan_v2 import TOP, half, icbrt_dn, icbrt_up
from grp_v1 import KEYS, SG, T60, Grp, KBd, Num, nleaf, substC

LOW = 1 << 4

def kap_data(P, Tc, dT):

    cn, hn, k = P
    T1 = Tc - ((-dT * (cn[2] + hn[2])) >> k)
    T0 = Tc + ((dT * (cn[2] - hn[2])) >> k)
    th, tl = icbrt_up(T1 << 60), icbrt_dn(T0 << 60)
    kl = ((1 << 10) * ((th << 30) ** 3 + (th ** 2 + (1 << 60)) ** 3)) // (th << 30) ** 3
    kh = -((-(1 << 10) * ((tl << 30) ** 3 + (tl ** 2 + (1 << 60)) ** 3)) // (tl << 30) ** 3)
    return (5, T1, th, kl, T0, tl, kh)

class Grp3(Grp):
    def nrm(self, ly, w, e):

        R = self.X.R
        ok = [True]

        def mul(a, b):
            m, g = R.cm_mul(ly, a, b)
            ok[0] = ok[0] and bool(g)
            return m
        A, S = R.cm_add, R.cm_sub
        if len(w) == 2:
            N = S(mul(e[0], A(e[0], mul(e[1], w[1]))), mul(mul(e[1], e[1]), w[0]))
        else:
            X = lambda f: [mul(f[2], w[0]), A(f[0], mul(f[2], w[1])), A(f[1], mul(f[2], w[2]))]
            f = X(e)
            g = X(f)
            N = A(S(mul(e[0], S(mul(f[1], g[2]), mul(f[2], g[1]))), mul(e[1], S(mul(f[0], g[2]), mul(f[2], g[0])))), mul(e[2], S(mul(f[0], g[1]), mul(f[1], g[0]))))
        return N if ok[0] and N[2] < ly.HALF else None

    def unit(self, ly, w, e):
        N = self.nrm(ly, w, e)
        return N is not None and bool(self.X.KL.lo_ok(ly, N, LOW))

    def pm(self, ly, n, l, d):

        R = self.X.R
        K = R.cm_adde(R.cm_cst(ly, (d[3] + d[6]) << 49, 0), ((d[6] - d[3]) << 49) + 1)
        a, b = [], []
        for x, y in zip(n, l):
            m, g = R.cm_mul(ly, K, y)
            if not g:
                return None
            a.append(R.cm_sub(x, m))
            b.append(R.cm_add(x, m))
        return a, b

    def tree(self, ly, N, L, w, Tc, dT, most=96, deep=12):
        cnt, last = [0], ['']
        KL = self.X.KL

        def rec(P, dep):
            if cnt[0] > most:
                return None
            n, l, v = [[substC(ly, m, P) for m in q] for q in (N, L, w)]
            d = kap_data(P, Tc, dT)
            q = self.pm(ly, n, l, d)
            Ns = [self.nrm(ly, v, e) for e in q] if q else [None]
            if all(x is not None and KL.lo_ok(ly, x, LOW) for x in Ns):
                cnt[0] += 1
                return ('leaf', d, 0)
            if dep >= deep or any(x is None for x in Ns):
                last[0] = 'depth %d norms %s' % (dep, ' '.join('%.1e+-%.1e' % (abs(complex(KL.dig0(ly, x[0]), KL.dig0(ly, x[1]))) / T60, KL.hiv(ly, x) / T60 - abs(complex(KL.dig0(ly, x[0]), KL.dig0(ly, x[1]))) / T60) if x is not None else 'guard' for x in Ns))
                return None
            var = [0.0, 0.0, 0.0]
            for m in Ns:
                sz = abs(complex(KL.dig0(ly, m[0]), KL.dig0(ly, m[1]))) + 1.0
                for c in (m[0], m[1]):
                    for a, x in (ly.unpack(c) if c else {}).items():
                        for ax in range(3):
                            if a[ax]:
                                var[ax] += abs(x) / sz
                var[2] += m[3] / sz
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
        w = f[:k]
        rho = self.rho_min(ly, w)
        if rho is None:
            return None, 'roots'
        Z0 = R.cm_cst(ly, 0, 0)
        for q in [0, 1] + [2 + KEYS.index(z) for z in ch]:
            if not self.unit(ly, w, self.coef(ly, f, k, s, tau, q)):
                return None, 'coordinate %d vanishes' % q
        good = False
        for q in (0, 1):
            m = self.coef(ly, f, k, s, tau, q)
            if k == 2:
                good = good or (m[1][2] < ly.HALF and bool(KL.lo_ok(ly, m[1], LOW)))
            else:
                a, g = R.cm_mul(ly, m[2], w[2])
                good = good or (g and self.unit(ly, w, [R.cm_add(m[1], a), R.cm_smul(-1, m[2]), Z0]) and self.unit(ly, w, [m[1], R.cm_smul(2, m[2]), Z0]))
        if not good:
            return None, 'x and y may agree at two members'
        prog, KO = self.kprog(ch, k, s, tau)
        res, ok = R.eval_prog(ly, prog, f, c['PINS'], [])
        if not ok:
            return None, 'guard'
        V = [R.node_at(res, q) for q in KO]
        if any(not m[2] < ly.HALF for m in V):
            return None, 'size'
        t, wh = self.tree(ly, V[:k], V[k:], w, c['Tcq'], c['dTq'])
        return (dict(rho=rho, tree=t), None) if t is not None else (None, wh)

    def margin(self, ch, Z, pins, kap):

        o = []
        for z in Z:
            n, l = self.X.PDT.V1.kq(Num([np.array([v]) for v in z], pins), '12' in ch, '13' in ch)
            a, b = complex(np.ravel(n)[0]), complex(np.ravel(l)[0]) * kap
            o.append(min(abs(a - b), abs(a + b)) / (abs(a) + abs(b) + 1e-300))
        return min(o)

    def mirror(self, cc, sysm, zt, n, dc=6, dr=10):

        N = cc.N
        C = F.fft3(np.stack(zt)[None], N)
        K, _ = F.cut(C, N, dc)
        cv = F.values(K, N)
        J = sysm.Jnum([cv[:, z] for z in range(n)], self.X.P.base(1.0, 1.0))
        Jm = np.empty((1, N ** 3, n, n), dtype=complex)
        for u in range(n):
            for v in range(n):
                Jm[:, :, u, v] = J[u][v]
        KY, _ = F.cut(F.fft3(np.moveaxis(np.linalg.inv(Jm), 1, -1), N), N, dc)
        cen = [M.poly(K[:, z, :dc + 1, :dc + 1, :dc + 1]) for z in range(n)]
        Y = [[M.poly(KY[:, u, v, :dc + 1, :dc + 1, :dc + 1]) for v in range(n)] for u in range(n)]
        ct = M.Contr(sysm, cen, Y, [C1.cutf(p, dc) for p in cc.pin[dr]], dc)
        rho = M.residual(sysm, cen, Y, cc.pin[dr], dr)
        ok, rad, BB, lam = M.radii(ct, rho)
        return bool(ok[0]), float(lam[0]), float(np.max(rho[0]))

    def hull0(self, Fs):

        k = len(Fs)
        ch, Z = self.chart_of(Fs)
        sp = [min(abs(Z[u][q] - Z[v][q]) for u in range(k) for v in range(u)) for q in range(5)]
        s = int(np.argmax(sp))
        m = complex(np.mean([z[s] for z in Z]))
        tau = tuple(int(round(v * 64)) * (T60 // 64) for v in (m.real, m.imag))
        w = self.lift(Z, s, tau)
        h = [abs(v) for v in w[:k]]
        lo, up = 0.0, 32.0
        for _ in range(60):
            r = (lo + up) / 2
            lo, up = (r, up) if sum(v * r ** i for i, v in enumerate(h)) > r ** k else (lo, r)
        cen, rad = [], []
        for j in range(5):
            if j == s:
                cen.append(complex(tau[0] / T60, tau[1] / T60))
                rad.append(up)
            else:
                p = k * ((j if j < s else j - 1) + 1)
                cen.append(w[p])
                rad.append(sum(abs(w[p + i]) * up ** i for i in range(1, k)))
        return ch, cen, rad

    def tube(self, c, Fs, N, seps=2, cc=None):
        X, P = self.X, self.X.P
        k = len(Fs)
        ch, Z = self.chart_of(Fs)
        b0 = [np.array([complex(np.ravel(v)[0])]) for v in P.base(0.0, 0.0)]
        Tm = c['Tcq'] / 2.0 ** 30
        kap = 1 + (Tm ** (1 / 3) + Tm ** (-1 / 3)) ** 3
        mg = self.margin(ch, Z, b0, kap)
        if mg < 1e-5:
            return None, 'a member meets the exclusion (%.1e)' % mg
        tau_of = lambda q: tuple(int(round(v * 64)) * (T60 // 64) for v in (lambda m: (m.real, m.imag))(complex(np.mean([z[q] for z in Z]))))
        sp = [min(abs(Z[u][q] - Z[v][q]) for u in range(k) for v in range(u)) for q in range(5)]
        out = 'no separating coordinate'
        for s in sorted(range(5), key=lambda q: -sp[q])[:seps]:
            if sp[s] < 1e-9:
                continue
            tau = tau_of(s)
            sysm = self.system(ch, k, s, tau)
            st = F.series_track(P, ch, np.array([self.lift(Z, s, tau)], dtype=complex), N, sysm=sysm, jmax=0.9)
            if not st['ok'][0]:
                out = 's%d track' % s
                continue
            w2, _ = F.newton_b(sysm, [np.asarray(st['z'][q][0])[None, :].copy() for q in range(5 * k)], P.base(1.0, 1.0), 2)
            zt = [v[0] for v in w2]
            if cc is not None:
                try:
                    ok, lam, rr = self.mirror(cc, sysm, zt, 5 * k)
                except np.linalg.LinAlgError:
                    ok, lam, rr = False, 99.0, 0.0
                if not ok:
                    out = 's%d contraction %.2f residual %.1e' % (s, lam, rr)
                    continue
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
                out = 's%d %s %s (margin %.1e)' % (s, w, why.get('w'), mg)
                if why.get('w'):
                    break
                continue
            return dict(k=k, chart=ch, sep=s, tau=tau, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], rho=t['kill']['rho'], tree=t['kill']['tree'], nrm=True), None
        return None, out
