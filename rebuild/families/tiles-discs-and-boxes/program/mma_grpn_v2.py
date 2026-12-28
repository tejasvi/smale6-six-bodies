import numpy as np

import mma_grph_v3 as GH

T60 = 1 << 60

class Stop(Exception):
    pass

class GroupN(GH.GroupH):
    def nrm(self, ly, w, e):

        R, ok = self.R, [True]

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

    def size(self, ly, N):
        c = abs(complex(self.KL.dig0(ly, N[0]), self.KL.dig0(ly, N[1]))) / T60
        return c, self.KL.hiv(ly, N) / T60 - c

    def unit(self, ly, w, e):
        N = self.nrm(ly, w, e)
        return N is not None and bool(self.KL.lo_ok(ly, N, 1 << 20))

    def exclN(self, ly, n, l, w, klh):
        R = self.R
        kl, kh = klh
        K = R.cm_adde(R.cm_cst(ly, (kl + kh) << 49, 0), ((kh - kl) << 49) + 1)
        out = []
        for sg in (0, 1):
            e = []
            for x, y in zip(n, l):
                m, g = R.cm_mul(ly, K, y)
                if not g:
                    return False, 'guard kap'
                e.append((R.cm_add if sg else R.cm_sub)(x, m))
            N = self.nrm(ly, w, e)
            if N is None:
                return False, 'norm guard'
            out.append(self.size(ly, N))
            if not self.KL.lo_ok(ly, N, 1 << 20):
                return False, 'norm %s %.1e +- %.1e' % ('+-'[sg == 0], *out[-1])
        return True, ' '.join('%.1e+-%.1e' % v for v in out)

    def tubeN(self, c, h, Z, sep, klh, tau=None, pre=None):

        P, R, KL = self.P, self.R, self.KL
        ly, k = c['ly'], len(Z)
        tau = tau if tau is not None else self.shift_of(Z, sep, 64)
        sysm = self.system((), k, sep, tau)
        zt = self.track(P, sysm, self.lift(Z, sep, tau))
        if zt is None:
            return None, 'group track'
        tail = max(float(P.taylor3(z, P.G['N'], 6)[1]) / (float(np.mean(np.abs(z))) + .05) for z in zt)
        if pre is not None and tail > pre:
            return None, 'group tail %.1e' % tail
        why = {}

        def after(cen, rad):
            f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(cen, rad)]
            w = f[:k]
            rho = self.rho_min(ly, w)
            if rho is None:
                why['w'] = 'roots'
                raise Stop('roots')
            why['rho'] = round(rho / T60, 4)
            Z0 = R.cm_cst(ly, 0, 0)
            for j in (0, 1):
                if not self.unit(ly, w, self.coef(ly, f, k, sep, tau, j)):
                    raise Stop('coordinate %d vanishes' % j)
            good = False
            for j in (0, 1):
                m = self.coef(ly, f, k, sep, tau, j)
                if k == 2:
                    good = good or (m[1][2] < ly.HALF and bool(KL.lo_ok(ly, m[1], 1 << 20)))
                else:
                    a, g = R.cm_mul(ly, m[2], w[2])
                    good = good or (g and self.unit(ly, w, [R.cm_add(m[1], a), R.cm_smul(-1, m[2]), Z0]) and self.unit(ly, w, [m[1], R.cm_smul(2, m[2]), Z0]))
            if not good:
                raise Stop('x and y may agree at two members')
            prog, KO = self.kprog((), k, sep, tau)
            res, ok = R.eval_prog(ly, prog, f, c['PINS'], [])
            if not ok:
                why['w'] = 'guard'
                return None
            V = [R.node_at(res, q) for q in KO]
            if any(not m[2] < ly.HALF for m in V):
                why['w'] = 'size'
                return None
            g, w2 = self.exclN(ly, V[:k], V[k:], w, klh)
            why['w'] = w2
            if not g:
                raise Stop(w2)
            return dict(rho=rho, note=w2)
        try:
            t, w = self.SDA.tube(ly, sysm, zt, c['PINS'], h, after)
        except Stop as ex:
            return None, '%s rho %s tail %.1e' % (ex, why.get('rho'), tail)
        except Exception as ex:
            return None, 'exception group %s %s' % (type(ex).__name__, str(ex)[:100])
        if t is None:
            return None, '%s %s rho %s tail %.1e' % (w, why.get('w'), why.get('rho'), tail)
        return dict(grph=k, chart=(), sep=sep, tau=tau, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], tail=tail, **t['kill']), None

    def discsN(self, ly, t, LIN, unp):

        R, k = self.R, t['grph']
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(t['cen'], t['rad'])]
        out = []
        for j in range(5):
            v = self.coef(ly, f, k, t['sep'], t['tau'], j)
            H = self.hullz(ly, v, t['rho'])
            if H is None:
                continue
            q = [unp(ly, H).get(e, (0, 0)) for e in LIN]
            d = R.cm_sub(H, self.lin_model(ly, q))
            if d[2] < ly.HALF:
                r = int(self.KL.hiv(ly, d))
                out.append((j, q[0], q[1], q[2], q[3], r + (r >> 24) + 4096))
        return out
