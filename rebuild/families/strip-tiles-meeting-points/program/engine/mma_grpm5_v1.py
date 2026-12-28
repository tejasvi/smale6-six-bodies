import numpy as np

import mma_group_v2 as G2
import mma_grpn_v4 as G4

T60 = 1 << 60
Stop = G4.Stop

def km(Bd):

    x, y, g2, g3, g4 = (Bd.fv(j) for j in range(5))
    m1, m2, m3, U2, U3 = (Bd.pv(k) for k in range(5))
    mul, sub, one = Bd.mul, Bd.sub, Bd.one()
    q2, q3, q4 = mul(g2, g2), mul(g3, g3), mul(g4, g4)
    c2, c3, c4 = mul(q2, g2), mul(q3, g3), mul(q4, g4)
    x2 = mul(x, x)
    x3 = mul(x2, x)
    y2 = mul(y, y)
    y3 = mul(y2, y)
    a, b, ab, om = sub(U2, one), sub(U3, one), sub(U2, U3), sub(one, x3)
    A = mul(U3, om)
    t1, t2 = mul(mul(a, x3), c2), mul(mul(b, y3), c3)
    t3 = mul(mul(ab, mul(x3, y3)), c4)
    return mul(m3, sub(sub(t1, t2), t3)), A

class GroupN(G4.GroupN):
    m5first = False

    def m5prog(self, k, sep, tau):
        key = ('km', k, sep, tau, self.P.G['ly'].ONE)
        if key not in self.kp:
            Bk = self.P.Builder(self.P.G['ly'].ONE, 5 * k)
            n, l = km(G2.KBd(Bk, k, sep, tau))
            fl = [v if v is not None else Bk.cst(0, 0) for v in list(n) + list(l)]
            prog, pos = Bk.emit(fl)
            self.kp[key] = (prog, [pos[o] for o in fl])
        return self.kp[key]

    def m5x(self, c, f, w, k, sep, tau, zt):

        R, KL, P, ly = self.R, self.KL, self.P, c['ly']
        prog, KO = self.m5prog(k, sep, tau)
        res, ok = R.eval_prog(ly, prog, f, c['PINS'], [])
        if not ok:
            return None, 'm5 guard'
        V = [R.node_at(res, q) for q in KO]
        F, A = V[:k], V[k:]
        base = P.base(1.0, 1.0)
        nF, nA = km(G2.KBd(G2.Num(zt, base), k, sep, tau))
        W = [complex(np.mean(np.broadcast_to(z, np.broadcast(*zt[:k]).shape))) for z in zt[:k]]
        ts = np.roots([1.0] + [-W[i] for i in range(k - 1, -1, -1)])
        ce = lambda v: 0j if v is None else complex(np.mean(v))
        ev = lambda q, t: sum(ce(v) * t ** i for i, v in enumerate(q))
        Ms = []
        for t in ts:
            d = ev(nA, t)
            if abs(d) < 1e-12:
                return None, 'm5 x^3 = 1'
            Ms.append(ev(nF, t) / d)
        note = 'M5 ' + ' '.join('%.3f%+.3fi' % (m.real, m.imag) for m in Ms)
        if min(m.imag for m in Ms) * max(m.imag for m in Ms) <= 0:
            return None, note + ' both sides'

        c0 = sum(Ms) / k
        best = min((max(abs(m - complex(c0.real, c0.imag * q)) for m in Ms) / abs(c0.imag * q), q) for q in (1.0, 1.15, 1.3, 1.6, 2.0, 3.0))
        u, v = int(round(c0.real * 2 ** 24)) << 36, int(round(c0.imag * best[1] * 2 ** 24)) << 36
        fl = []

        def mul(a, b):
            m, g = R.cm_mul(ly, a, b)
            fl.append(bool(g))
            return m
        S, AD = R.cm_sub, R.cm_add
        mu = R.cm_cst(ly, u, v)
        d = [S(x, mul(mu, y)) for x, y in zip(F, A)]
        X = lambda e: [mul(e[k - 1], w[0])] + [AD(e[i], mul(e[k - 1], w[i + 1])) for i in range(k - 1)]
        if k == 2:
            d1, a1 = X(d), X(A)
            det = lambda e, g: S(mul(e[0], g[1]), mul(e[1], g[0]))
            C = [det(d, d1), AD(det(A, d1), det(d, a1)), det(A, a1)]
        else:
            d1, a1 = X(d), X(A)
            d2, a2 = X(d1), X(a1)
            det = lambda e, g, q: AD(S(mul(e[0], S(mul(g[1], q[2]), mul(g[2], q[1]))), mul(e[1], S(mul(g[0], q[2]), mul(g[2], q[0])))), mul(e[2], S(mul(g[0], q[1]), mul(g[1], q[0]))))
            C = [det(d, d1, d2), AD(det(A, d1, d2), AD(det(d, a1, d2), det(d, d1, a2))), AD(det(A, a1, d2), AD(det(A, d1, a2), det(d, a1, a2))), det(A, a1, a2)]
        if not all(fl) or any(not m[2] < ly.HALF for m in C):
            return None, note + ' size'
        l = int(KL.lo_best(ly, C[k]))
        l -= (l >> 20) + 1
        if l <= 0 or not KL.lo_ok(ly, C[k], l):
            return None, note + ' norm of A'
        VV = abs(v)
        h = [int(KL.hiv(ly, m)) for m in C[:k]]
        le = sum(h[j] * VV ** j * T60 ** (k - j) for j in range(k))
        ri = l * VV ** k
        note += ' ratio %.2e' % (le / ri)
        return ((u, v, l), note) if le < ri else (None, note)

    def tubeN(self, c, h, Z, sep, klh, tau=None, pre=None):
        P, R, KL = self.P, self.R, self.KL
        ly, k = c['ly'], len(Z)
        tau = tau if tau is not None else self.shift_of(Z, sep, 1 << 16)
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
            m5, n5 = self.m5x(c, f, w, k, sep, tau, zt) if self.m5first else (None, '')
            if m5 is not None:
                return dict(rho=rho, note=n5, m5=m5)
            prog, KO = self.kprog((), k, sep, tau)
            res, ok = R.eval_prog(ly, prog, f, c['PINS'], [])
            V = [R.node_at(res, q) for q in KO] if ok else []
            w2 = 'guard'
            if ok and all(m[2] < ly.HALF for m in V):
                if 'num' not in why:
                    nn, ll = self.kq(G2.KBd(G2.Num(zt, P.base(1.0, 1.0)), k, sep, tau), False, False)
                    why['num'] = (nn, ll, zt[:k])
                g, hs, w2 = self.exclN(ly, V[:k], V[k:], w, klh, why['num'])
                if g:
                    return dict(rho=rho, note=w2, hints=hs)
            if not self.m5first:
                m5, n5 = self.m5x(c, f, w, k, sep, tau, zt)
                if m5 is not None:
                    return dict(rho=rho, note=n5, m5=m5)
            raise Stop('%s; %s' % (w2, n5))
        try:
            t, w = self.SDA.tube(ly, sysm, zt, c['PINS'], h, after)
        except Stop as ex:
            return None, '%s rho %s tail %.1e' % (ex, why.get('rho'), tail)
        except Exception as ex:
            return None, 'exception group %s %s' % (type(ex).__name__, str(ex)[:100])
        if t is None:
            return None, '%s %s rho %s tail %.1e' % (w, why.get('w'), why.get('rho'), tail)
        return dict(grph=k, chart=(), sep=sep, tau=tau, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], tail=tail, **t['kill']), None
