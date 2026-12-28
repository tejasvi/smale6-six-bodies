import sys, math, json, os, time
sys.dont_write_bytecode = True
import numpy as np
import hkill_emit_v1 as S
from hkill_emit_v1 import *
from hkill_emit_v1 import Kill as Kill1
BL = [2, 3, 4, 5, 6, 7]; PKT = [10, 11, 12, 37, 38, 43, 44, 39, 40, 41, 42, 51]; Z0 = (0, 0, 0)
Q32 = dict(X=(-1, [26], [25]), W=(-1, [30, 20], [21, 29]))
m_ = lambda *t: [((c, 0), list(l)) for c, l in t]
PROGT = [m_((1, [17]), (-1, [])), m_((1, [17]), (-1, [18])), m_((1, []), (1, [1]), (1, [2]), (1, [0, 17])), m_((1, [0, 17]), (-1, [0, 18])), m_((1, [0, 16]), (1, [1, 16]), (1, [2, 16]), (1, [17])), m_((1, [0, 17]), (-1, [0, 16])), m_((1, [6, 3, 15])),
         m_((-1, [5, 3, 13]), (-1, [6, 4, 14])), m_((1, [5, 4, 12])), m_((1, [20, 2, 2])), m_((1, [19, 1, 1]), (-1, [2, 2])), m_((1, [20, 31]), (-1, [0, 0])), m_((1, [27, 21, 21]), (1, [28, 21, 23]), (1, [29, 23, 23])),
         m_((2, [27, 21, 22]), (1, [28, 21, 24]), (1, [28, 22, 23]), (2, [29, 23, 24])), m_((1, [27, 22, 22]), (1, [28, 22, 24]), (1, [29, 24, 24])), m_((1, [0, 0, 33]), (-1, [35, 30])), m_((1, [0, 0, 34]), (1, [35, 32])), ('cj', 36), ('cj', 37)]
PHI = lambda la, mb: m_((la, [40, 0, 0, 36, 38]), (-la, [40, 37, 39, 30]), (mb, [40, 0, 0, 36, 39]), (mb, [40, 0, 0, 38, 37]), (mb, [40, 37, 39, 32]))
flg = lambda e: bool(e[3][0][5] and e[3][1][5])
c144 = 1 << 144


class Ub:
    def __init__(o, P): o.P = P
    def m(o, x, y): return ((x[0] * y[0] >> 144) + 1, add3(x[1], y[1]))
    def p(o, x, y):
        F = tuple(min(a, b) for a, b in zip(x[1], y[1])); g, h = o.P.sg(sub3(x[1], F)), o.P.sg(sub3(y[1], F))
        if g is None or h is None: raise ValueError('sg')
        return ((x[0] * g >> 64) + (y[0] * h >> 64) + 2, F)
    def rhs(o, v, un, zn, w40, w41, w50, w51, la, mb):
        m, p = o.m, o.p; c = lambda n: (n, Z0); tw = c(2 * c144); U, Z = c(un), c(zn)
        C0 = p(p(v(21), m(Z, v(22))), m(U, v(25))); C1 = p(p(v(23), m(Z, v(24))), m(U, v(26)))
        et = p(m(m(v(5), C1), p(m(m(c(w40), v(4)), C1), m(m(c(w41), v(3)), C0))), m(m(v(6), C0), p(m(m(c(w50), v(4)), C1), m(m(c(w51), v(3)), C0))))
        dq = m(U, p(p(p(m(m(m(tw, v(27)), v(25)), C0), m(m(v(28), v(25)), C1)), m(m(v(28), v(26)), C0)), m(m(m(tw, v(29)), v(26)), C1)))
        dd = p(m(U, U), m(m(tw, U), p(c(c144), Z))); m2 = m(v(0), v(0)); er = m(m2, p(p(et, dq), m(m(dd, v(35)), Z)))
        b1 = m(m2, m(er, p(er, m(tw, m(v(37), Z))))); b2 = m(m2, p(m(tw, m(v(37), er)), m(m(v(37), v(37)), dd)))
        return m(v(41), p(m(c(abs(la) * c144), b1), m(c(abs(mb) * c144), b2))), dict(et=et, dq=dq, er=er)


class Kill(Kill1):

    def cj(o, e):
        q = K.csub(o.A.L, K.CZERO, e[3]); r = (e[0], -e[1], e[2], (e[3][0], q[1])); return r if q[0][5] and q[1][5] else None
    def run2(o, env, val, ops, Fx={}, KKx={}):

        exs = [e[2] for e in env]; Fs = []; mx = [0, 0, 0]
        for n, t in enumerate(ops):
            if t[0] == 'cj': Fs.append(exs[t[1]]); exs.append(exs[t[1]]); continue
            te = [tuple(sum(exs[j][k] for j in l) for k in range(3)) for _, l in t]; F = Fx.get(n) or tuple(min(e[k] for e in te) for k in range(3)); Fs.append(F); exs.append(F)
            for e in te: mx = [max(a, b - c) for a, b, c in zip(mx, e, F)]
        env, val, st = list(env), list(val), []; tb = o.tabs(tuple(mx))
        for n, (t, F) in enumerate(zip(ops, Fs)):
            if t[0] == 'cj':
                e = o.cj(env[t[1]])
                if e is None: return None
                env.append(e); val.append(np.conj(val[t[1]])); st.append(((0, 0), Z0)); continue
            v = 0; big = 0
            for co, l in t:
                p = complex(*co)
                for j in l: p = p * val[j]
                v += p; big = max(big, abs(p))
            w = complex(v if abs(v) > 1e-6 * big else big) / o.mono(F); KK = (int(round(w.real * 2.0 ** 64)), int(round(w.imag * 2.0 ** 64))); e = o.op(env, t, KK, F, tb)
            if e is None: return None
            env.append(e); val.append(v); st.append((KK, F))
        return env, val, st, tuple(mx)
    def beside(o, env, val, ops):

        Fs, mx = o.shifts([e[2] for e in env], [t if t else [((0, 0), [])] for t in ops]); tb = o.tabs(mx); En, st = [], []
        for t, F in zip(ops, Fs):
            big = max([abs(complex(*co)) * abs(np.prod([val[j] for j in l])) if l else abs(complex(*co)) for co, l in t] + [1e-12]) / o.mono(F); KK = (max(1, int(big * 2.0 ** 64)), 0); e = o.op(env, t, KK, F, tb)
            if e is None: return None
            En.append(e); st.append((KK, F))
        return En, st, mx

    QC = (2, 3)
    def base13(o):

        env, val = list(o.s.env), list(o.s.val); mis = [k for k in (2, 3) if k not in o.QC]; o.pre = dict(st=[], mx=Z0)
        if not mis: return env, val
        q = o.run2(env, val, [m_((1, []), (1, [0, k])) for k in mis])
        if q is None: raise ValueError('steps 1 + d0 dk')
        e, v, st, mx = q; o.pre = dict(st=st, mx=mx); pick = [0, 1] + [13 + mis.index(k) if k in mis else k for k in (2, 3)] + list(range(4, 13)); return [e[i] for i in pick], [v[i] for i in pick]
    def floats13(o, xs, PM):
        v = Kill1.floats13(o, xs, PM)
        for k in (2, 3):
            if k not in o.QC: v[k] = 1 + v[0] * v[k]
        return v

    def ratios(o, s):
        if (s, 'R4') not in o.Q: o.Q[s, 'R4'] = [o.quo(k, l, d) for k, l, d in QU[s]['R'] + [Q32[s]]]; o.Q[s, 'R4v'] = [k * np.prod([o.v[i] for i in l], axis=0) / np.prod([o.v[i] for i in d], axis=0) for k, l, d in QU[s]['R'] + [Q32[s]]]
        return o.Q[s, 'R4'], o.Q[s, 'R4v']
    def modulus(o, eq, vq, i, v):

        EE = eq[i][2]; p = packp(np.abs(v) + 0j, EE, o.xs)
        if p is None or p[0] <= 0: return None
        R, pr = p[0], p[3]; g0 = o.ent(R, 0, EE, pr, 0, 0); q = o.run2(list(eq) + [g0], list(vq) + [R / 2.0 ** 64 * o.mono(EE) * upoly(pr)[0]], [('cj', i), m_((1, [i, 5]), (-1, [4, 4]))])
        if q is None or not flg(g0): return None
        e, _, st, mx = q; b = o.bnd(e[-1], False); d = K.csub(o.A.L, g0[3], K.ONEC); g = o.P.sg(sub3(sub3(b[4], EE), EE))
        if g is None or not (d[0][5] and d[1][5]): return None
        lo = R * T80 - R * o.T.mag(d[0])
        if lo <= 0: return None
        rd = -(-(b[2] * g << 64) // (R * lo))
        if rd >= 1 << 63: return None
        f = o.ent(R, 0, EE, pr, 0, rd); return dict(g=(R, 0, EE, pr, 0), rd=rd, ucl=R, mx=mx, st=st, b=b, e=f, val=R / 2.0 ** 64 * o.mono(EE) * upoly(pr)[0]) if flg(f) else None

    def expo(o, w):

        lx = np.log(o.xs); L = np.log(np.abs(w) + 1e-300); X = np.c_[np.ones(len(NODE)), lx]; cf = np.linalg.lstsq(X, L, rcond=None)[0]; e = [int(round(cf[1 + k])) for k in range(3)]; g = L[:-1].reshape(6, 6, 6); h = lx[:-1].reshape(6, 6, 6, 3)
        for k in range(3):
            if o.lz[k]: a = np.moveaxis(g, k, 0); b = np.moveaxis(h[..., k], k, 0); i, j = (5, 4) if b[5].mean() < b[0].mean() else (0, 1); s = (a[j] - a[i]) / (b[j] - b[i]); e[k] = int(math.floor(np.median(s) + .3))
        return tuple(e)
    def shape6(o, s):
        A = np.abs(o.matA(s)); N = np.zeros((8, 8))
        for l, u in enumerate(PV[s]): N[u] = A[CEN, l] / A[CEN, l, u]; N[u, u] = 0
        N[1, 0] = 1. / o.v[M1].real[CEN]; N[6, 7] = 1. / o.v[M1].real[CEN]; e = o.bt[M1][4]; sl = tuple(-x for x in e); return o.flat(A, N, [(1, 0, sl), (6, 7, sl)])
    def sidegs(o, s, f, wc, mode):

        A = o.matA(s); mu = np.array([monom(o.xs, f[j]) * wc[j] for j in range(8)]); As = A * mu.T[:, None, :]; ac = np.einsum('nlj,lj->nl', As.conj(), As[CEN]) / np.einsum('nlj,nlj->nl', As.conj(), As).real / np.sqrt((np.abs(As[CEN]) ** 2).sum(axis=1))[None, :]
        exs = [e[2] for e in o.env] + [ONE] * 6 + [tuple(x) for x in f]; T = SIDES[s][2]; gs = []
        for t in PRG[s]: te = [tuple(sum(exs[i][k] for i in l) for k in range(3)) for _, l in t]; exs.append(tuple(min(e[k] for e in te) for k in range(3)))
        for l in range(6):
            es = [exs[k] for ll, j, k in T if ll == l]; fx = np.linalg.lstsq(np.c_[np.ones(len(NODE)), np.log(o.xs)], np.log(np.abs(ac[:, l]) + 1e-300), rcond=None)[0]; p = packp(ac[:, l], tuple(-min(e[k] for e in es) if o.lz[k] or mode == 1 else int(round(fx[1 + k])) for k in range(3)), o.xs)
            if p is None: return None
            gs.append(p)
        return gs + [(max(1, int(wc[j] * 2.0 ** 64)), 0, tuple(f[j]), ONEP, 0) for j in range(8)], mu
    gval = lambda o, p: complex(p[0], p[1]) / 2.0 ** 64 * o.mono(p[2]) * complex(upoly(p[3])[0], upoly(p[4])[0] if p[4] else 0)

    def tri(o, s, mode=1):
        f, wc = o.shape6(s); q = o.sidegs(s, f, wc, mode)
        if q is None: return dict(kill=False, why='row factor')
        gs, mu = q; q = o.run(o.env + [o.ent(*p, 0) for p in gs], o.val + [o.gval(p) for p in gs], PRG[s])
        if q is None: return dict(kill=False, why='side steps')
        env, val, st, mx = q; TT = SIDES[s][2]; A = o.matA(s); xs = o.xs; assert len(env) == 99
        sol = -np.linalg.solve(A[:, :, BL], np.stack([A[:, :, 0] * mu[0][:, None], A[:, :, 1] * mu[1][:, None]], axis=2)) / mu[BL].T[:, :, None]; gr = []
        for j in range(6):
            for k in range(2):
                p = packp(sol[:, j, k], o.expo(sol[:, j, k]), xs)
                if p is None: return dict(kill=False, why='response %d %d' % (j, k))
                gr.append(p)
        eg = [o.ent(*p, 0) for p in gr]; vg = [o.gval(p) for p in gr]; Bc = np.zeros((6, 6), complex)
        for l, jj, i in TT:
            if jj >= 2: Bc[l, jj - 2] = val[i]
        try: Di = np.linalg.inv(Bc)
        except np.linalg.LinAlgError: return dict(kill=False, why='singular')
        Dm = [[(int(round(z.real * 2 ** SC)), int(round(z.imag * 2 ** SC))) for z in row] for row in Di]; dn = [[isq(a * a + b * b) + 1 for a, b in row] for row in Dm]

        ops = [([((1 << SC, 0), [])] if i == j else []) + [((-Dm[i][l][0], -Dm[i][l][1]), [k]) for l, jj, k in TT if jj == j + 2] for i in range(6) for j in range(6)]; Fs, mxE = o.shifts([e[2] for e in env], ops); tb = o.tabs(mxE); KE = (1 << 64 + SC, 0); En = [o.op(env, t, KE, F, tb) for t, F in zip(ops, Fs)]
        if None in En: return dict(kill=False, why='E steps')
        def rtg(k, l):
            t = []
            for r, j, i in TT:
                if r == l:
                    if j == k: t.append(((1, 0), [i]))
                    elif j >= 2: t.append(((1, 0), [i, 99 + 2 * (j - 2) + k]))
            return t
        q = o.beside(env + eg, val + vg, [rtg(k % 2, k // 2) for k in range(12)])
        if q is None: return dict(kill=False, why='residual steps')
        Rn, stR, mxR = q; bE = [o.bnd(e, False) for e in En + Rn]; U = np.zeros((6, 6)); TN = np.zeros((6, 2))
        for i in range(6):
            for j in range(6):
                v = o.dm(bE, 1, [6 * i + j], [], c144)
                if v is None: return dict(kill=False, why='powers')
                U[i, j] = v / 2.0 ** (64 + 144 + SC)
            for k in range(2):
                v = [o.dm(bE, dn[i][l], [36 + 2 * l + k], [], c144) for l in range(6)]
                if None in v: return dict(kill=False, why='powers')
                TN[i, k] = sum(v) / 2.0 ** (64 + 144 + SC)
        rho = float(max(abs(np.linalg.eigvals(U)))); res = dict(kill=False, rho=rho)
        if rho >= .97: return dict(res, why='rows %.2f' % rho)
        W = np.linalg.solve(np.eye(6) - U * 1.00001, TN * 1.00001 + 1e-30)
        if not (W > 0).all(): return dict(res, why='weights')
        wi = [[int(W[i, k] * 2.0 ** 144) + 1 for i in range(6)] for k in range(2)]
        for k in range(2):
            for i in range(6):
                if sum(o.dm(bE, 1, [6 * i + j], [], wi[k][j]) for j in range(6)) + sum(o.dm(bE, dn[i][l], [36 + 2 * l + k], [], c144) for l in range(6)) >= wi[k][i] << 64 + SC: return dict(res, why='exact row')
        ga = np.abs(sol[CEN]); res['err'] = float((W[4:] / np.maximum(ga[4:], 1e-30)).max())

        R, Rv = o.ratios(s)
        if None in R: return dict(res, why='ratios %s' % [r is None for r in R])
        eq = [o.ent(*r['g'], r['rd']) for r in R]; vq = [o.gval(r['g']) for r in R]
        if not all(map(flg, eq)): return dict(res, why='ratio entries')
        n32, n3 = o.modulus(eq, vq, 3, Rv[3]), o.modulus(eq, vq, 2, Rv[2])
        if n32 is None or n3 is None: return dict(res, why='modulus')
        e21 = [env[i] for i in PKT] + eg[8:12] + eq[:3] + [n32['e'], n3['e']]; v21 = [val[i] for i in PKT] + vg[8:12] + vq[:3] + [n32['val'], n3['val']]; q = o.run2(e21, v21, PROGT)
        if q is None: return dict(res, why='form')
        e40, v40, stT, mxT = q; b40 = [o.bnd(e, i == 0 or 3 <= i < 12) for i, e in enumerate(e40)]
        if any(b40[i][3] == 0 for i in [0] + list(range(3, 12))): return dict(res, why='column bounds')
        u2, z2 = o.dm(b40, 1 << 288, [16], [0, 0]), o.dm(b40, 1 << 288, [18, 2, 2], [0, 0])
        if u2 is None or z2 is None: return dict(res, why='u, z')
        un, zn = isq(u2 >> 64) + 1, isq(z2 >> 64) + 1; res['u0'] = un / 2.0 ** 144
        fv = o.formfloat(s, sol, mu, Rv); th, res['sep'] = fv['th'], fv['sep']
        if res['sep'] <= 0: return dict(res, why='separation %.3f' % res['sep'])
        best = None; X = Ub(o.P); why = 'factor'
        for dth in (0., .17, -.17, .35, -.35, .6, -.6):
            t = th + dth; la, mb = math.cos(t) * 1024., fv['r2'] * math.sin(t) * 1024.; k = 0
            while abs(mb) < 512 and abs(mb) > 1e-30 and k < 60: mb *= 2; la *= 2; k += 1
            la, mb = int(round(la)) or 1, int(round(mb)) or 1; phi = la * fv['F1'] + mb * fv['F2']
            if phi.min() <= 0: continue
            P_ = PHI(la, mb); te = [tuple(sum(e40[j][2][x] for j in l[1:]) for x in range(3)) for c, l in P_]; ea = tuple(-min(e[x] for e in te) for x in range(3)); p = packp(1 / phi + 0j, ea, xs)
            if p is None: continue
            eA = o.ent(*p, 0)
            if not flg(eA): continue
            en = tuple(min(a, b) for a, b in zip(o.expo(1 / phi), ea)); q = o.run2(e40 + [eA], v40 + [o.gval(p)], [m_((1, [40])), P_], Fx={0: en})
            if q is None: why = 'factor steps'; continue
            e43, _, stP, mxP = q; bb = b40 + [o.bnd(e43[40], False), o.bnd(e43[41], False), o.bnd(e43[42])]
            try: r, z = X.rhs(lambda i: (bb[i][2], bb[i][4]), un, zn, wi[0][4], wi[1][4], wi[0][5], wi[1][5], la, mb)
            except ValueError: why = 'sg'; continue
            g = o.P.sg(sub3(r[1], bb[42][4]))
            if g is None: why = 'sg'; continue
            need, have = r[0] * g / 2.0 ** 208, bb[42][3] / 2.0 ** 144; ok = r[0] * g < bb[42][3] << 64
            if best is None or need / max(have, 1e-9) < best[0] / max(best[1], 1e-9): best = (need, have, ok, dict(kind='tri', q=R, n32=n32, n3=n3, gs=gs, mx=mx, st=st, gr=gr, dm=Dm, dn=dn, mxE=mxE, stE=[(KE, F) for F in Fs], mxR=mxR, stR=stR, bE=bE, w=wi, un=un, zn=zn, mxT=mxT, stT=stT, la=la, mb=mb, ga=p, mxP=mxP, stP=stP, b=bb))
            if best[2] and need < .8 * have: break
        if best is None: return dict(res, why=why)
        res['need'], res['have'] = best[:2]
        return dict(res, kill=True, why='', dat=best[3]) if best[2] else dict(res, why='error %.2g against %.2g' % best[:2])
    def formfloat(o, s, sol, mu, Rv):

        v = o.v; m1, m2, m3 = [v[i].real for i in (M1, M2, M3)]; r0, r2, r3 = Rv[:3]
        g00, gs, g11 = mu[6 + 1] * mu[0] * sol[:, 5, 1], -(mu[6] * mu[0] * sol[:, 4, 1] + mu[7] * mu[1] * sol[:, 5, 0]), mu[6] * mu[1] * sol[:, 4, 0]; N3, N2, N0 = np.abs(r3) * m3 ** 2, np.abs(r2) * m2 ** 2, np.abs(r0) / m1 ** 2; A1, A2, nr = [], [], []
        for ph in [0j] + [np.exp(2j * np.pi * j / 6) for j in range(6)]:
            u0 = ph * np.sqrt(N0); V_ = 1 + u0; Vc = V_.conj(); K_ = N2 - N3 - m1 ** 2 * np.abs(V_) ** 2; P0 = r2 - 1 + u0 * ((m1 + m2 + m3) * r0 + r2); p1 = r2 - r3; S0 = 1 + m2 + m3 + m1 * r2 + u0 * m1 * (r2 - r0); s1 = m1 * (r2 - r3)
            a0 = g00 * P0 ** 2 + gs * P0 * S0 + g11 * S0 ** 2; a1 = 2 * g00 * P0 * p1 + gs * (P0 * s1 + p1 * S0) + 2 * g11 * S0 * s1; a2 = g00 * p1 ** 2 + gs * p1 * s1 + g11 * s1 ** 2; al = m1 ** 2 * Vc * a0 - a2 * V_ * N3; be = m1 ** 2 * Vc * a1 + a2 * K_
            A1.append(m1 ** 2 * np.abs(al) ** 2 - np.abs(be) ** 2 * N3); A2.append(m1 ** 2 * 2 * (Vc * al * be.conj()).real + np.abs(be) ** 2 * K_); nr.append(m1 ** 2 * np.abs(al) ** 2 + np.abs(be) ** 2 * N3)
        F1, F2, nr = np.array(A1), np.array(A2), np.array(nr); r2_ = float(np.sqrt(N3[CEN]) / m1[CEN]); best = (-9, 0)
        for th in np.linspace(0, 2 * np.pi, 73)[:-1]:
            f = (math.cos(th) * F1 + math.sin(th) * r2_ * F2) / nr; m = float(f.min() / np.abs(f).max())
            if m > best[0]: best = (m, th)
        return dict(th=best[1], sep=best[0], r2=r2_, F1=F1[0], F2=F2[0])


CLS = {q: type('Kill' + ''.join(map(str, q)), (Kill,), dict(QC=q)) for q in ((2, 3), (2,), (3,), ())}
def cls_of(ch):

    q = tuple(sorted(ch['Q'])); assert ch['r'] == 0 and not ch.get('sg') and q in CLS, 'chart %s: no kill of this kind' % (ch,); return CLS[q]


def solve(c, order=None, cls=None):
    assert cls is not None, 'give the class of the chart: cls_of(record["chart"])'
    order = order or os.environ.get('ORDER', 'T3,T1,mod,tri').split(','); t0 = time.time(); k = cls(c); o = dict(kill=False, why='', X='', W='')
    if not k.ok: o['why'] = k.why; return o
    o['rd'] = k.rd; o['k'] = k
    for s in os.environ.get('SIDES', 'WX'):
        wh = []
        for m in order:
            if m in ('T3', 'T1'):
                n, d = k.t1(s, int(m[1])); o[m + s] = n
                if d: o[s] = m; o['d' + s] = d; break
                continue
            for mode in ((0, 1) if m == 'mod' else (1, 0)):
                q = (k.hmod if m == 'mod' else k.tri)(s, mode)
                if m == 'mod': o['mod' + s] = min(q.get('num', 99.), o.get('mod' + s, 99.)); o['r' + s] = q.get('r')
                else:
                    for t in ('sep', 'rho', 'err', 'need', 'have', 'u0'): o[t + s] = q.get(t)
                if q['kill']: o[s] = m; o['d' + s] = q['dat']; break
                wh.append(q['why'])
            if o[s]: break
        if not o[s]: o['why'] += ' %s: %s' % (s, '; '.join(wh))
        if not o[s] and not os.environ.get('BOTH'): break
    o['kill'] = all(o[s] for s in os.environ.get('SIDES', 'WX')); o['sec'] = time.time() - t0; return o


QdT = lambda q: '⟨%s, %d, %d, %s, %s, %d, %s⟩' % (GvT(q['g']), q['rd'], q['ucl'], I3(q['mx']), St(q['st']), q['b'][0], Bt(q['b'])); MdT = lambda q: '⟨%s, %d, %d, %s, %s, %d, %s⟩' % (GvT(q['g']), q['rd'], q['ucl'], I3(q['mx']), Sts(q['st']), q['b'][0], Bt(q['b']))
Gvs = lambda l: '[%s]' % ',\n      '.join(map(GvT, l)); Nl = lambda l: '[%s]' % ', '.join(map(str, l)); rec = lambda f, i: '{\n' + ',\n'.join('%s%s := %s' % (i, a, b) for a, b in f) + ' }'


def sdT6(d):
    if d['kind'] != 'tri': return '.old (%s)' % sdT(d)
    rs = [('gr', Gvs(d['gr'])), ('sc', SC), ('dm', '[%s]' % ', '.join('[%s]' % ', '.join('(%d, %d)' % z for z in row) for row in d['dm'])), ('dn', '[%s]' % ', '.join(map(Nl, d['dn']))), ('mxE', I3(d['mxE'])), ('stE', Sts(d['stE'])), ('mxR', I3(d['mxR'])), ('stR', Sts(d['stR'])), ('bE', Bs(d['bE'])), ('w0', Nl(d['w'][0])), ('w1', Nl(d['w'][1]))]
    fm = [('un', d['un']), ('zn', d['zn']), ('mx', I3(d['mxT'])), ('st', Sts(d['stT'])), ('la', d['la']), ('mb', d['mb']), ('ga', GvT(d['ga'])), ('mxP', I3(d['mxP'])), ('stP', Sts(d['stP'])), ('b', Bs(d['b']))]
    return '.tri ' + rec([('q0', QdT(d['q'][0])), ('q2', QdT(d['q'][1])), ('q3', QdT(d['q'][2])), ('q32', QdT(d['q'][3])), ('n32', MdT(d['n32'])), ('n3', MdT(d['n3'])), ('gs', Gvs(d['gs'])), ('mx', I3(d['mx'])), ('st', Sts(d['st'])), ('rs', rec(rs, '      ')), ('fm', rec(fm, '      '))], '    ')


PRN = {(2, 3): ('[]', 'pk23', 'can23'), (2,): ('prQ2', 'pkQ2', 'can2'), (3,): ('prQ3', 'pkQ3', 'can3'), (): ('prQ0', 'pkQ0', 'can0')}
def lean_dat(o, cert, name='hdat'):

    k = dict(o); k['dX'] = k['dW'] = dict(kind='t3', r=[(0, None)] * 3); T = o['k'].T; T.ul = [0 if r == 0 else u for u, r in zip(T.ul, T.D['rl'])]
    t = S.lean_dat(k, cert, name); t = t[:t.index('\ndef %sX :' % name)]
    return t + '\ndef %sX : NKDSharp3.HTri.Sd6 := %s\n\ndef %sW : NKDSharp3.HTri.Sd6 := %s\n\nnoncomputable def %s : NKDSharp3.HTri.Dat6 := ⟨%sB, %sX, %sW⟩\n\ndef %spre : NKDSharp3.HQV6.Pre := ⟨%s, %s⟩\n' % (name, sdT6(o['dX']), name, sdT6(o['dW']), name, name, name, name, name, I3(o['k'].pre['mx']), Sts(o['k'].pre['st']))


def work(l):
    r = json.loads(l); t = time.time(); _, d = base(r)
    try: o = solve(d, cls=cls_of(r['chart']))
    except Exception as e:
        import traceback; o = dict(kill=False, why='EXC ' + repr(e)[:80] + traceback.format_exc()[-160:].replace('\n', ' '), X='', W='')
    return r['line'], r['node'], r['box'], {k: v for k, v in o.items() if k not in ('k', 'dX', 'dW')}, time.time() - t


if __name__ == '__main__':
    A = sys.argv; from multiprocessing import get_context; import collections; L = [l for l in open(A[2]).read().splitlines()]; lo, hi = (int(A[5]), int(A[6])) if len(A) > 6 else (0, 9999); L = [l for l in L if lo <= json.loads(l[:200].split(', "chart"')[0] + '}')['line'] <= hi]; n = collections.Counter(); g = lambda v: '-' if v is None else '%.3g' % v
    with get_context('fork').Pool(int(A[4])) as p, open(A[3], 'w') as f:
        for ln, nd, bx, o, sec in p.imap_unordered(work, L):
            k = 'KILL' if o['kill'] else 'NO'; n[k] += 1; n[(o['X'] or '-') + '/' + (o['W'] or '-')] += 1; print(ln, nd, k, '%.1f' % sec, *bx['w'], *bx['s'], *bx['nu'], o['X'], o['W'], o['why'], *('%s %s' % (q + s, g(o.get(q + s))) for s in 'XW' for q in ('T3', 'T1', 'mod', 'sep', 'rho', 'err', 'need', 'have')), 'rd', g(o.get('rd')), sep='\t', file=f, flush=True)
    print(A[2].split('/')[-1], dict(n))
