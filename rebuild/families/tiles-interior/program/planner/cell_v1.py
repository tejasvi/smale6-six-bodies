import time

import numpy as np

import fast_lib_v1 as F
import fmir_v1 as M

Q, ONE = 1 << 30, 1 << 60
NG = {6: 16, 8: 20, 10: 24, 12: 28, 14: 32}
SB = 23

def fast_pack(self, coefs):

    if self.s != 184:
        return sum(c << (self.s * self.idx(a)) for a, c in coefs.items())
    D = self.D
    top = 0
    P, N_ = [], []
    for a, c in coefs.items():
        c = int(c)
        if c:
            i = sum(x * D ** k for k, x in enumerate(a))
            top = max(top, i)
            (P if c > 0 else N_).append((i, abs(c)))
    out = 0
    for sg, L in ((1, P), (-1, N_)):
        if L:
            b = bytearray(SB * (top + 1))
            for i, c in L:
                b[SB * i:SB * i + SB] = c.to_bytes(SB, 'little')
            out += sg * int.from_bytes(b, 'little')
    return out

def fast_unpack(self, P):
    if self.s != 184:
        out = {}
        for a in self.K:
            out[a] = ((P + self.BIASKF) >> (self.s * self.idx(a)) & self.MS) - self.HALF
        return out
    q = (P + self.BIASKF).to_bytes(SB * (self.NKpos + 1), 'little', signed=False)
    D, H = self.D, self.HALF
    return {a: int.from_bytes(q[SB * i:SB * i + SB], 'little') - H for a, i in ((a, sum(x * D ** k for k, x in enumerate(a))) for a in self.K)}

def install(X):

    R = X.R
    ly = R.Lay(3, 6, 60, 184)
    rng = np.random.default_rng(2)
    for t in range(6):
        co = {a: int(rng.integers(-2 ** 62, 2 ** 62)) >> int(rng.integers(0, 60)) for a in ly.K}
        p = sum(c << (ly.s * ly.idx(a)) for a, c in co.items())
        assert fast_pack(ly, co) == p
        assert fast_unpack(ly, p) == co
    R.Lay.pack, R.Lay.unpack = fast_pack, fast_unpack
    DM = X.V4.deg_map(ly)
    for t in range(25):
        X.V4.rnd_rel(p + t, ly.s, DM, 6, 30)
        X.V4.rnd_abs(p + t, ly.s, 10)
    X.PN.NG.update(NG)
    cache, Lay0 = {}, R.Lay
    if not hasattr(Lay0, '_mm_cached'):
        init0 = Lay0.__init__

        def new_(cls, *a, **k):
            if not a:
                return object.__new__(cls)
            key = (tuple(a), tuple(sorted(k.items())))
            if key not in cache:
                cache[key] = object.__new__(cls)
            return cache[key]

        def init_(self, *a, **k):
            if not hasattr(self, 'TOPK'):
                init0(self, *a, **k)
        Lay0.__new__, Lay0.__init__, Lay0._mm_cached = staticmethod(new_), init_, True
    P = X.P
    pe0 = P.peval3

    def peval3(co, t0, t1, t2):
        N = P.G.get('N')
        T = P.G.get('T')
        if T is None or t0 is not T[0] or not co or np.ndim(next(iter(co.values()))) or max(max(a) for a in co) >= N:
            return pe0(co, t0, t1, t2)
        K = np.zeros((N, N, N), dtype=complex)
        for a, v in co.items():
            K[a] = v
        return F.values(K, N)
    P.peval3 = peval3

def fl(ly, m):

    D = ly.d
    c = np.zeros((1, D + 1, D + 1, D + 1), dtype=complex)
    for a, v in ly.unpack(m[0]).items():
        c[(0,) + a] += v / ONE
    for a, v in ly.unpack(m[1]).items():
        c[(0,) + a] += 1j * (v / ONE)
    return M.Mod(c, np.array([m[2] / ONE]), np.array([m[3] / ONE]), D)

def cutf(m, D):

    c, L, dr = M.cutfull(m.c, m.deg, D)
    return M.Mod(c, L, m.e + dr, D)

class Cell:

    def __init__(self, X, cell, uc=None):
        self.X, self.cell = X, list(cell)
        self.pc = (cell[0] / Q, cell[1] / Q, (cell[3] + cell[4]) / 2 / Q)
        self.uc = X.cx.root_at(*self.pc) if uc is None else uc
        self.pinx, self.pin = {}, {}
        self.kl, self.kh = F.kap(cell[3], cell[4])

    def pins(self, dr):

        if dr not in self.pinx:
            X = self.X
            X.SD.DH = dr
            h = X.SDA.pins(self.cell, self.uc)
            self.pinx[dr] = h
            if h is None:
                return None
            self.pin[dr] = [fl(h['ly'], p) for p in h['PINSH']]
            self.pin[(6, dr)] = [cutf(p, 6) for p in self.pin[dr]]
        return self.pinx[dr]

    def grid(self, N=16):
        X = self.X
        X.E1.setup_chart(X.P, X.R, X.E1.chart_T(self.cell[0], self.cell[1], self.cell[2], self.cell[3] / Q, self.cell[4] / Q, self.uc), 6, N=N)
        self.N = N

    def follow(self, full, labs, N=16):

        X = self.X
        self.grid(N)
        grp = {}
        for k in labs:
            ch, z0 = X.CX.to_chart(full[k])
            grp.setdefault(ch, []).append((k, z0))
        out = {}
        for ch, L in grp.items():
            st = F.series_track(X.P, ch, np.array([z for _, z in L], dtype=complex), N)
            for i, (k, _) in enumerate(L):
                out[k] = dict(chart=ch, ok=bool(st['ok'][i]), z=np.stack([st['z'][q][i] for q in range(5)]) if st['ok'][i] else None, C1=st['C1'][i], jump=float(st['jump'][i]), good1=bool(st['first'][i] < 1e-8))
        return out

    def fit(self, sysm, Z, dy=6):

        N, n = self.N, sysm.n
        X = self.X
        C = F.fft3(Z, N)
        K, tail = F.cut(C, N, 6)
        cv = F.values(K, N)
        J = sysm.Jnum([cv[:, q] for q in range(n)], X.P.base(1.0, 1.0))
        nc = Z.shape[0]
        Jm = np.empty((nc, N ** 3, n, n), dtype=complex)
        for i in range(n):
            for j in range(n):
                Jm[:, :, i, j] = J[i][j]
        Yv = np.linalg.inv(Jm)
        KY, tY = F.cut(F.fft3(np.moveaxis(Yv, 1, -1), N), N, dy)
        sz = np.mean(np.abs(Z), axis=2) + 1e-3
        return K[:, :, :7, :7, :7], KY[:, :, :, :7, :7, :7], sz, np.max(tail / sz, axis=1), C

    def tubes(self, ch, labs, Z, drs=(14,), batch=12, sysm=None):

        X = self.X
        sysm = sysm or X.P.system_for(ch)
        n = sysm.n
        out = {}
        for a in range(0, len(labs), batch):
            L = labs[a:a + batch]
            K, KY, sz, tail, C = self.fit(sysm, Z[a:a + batch])
            cen = [M.poly(K[:, q]) for q in range(n)]
            Y = [[M.poly(KY[:, i, j]) for j in range(n)] for i in range(n)]
            ct = None
            res = [dict(tail=float(tail[i]), sz=sz[i], K=K[i], KY=KY[i], r={}) for i in range(len(L))]
            for dr in drs:
                rho = M.residual(sysm, cen, Y, self.pin[dr], dr)
                if ct is None:
                    ct = M.Contr(sysm, cen, Y, self.pin[(6, max(drs))], 6)
                ok, rad, B, lam = M.radii(ct, rho)
                for i in range(len(L)):
                    res[i]['lam'] = float(lam[i])
                    res[i]['r'][dr] = dict(ok=bool(ok[i]), rad=rad[i], rho=rho[i], rel=float(np.max(rho[i] / sz[i])))
            for k, r in zip(L, res):
                out[k] = r
        return out

    def pins6x(self, dr):

        if (6, 'x', dr) not in self.pinx:
            R, h = self.X.R, self.pinx[dr]
            lh, lo = h['ly'], R.Lay(3, 6, 60, 184)
            out = []
            for m in h['PINSH']:
                re, im = lh.unpack(m[0]), lh.unpack(m[1])
                c = sum(abs(v) for e, v in re.items() if sum(e) > 6) + sum(abs(v) for e, v in im.items() if sum(e) > 6)
                p, ok = R.cm_mk(lo, lo.pack({e: v for e, v in re.items() if sum(e) <= 6}), lo.pack({e: v for e, v in im.items() if sum(e) <= 6}))
                out.append(tuple(R.cm_adde(p, int(c) + int(m[3]))))
            self.pinx[(6, 'x', dr)] = out
        return self.pinx[(6, 'x', dr)]

    def pair(self, fi, fk, dr, tries=2, qmax=0.3):

        X, P = self.X, self.X.P
        PT, kit = X.PT, X.KITP
        chart, zi, zj = PT.common_chart(fi, fk)
        dif = [abs(a - b) for a, b in zip(zi, zj)]
        zt = None
        for sep in sorted(range(5), key=lambda k: -dif[k])[:2]:
            if dif[sep] < 1e-7:
                return dict(ok=False, why='equal')
            sysm = kit.system(chart, sep)
            st = F.series_track(P, chart, np.array([PT.sym(zi, zj, sep)], dtype=complex), self.N, sysm=sysm, jmax=0.6)
            if st['ok'][0]:
                zt = [st['z'][q][0] for q in range(10)]
                break
        if zt is None:
            return dict(ok=False, why='pair track', jump=float(st['jump'][0]))
        rk = PT.rank_charts(P, zt, chart, sep)
        b0 = [complex(np.ravel(v)[0]) for v in P.base(0.0, 0.0)]
        KEYS = ('12', '13', '23')
        cv = lambda f, ch: [f[0], f[1]] + [(1 / v if k in ch else v) for k, v in zip(KEYS, f[2:])]
        sc = []
        for tail, ch, s, w in [r for r in rk if r[0] < 30 * rk[0][0] + 1e-9][:6]:
            sc.append((PT.nonlin(kit, ch, s, PT.sym(cv(fi, ch), cv(fk, ch), s), b0[0], b0[1], b0[3], b0[4]) * (tail + 1e-13), tail, ch, s, w))
        sc.sort(key=lambda t: t[0])
        if not sc or sc[0][0] > qmax:
            return dict(ok=False, why='nonlinear', q=sc[0][0] if sc else None, tail=rk[0][0] if rk else None)
        ans = None
        for q, tail, ch, s, w in sc[:tries]:
            sysm = kit.system(ch, s)
            w2, _ = F.newton_b(sysm, [np.asarray(v)[None, :].copy() for v in w], P.base(1.0, 1.0), 2)
            U = self.tubes(ch, [0], np.stack([v[0] for v in w2])[None], (dr,), sysm=sysm)[0]
            r = U['r'][dr]
            if not r['ok']:
                ans = ans or dict(ok=False, why='tube', q=q, tail=U['tail'], lam=U['lam'], rho=r['rel'])
                continue
            ly = P.G['ly']
            rn = lambda A: {a: (int(round(A[a].real * ONE)), int(round(A[a].imag * ONE))) for a in np.ndindex(7, 7, 7) if sum(a) <= 6}
            cen = [(ly.pack({a: v[0] for a, v in c.items()}), ly.pack({a: v[1] for a, v in c.items()})) for c in (rn(U['K'][z]) for z in range(10))]
            kd, why = X.PDB.kill(ch, s, cen, [int(v * ONE) + 1 for v in r['rad']], self.pins6x(dr), self.kl, self.kh)
            if kd is None:
                ans = dict(ok=False, why='kill', q=q, tail=U['tail'], kw=str(why)[:80])
                continue
            return dict(ok=True, chart=ch, sep=s, kd=kd['kd'], q=q, tail=U['tail'], rel=float(np.max(r['rad'] / U['sz'])), U=U, zt=[v[0] for v in w2])
        return ans
