import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.environ.get('K1_KIT') or os.path.dirname(os.path.abspath(__file__)))
try:
    import k1_tree_v4 as T
except ImportError:
    import k1_tree_v3 as T
K, G, E5T = T.K, T.G, T.E5T
U80 = 2.0 ** -80
_P = {}


def ev(x, r):
    o = x[0]
    if o == 'var':
        return r[x[1]]
    if o == 'cst':
        return complex(x[1] * U80, x[2] * U80)
    if o == 'mul':
        return ev(x[1], r) * ev(x[2], r)
    if o == 'add':
        return ev(x[1], r) + ev(x[2], r)
    if o == 'sub':
        return ev(x[1], r) - ev(x[2], r)
    if o == 'conj':
        return np.conj(ev(x[1], r))
    if o == 'neg':
        return -ev(x[1], r)
    raise ValueError(o)


def run(steps, regs):
    r = dict(regs)
    for s in steps:
        k = s['kind']
        r[s['slot']] = 1.0 / r[s['x']] if k == 'rcp' else ev(s['x'], r)
    return r


def progs(sgn):
    if sgn not in _P:
        base = G.dfm_steps(sgn)
        _P[sgn] = (base, base + E5T.en_base(G, sgn) + K.ph_steps(1 << 78, 1 << 40, 1 << 90, True, False)[:16], T.up_steps(sgn, T.UP0))
    return _P[sgn]


class Env:
    def __init__(self, r, W):
        self.KM, self.O, self.env = K.rec_env(r, W)
        self.ms = np.array(G.T.monos(self.KM.L.D))
        a = [K.arr(self.KM, z) for z in self.env[:9]]
        self.C = np.array([x[0] + 1j * x[1] for x in a])
        self.D = int(self.ms.max())

    def at(self, u):
        u = np.asarray(u, float)
        pw = np.ones((self.D + 1,) + u.shape)
        for d in range(1, self.D + 1):
            pw[d] = pw[d - 1] * u
        mon = pw[self.ms[:, 0], :, 0] * pw[self.ms[:, 1], :, 1] * pw[self.ms[:, 2], :, 2]
        v = self.C @ mon
        return {i: v[i] for i in range(9)}


def bound(r, s):
    Az, Bz, mb = np.abs(r[108]) / 2 ** 20, np.abs(r[115]) / 2 ** 20, np.abs(r[45])
    oq = np.min([np.abs(r[k]) for k in range(98, 104)], axis=0)
    fr = (s ** 2 / (1 + s ** 2)) ** 3
    out = []
    for n, chi in ((np.sqrt(np.maximum(1 - s ** 2 + s ** 4, 1e-30)), (((1 + s ** 2) ** 2 * (1 - s ** 2 + s ** 4)) ** 3 / s ** 12) ** 0.25), (1 + s ** 2, (1 + s ** 2) ** 3 / s ** 3)):
        xh = np.sqrt((1 + s ** 2) ** 3 * n ** 3 * Az ** 2 / s ** 2)
        W = ((1 + s ** 4) * (xh + s ** 2 * Bz) / ((1 + s ** 2) * n * oq ** 2)) ** 3 / mb ** 4
        w0 = np.maximum(2 * chi, (2 * (1 + s ** 2) ** 3 * W) ** 0.25)
        out.append((fr * (w0 + chi) * W) ** (1 / 3))
    return np.maximum(out[0], out[1]), out[0]


def values(E, sgn, u):
    base, ph, up = progs(sgn)
    g = E.at(u)
    with np.errstate(all='ignore'):
        r = run(ph, g)
        w = run(up, g)
        TT, s = r[50], g[2].real
        L0 = np.abs(r[37]) / np.abs(r[32]) / (np.abs(r[25]) / np.abs(r[32])) ** (5 / 3)
        sn = TT.imag / np.abs(TT)
        P, Pn = bound(w, s)
        need = L0 * np.expm1(np.log1p(np.abs(sn)) / 3)
    return dict(M=r[27], sn=sn, re=TT.real, L0=L0, P=P, Pn=Pn, need=need, mar=need / P, s=s)


def massval(E, sgn, u):
    return run(progs(sgn)[0], E.at(u))[27]


def surface(E, sgn, N, lo=(-1, -1, -1), hi=(1, 1, 1)):
    ax = [np.linspace(lo[a], hi[a], N) for a in range(3)]
    g = np.stack(np.meshgrid(*ax, indexing='ij'), axis=-1).reshape(-1, 3)
    with np.errstate(all='ignore'):
        m = massval(E, sgn, g).reshape(N, N, N)
    pts = []
    f = m.imag
    for a in range(3):
        l0, h0 = np.moveaxis(f, a, 0)[:-1], np.moveaxis(f, a, 0)[1:]
        i = np.argwhere(l0 * h0 <= 0)
        if not len(i):
            continue
        A = np.zeros((len(i), 3))
        oth = [b for b in range(3) if b != a]
        A[:, a], A[:, oth[0]], A[:, oth[1]] = ax[a][i[:, 0]], ax[oth[0]][i[:, 1]], ax[oth[1]][i[:, 2]]
        B = A.copy()
        B[:, a] = ax[a][i[:, 0] + 1]
        fa, fb = l0[tuple(i.T)], h0[tuple(i.T)]
        for _ in range(12):
            t = np.where(fa != fb, fa / np.where(fa != fb, fa - fb, 1), 0.5)
            t = np.clip(t, 0.02, 0.98)
            X = A + (B - A) * t[:, None]
            fx = massval(E, sgn, X).imag
            le = (fx > 0) == (fa > 0)
            A, fa = np.where(le[:, None], X, A), np.where(le, fx, fa)
            B, fb = np.where(le[:, None], B, X), np.where(le, fb, fx)
        X = (A + B) / 2
        pts.append(X[massval(E, sgn, X).real > 0])
    v = np.stack([m[i:N - 1 + i, j:N - 1 + j, k:N - 1 + k] for i in (0, 1) for j in (0, 1) for k in (0, 1)])
    di, dr = v.imag.max(0) - v.imag.min(0), v.real.max(0) - v.real.min(0)
    c = np.argwhere((v.imag.max(0) > -0.3 * di) & (v.imag.min(0) < 0.3 * di) & (v.real.max(0) > -0.3 * dr))
    bb = None
    if len(c):
        c0, c1 = c.min(0), c.max(0) + 1
        bb = ([float(ax[a][c0[a]]) for a in range(3)], [float(ax[a][c1[a]]) for a in range(3)])
    return (np.concatenate(pts) if pts else np.zeros((0, 3))), bb


def clean(x):
    return np.where(np.isfinite(x), x, 0.0)


def scan(rec, lift, N=13, rounds=4):
    sgn = 1 if lift == 'A' else -1
    t0 = time.time()
    E = Env({k: rec[k] for k in ('box', 'seed', 'radii')}, int(rec['kit']['W']))
    t1 = time.time()
    X, bb = surface(E, sgn, N)
    n0 = len(X)
    rd = 0
    while len(X) < 40 and bb is not None and rd < 3 and np.prod([(bb[1][a] - bb[0][a]) / 2 for a in range(3)]) < 0.9:
        X1, bb1 = surface(E, sgn, N, *bb)
        X = np.concatenate([X, X1])
        rd += 1
        if bb1 is None or bb1 == bb:
            break
        bb = bb1
    d = dict(id=rec['id'], lift=lift, n=len(X), n0=n0, env_s=round(t1 - t0, 2))
    if len(X):
        v = values(E, sgn, X)
        mar = clean(v['mar'])
        sn, w = v['sn'], np.full(3, 2.0 / (N - 1))
        d.update(margin0=float(mar.min()), plus=int((sn > 0).sum()), minus=int((sn < 0).sum()), low=round(float((mar < 1).mean()), 3), q=[float(np.quantile(mar, q)) for q in (0.1, 0.5, 0.9)])
        best = (float(mar.min()), X[int(np.argmin(mar))])
        if d['plus'] and d['minus']:
            p, q = X[sn > 0][:400], X[sn < 0][:400]
            D = np.abs(p[:, None, :] - q[None, :, :]).max(axis=2)
            i, j = np.unravel_index(int(np.argmin(D)), D.shape)
            d['pair'] = float(D[i, j])
            c, r = (p[i] + q[j]) / 2, max(float(D[i, j]), 0.02)
            X1, _ = surface(E, sgn, 9, np.maximum(c - r, -1), np.minimum(c + r, 1))
            if len(X1):
                m1 = clean(values(E, sgn, X1)['mar'])
                if m1.min() < best[0]:
                    best, w = (float(m1.min()), X1[int(np.argmin(m1))]), np.full(3, r / 4)
        for _ in range(rounds):
            if best[0] < 0.05:
                break
            c = best[1]
            X1, _ = surface(E, sgn, 9, np.maximum(c - 1.5 * w, -1), np.minimum(c + 1.5 * w, 1))
            w = w * 0.375
            if len(X1):
                m1 = clean(values(E, sgn, X1)['mar'])
                if m1.min() < best[0]:
                    best = (float(m1.min()), X1[int(np.argmin(m1))])
        x = best[1]
        v = values(E, sgn, x[None, :])
        pc, h = rec['box']['pc'], rec['box']['h']
        f = lambda k: float(v[k][0])
        d.update(margin=best[0], u=[round(float(y), 6) for y in x], par=[(int(pc[a]) + float(x[a]) * int(h[a])) / 2.0 ** 64 for a in range(3)], sin=f('sn'), re=float(np.sign(f('re'))), L0=f('L0'), P=f('P'), need=f('need'),
                 mar_ne1=float(v['need'][0] / v['Pn'][0]), mass=float((v['M'][0]).real))
    d['secs'] = round(time.time() - t0, 2)
    return d


def main():
    inp, out = sys.argv[1], sys.argv[2]
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 13
    with open(out, 'a') as g:
        for ln in open(inp):
            if not ln.strip() or ln.startswith('{"header"'):
                continue
            r = json.loads(ln)
            for lf in r.get('lifts') or r['lift']:
                try:
                    d = scan(r, lf, N) if r['chart'] == 'factored_mix1' else dict(id=r['id'], lift=lf, why='chart')
                except Exception as ex:
                    d = dict(id=r['id'], lift=lf, why='exception %r' % ex)
                g.write(json.dumps(d) + '\n')
                g.flush()


if __name__ == '__main__':
    main()
