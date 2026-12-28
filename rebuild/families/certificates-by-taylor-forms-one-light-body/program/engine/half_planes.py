import numpy as np
TH = np.exp(-1j * np.linspace(-np.pi / 2, np.pi / 2, 181)[1:-1])
def install(t4):
    te = t4.te; old = te.kills
    def kills(R, y, rc, h, r):
        k = old(R, y, rc, h, r)
        if k['gkill']: return k
        rho = []
        for t in range(3): P = np.zeros(R.n, dtype=complex); P[0] = rc[t]; P[R.var[t]] = h[t]; rho.append((P, 0.0))
        yr = (y[0], y[1] + r); DK = min(R.D, te.TRUNC['DK']); cube = lambda v: R.mul(v, R.mul(v, v, DK), DK); yj = [(yr[0][j], yr[1][j]) for j in range(4)]; g = cube(yj[0])
        for t in range(3): g = te.tadd(g, R.mul(rho[t], cube(yj[t + 1]), DK))
        c, rem = np.asarray(g[0]), float(g[1]); g0 = c[0]
        if g0 == 0: return k
        W = TH * np.conj(g0) / abs(g0); m = (W * g0).real - np.abs((W[:, None] * c[None, 1:]).real).sum(1) - rem * 1.0000001; i = int(np.argmax(m)); k['hmargin'] = float(m[i])
        if m[i] > 1e-13 * abs(g0): k['gkill'] = True; k['half'] = complex(W[i]); k['gmargin'] = float(m[i])
        return k
    te.kills = kills; te._kills_disc = old; return old
