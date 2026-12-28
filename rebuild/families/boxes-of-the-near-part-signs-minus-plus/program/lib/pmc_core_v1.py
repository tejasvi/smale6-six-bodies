#!/usr/bin/env python3
"""follows a solution along a path of parameters (floating point), with checks"""
import json
import numpy as np
import fixed_linear as FL

SC = 2 ** 80


def load_gen(path):
    return json.load(open(path))


def params(G, key, w, q, t):
    sp = G['kinds'][key]
    kw, jr = int(sp['kw']), int(sp['jr'])
    w = np.asarray(w, dtype=float)
    q = np.asarray(q, dtype=float)
    t = np.asarray(t, dtype=float)
    return np.stack([FL.power(w, kw), FL.power(q, 12 // jr), t], axis=-1)


def dparams(G, key, w, q, t, dw, dq, dt):
    """d(var0, var1, var2)/ds for a path with velocities (dw, dq, dt)"""
    sp = G['kinds'][key]
    kw, jr = int(sp['kw']), int(sp['jr'])
    e = 12 // jr
    w = np.asarray(w, dtype=float)
    q = np.asarray(q, dtype=float)
    return np.stack([kw * FL.power(w, kw - 1) * dw, e * FL.power(q, e - 1) * dq, np.asarray(dt, dtype=float) + 0 * w], axis=-1)


class Kind:
    def __init__(self, G, key):
        self.key = key
        sp = G['kinds'][key]
        self.kw, self.jr = int(sp['kw']), int(sp['jr'])
        rows = sp['rows']
        self.n = len(rows)
        H = {}
        nodes = []          # (op, a, b) / ('var', i) / ('cst', re, im)
        csts = []
        cidx = {}

        def intern(x):
            op = x[0]
            if op == 'var':
                key_ = ('var', int(x[1]))
            elif op == 'cst':
                c = (int(x[1]), int(x[2]))
                if c not in cidx:
                    cidx[c] = len(csts)
                    csts.append(c)
                key_ = ('cst', cidx[c])
            elif op in ('neg', 'conj'):
                if op == 'conj':
                    raise ValueError('conj in rows')
                key_ = ('neg', intern(x[1]))
            else:
                key_ = (op, intern(x[1]), intern(x[2]))
            got = H.get(key_)
            if got is not None:
                return got
            H[key_] = len(nodes)
            nodes.append(key_)
            return H[key_]

        import sys
        sys.setrecursionlimit(100000)
        roots = [intern(r) for r in rows]
        self.csts = csts
        self.nnodes = len(nodes)
        # codegen with sparse forward derivatives over vars 0..9
        lines = []
        val = {}
        grad = {}
        cnt = [0]

        def fresh():
            cnt[0] += 1
            return 'x%d' % cnt[0]

        for i, nd in enumerate(nodes):
            op = nd[0]
            if op == 'var':
                val[i] = 'X%d' % nd[1]
                grad[i] = {nd[1]: '1'}
                continue
            if op == 'cst':
                val[i] = 'C[%d]' % nd[1]
                grad[i] = {}
                continue
            if op == 'neg':
                a = nd[1]
                v = fresh()
                lines.append('%s = -(%s)' % (v, val[a]))
                val[i] = v
                g = {}
                for j, ga in grad[a].items():
                    gv = fresh()
                    lines.append('%s = -(%s)' % (gv, ga))
                    g[j] = gv
                grad[i] = g
                continue
            a, b = nd[1], nd[2]
            v = fresh()
            if op == 'add':
                lines.append('%s = %s + %s' % (v, val[a], val[b]))
            elif op == 'sub':
                lines.append('%s = %s - %s' % (v, val[a], val[b]))
            elif op == 'mul':
                lines.append('%s = %s * %s' % (v, val[a], val[b]))
            else:
                raise ValueError(op)
            val[i] = v
            g = {}
            for j in set(grad[a]) | set(grad[b]):
                ga, gb = grad[a].get(j), grad[b].get(j)
                if op in ('add', 'sub'):
                    if ga is not None and gb is not None:
                        e = '%s %s %s' % (ga, '+' if op == 'add' else '-', gb)
                    elif ga is not None:
                        e = ga
                    else:
                        e = gb if op == 'add' else '-(%s)' % gb
                    if e in ('1',):
                        g[j] = '1'
                        continue
                else:
                    terms = []
                    if ga is not None:
                        terms.append(val[b] if ga == '1' else '%s * %s' % (ga, val[b]))
                    if gb is not None:
                        terms.append(val[a] if gb == '1' else '%s * %s' % (val[a], gb))
                    e = ' + '.join(terms)
                gv = fresh()
                lines.append('%s = %s' % (gv, e))
                g[j] = gv
            grad[i] = g
        out = []
        for r, ri in enumerate(roots):
            out.append('F[%d] = %s' % (r, val[ri]))
            for j, gj in grad[ri].items():
                if j >= 3:
                    out.append('JZ[%d][%d] = %s' % (r, j - 3, gj))
                else:
                    out.append('JP[%d][%d] = %s' % (r, j, gj))
        src = ['def _ev(X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, C, F, JZ, JP):'] + ['    ' + s for s in lines + out] + ['    return F, JZ, JP']
        self.src = '\n'.join(src)
        ns = {}
        exec(compile(self.src, '<pmc_kind_%s>' % key, 'exec'), ns)
        self._ev = ns['_ev']
        self.C = [complex(a, b) / SC for a, b in csts]
        self.nlines = len(lines) + len(out)

    def ev(self, P, Z):
        """P (m,3) real, Z (m,7) complex -> F (m,7), Jz (m,7,7), Jp (m,7,3)"""
        P = np.asarray(P, dtype=complex)
        Z = np.asarray(Z, dtype=complex)
        m = Z.shape[0]
        X = [P[:, 0], P[:, 1], P[:, 2]] + [Z[:, j] for j in range(7)]
        n = self.n
        F = [None] * n
        JZ = [[None] * 7 for _ in range(n)]
        JP = [[None] * 3 for _ in range(n)]
        self._ev(*X, self.C, F, JZ, JP)
        Fa = np.zeros((m, n), dtype=complex)
        Jz = np.zeros((m, n, 7), dtype=complex)
        Jp = np.zeros((m, n, 3), dtype=complex)
        for r in range(n):
            Fa[:, r] = F[r]
            for j in range(7):
                if JZ[r][j] is not None:
                    Jz[:, r, j] = JZ[r][j]
            for k in range(3):
                if JP[r][k] is not None:
                    Jp[:, r, k] = JP[r][k]
        return Fa, Jz, Jp

    def ev_mp(self, p, z, mp):
        """one point with mpmath (p: 3 mpf / mpc, z: 7 mpc) -> F list, Jz matrix (list of lists)"""
        X = [mp.mpc(x) for x in p] + [mp.mpc(x) for x in z]
        C = [mp.mpc(mp.mpf(a) / SC, mp.mpf(b) / SC) for a, b in self.csts]
        n = self.n
        F = [None] * n
        JZ = [[None] * 7 for _ in range(n)]
        JP = [[None] * 3 for _ in range(n)]
        self._ev(*X, C, F, JZ, JP)
        Jz = [[(JZ[r][j] if JZ[r][j] is not None else mp.mpc(0)) for j in range(7)] for r in range(n)]
        Jp = [[(JP[r][k] if JP[r][k] is not None else mp.mpc(0)) for k in range(3)] for r in range(n)]
        return F, Jz, Jp


def newton(K, P, Z, it=40, tol=1e-15):
    """plain Newton per point; returns Z, conv (bool array), last step size"""
    Z = np.array(Z, dtype=complex)
    m = Z.shape[0]
    conv = np.zeros(m, dtype=bool)
    act = np.ones(m, dtype=bool)
    last = np.full(m, np.inf)
    for _ in range(it):
        idx = np.nonzero(act)[0]
        if idx.size == 0:
            break
        F, Jz, _ = K.ev(P[idx], Z[idx])
        try:
            dz = FL.solve(Jz, -F[..., None])[..., 0]
        except np.linalg.LinAlgError:
            dz = np.full_like(F, np.nan)
            for a in range(idx.size):
                try:
                    dz[a] = FL.solve(Jz[a], -F[a])
                except np.linalg.LinAlgError:
                    pass
        Z[idx] = Z[idx] + dz
        sz = np.max(np.abs(dz), axis=1)
        sc = np.maximum(1.0, np.max(np.abs(Z[idx]), axis=1))
        bad = ~np.isfinite(sz) | ~np.all(np.isfinite(Z[idx]), axis=1)
        ok = (sz <= tol * sc) | ((sz > 0.5 * last[idx]) & (sz < 1e-11 * sc))
        last[idx] = sz
        conv[idx[ok & ~bad]] = True
        act[idx[ok | bad]] = False
    conv |= act & (last < 1e-9)
    return Z, conv, last


def relsv(Jz, Z):
    """relative smallest singular value of Jz diag(max(|z|, 1e-3)) (scale-aware), per point"""
    S = np.linalg.svd(Jz * np.maximum(np.abs(Z), 1e-3)[:, None, :], compute_uv=False)
    return S[:, -1] / S[:, 0]


def svmin(Jz):
    S = np.linalg.svd(Jz, compute_uv=False)
    return S[:, -1], S[:, 0]


def path_point(WP, s):
    """WP (m, L, 3) waypoints, s (m,) in [0, L-1] -> point (m,3), velocity (m,3)"""
    L = WP.shape[1]
    k = np.clip(np.floor(s).astype(int), 0, L - 2)
    f = (s - k)[:, None]
    A = WP[np.arange(WP.shape[0]), k]
    B = WP[np.arange(WP.shape[0]), k + 1]
    return A + f * (B - A), B - A


def track(G, K, Z0, WP, h0=0.02, hmin=1e-7, hmax=0.05, max_iter=200000, corr_it=6, jump_frac=0.05, log=None):
    """continue roots Z0 (m,7) along per-item paths WP (m, L, 3) in (w, q, t); returns dict with z (m,7), ok (m,), s reached, stats.
    Acceptance of a step: Newton from the Euler prediction converges (|dz| <= 1e-12 rel) within corr_it iterations, the first
    correction is <= jump_frac * max(1, |z|) and the corrections contract (|dz_k| <= 0.5 |dz_(k-1)|, k >= 2)."""
    m = Z0.shape[0]
    L = WP.shape[1]
    Z = np.array(Z0, dtype=complex)
    s = np.zeros(m)
    h = np.full(m, float(h0))
    act = np.ones(m, dtype=bool)
    ok = np.zeros(m, dtype=bool)
    minsv = np.full(m, np.inf)
    minsv_at = np.zeros((m, 3))
    maxz = np.max(np.abs(Z), axis=1)
    maxz_at = WP[:, 0].copy()
    nst = np.zeros(m, dtype=int)
    nrej = np.zeros(m, dtype=int)
    send = float(L - 1)
    it = 0
    while act.any() and it < max_iter:
        it += 1
        idx = np.nonzero(act)[0]
        x, v = path_point(WP[idx], s[idx])
        P = params(G, K.key, x[:, 0], x[:, 1], x[:, 2])
        dP = dparams(G, K.key, x[:, 0], x[:, 1], x[:, 2], v[:, 0], v[:, 1], v[:, 2])
        F, Jz, Jp = K.ev(P, Z[idx])
        rhs = -np.einsum('mij,mj->mi', Jp, dP.astype(complex))
        try:
            dzds = FL.solve(Jz, rhs[..., None])[..., 0]
        except np.linalg.LinAlgError:
            dzds = np.zeros_like(rhs)
            for a in range(idx.size):
                try:
                    dzds[a] = FL.solve(Jz[a], rhs[a])
                except np.linalg.LinAlgError:
                    dzds[a] = np.nan
        # diagnostics at the current (accepted) point
        rs = relsv(Jz, Z[idx])
        upd = rs < minsv[idx]
        minsv[idx[upd]] = rs[upd]
        minsv_at[idx[upd]] = x[upd]
        az = np.max(np.abs(Z[idx]), axis=1)
        upd = az > maxz[idx]
        maxz[idx[upd]] = az[upd]
        maxz_at[idx[upd]] = x[upd]
        hh = np.minimum(h[idx], send - s[idx])
        s1 = s[idx] + hh
        x1, _ = path_point(WP[idx], s1)
        P1 = params(G, K.key, x1[:, 0], x1[:, 1], x1[:, 2])
        Zp = Z[idx] + hh[:, None] * dzds
        good = np.all(np.isfinite(Zp), axis=1)
        Zc = Zp.copy()
        prev = np.full(idx.size, np.inf)
        first = np.zeros(idx.size)
        conv = np.zeros(idx.size, dtype=bool)
        alive = good.copy()
        for k in range(corr_it):
            ii = np.nonzero(alive & ~conv)[0]
            if ii.size == 0:
                break
            F1, J1, _ = K.ev(P1[ii], Zc[ii])
            try:
                dz = FL.solve(J1, -F1[..., None])[..., 0]
            except np.linalg.LinAlgError:
                dz = np.full_like(F1, np.nan)
                for a in range(ii.size):
                    try:
                        dz[a] = FL.solve(J1[a], -F1[a])
                    except np.linalg.LinAlgError:
                        pass
            Zc[ii] = Zc[ii] + dz
            sz = np.max(np.abs(dz), axis=1)
            sc = np.maximum(1.0, np.max(np.abs(Zc[ii]), axis=1))
            fin = np.isfinite(sz)
            if k == 0:
                first[ii] = sz / sc
                bad = ~fin | (sz > jump_frac * sc)
            else:
                bad = ~fin | (sz > 0.5 * prev[ii])
            alive[ii[bad]] = False
            conv[ii[~bad & (sz <= 1e-12 * sc)]] = True
            prev[ii] = sz
        acc = conv & alive
        ia = idx[acc]
        Z[ia] = Zc[acc]
        s[ia] = s1[acc]
        nst[ia] += 1
        h[ia] = np.minimum(h[ia] * (1.6 if k <= 2 else 1.0), hmax)
        ir = idx[~acc]
        h[ir] *= 0.5
        nrej[ir] += 1
        done = ia[s[ia] >= send - 1e-15]
        ok[done] = True
        act[done] = False
        fail = ir[h[ir] < hmin]
        act[fail] = False
        if log is not None and it % 200 == 0:
            log('track it %d active %d done %d failed %d' % (it, act.sum(), ok.sum(), (~act & ~ok).sum()))
    return {'z': Z, 'ok': ok, 's': s, 'minsv': minsv, 'minsv_at': minsv_at, 'maxz': maxz, 'maxz_at': maxz_at,
            'nsteps': nst, 'nrej': nrej}


def load_seeds(path):
    S = json.load(open(path))
    tw = [float(x) for x in S['target_wqt']]
    out = []
    for s in S['seeds']:
        z = np.array([complex(float(a), float(b)) for a, b in s['zeta']])
        out.append((s['key'], int(s['idx']), z))
    return tw, out, S
