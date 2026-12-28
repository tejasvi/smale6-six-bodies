import numpy as np
import scipy.fft as sf

ULP = 2.0 ** -60
RND = [2.0 ** -60]
GOOD = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 35, 36, 40]

def good(n):
    for v in GOOD:
        if v >= n:
            return v
    return n

_DEG = {}

def degs(k):
    if k not in _DEG:
        g = np.arange(k)
        _DEG[k] = g[:, None, None] + g[None, :, None] + g[None, None, :]
    return _DEG[k]

class Mod:
    __slots__ = ('c', 'L', 'e', 'deg', 'F', 'drop')

    def __init__(self, c, L, e, deg, drop=None):
        self.c, self.L, self.e, self.deg, self.F, self.drop = c, L, e, deg, {}, drop

    def fft(self, M):
        if M not in self.F:
            self.F[M] = sf.fftn(self.c, s=(M, M, M), axes=(1, 2, 3))
        return self.F[M]

def l1(c):
    return (np.abs(c.real) + np.abs(c.imag)).sum(axis=(1, 2, 3))

def poly(c, deg=None, e=0.0):

    c = np.asarray(c, dtype=complex)
    n = c.shape[0]
    return Mod(c, l1(c), np.zeros(n) + e, c.shape[1] - 1 if deg is None else deg)

def cst(v):
    return Mod(np.full((1, 1, 1, 1), complex(v)), np.array([abs(complex(v).real) + abs(complex(v).imag)]), np.zeros(1), 0)

def _comb(a, b, s):
    ka, kb = a.c.shape[1], b.c.shape[1]
    k = max(ka, kb)
    n = max(a.c.shape[0], b.c.shape[0])
    c = np.zeros((n, k, k, k), dtype=complex)
    c[:, :ka, :ka, :ka] = a.c
    c[:, :kb, :kb, :kb] += s * b.c
    return c

def add(a, b, s=1.0):
    return Mod(_comb(a, b, s), a.L + b.L, a.e + b.e, max(a.deg, b.deg))

def smul(k, a):
    return Mod(k * a.c, abs(k) * a.L, abs(k) * a.e, a.deg)

def cutfull(P, d, D):

    M = P.shape[1]
    A = np.abs(P.real) + np.abs(P.imag)
    G = degs(M)
    if d <= D:
        k = d + 1
        c = np.where(degs(k) <= d, P[:, :k, :k, :k], 0)
        return c, l1(c), np.zeros(P.shape[0])
    k = D + 1
    m = degs(k) <= D
    c = np.where(m, P[:, :k, :k, :k], 0)
    L = np.where(m, A[:, :k, :k, :k], 0).sum(axis=(1, 2, 3))
    dr = np.where((G > D) & (G <= d), A, 0).sum(axis=(1, 2, 3))
    return c, L, dr

def mul(a, b, D):
    d = a.deg + b.deg
    M = good(d + 1)
    P = sf.ifftn(a.fft(M) * b.fft(M), axes=(1, 2, 3))
    c, L, dr = cutfull(P, d, D)
    nk = 2 * (D + 1) * (D + 2) * (D + 3) // 6 * RND[0]
    e = dr + a.e * (b.L + b.e) + b.e * a.L + nk
    return Mod(c, L + nk, e, min(d, D), dr + nk)

def run(prog, fins, pins, D, outs=None):

    n = len(prog)
    last = [i for i in range(n)]
    for i, t in enumerate(prog):
        if t[0] in ('add', 'sub', 'mul'):
            last[i - t[1]] = i
            last[i - t[2]] = i
        elif t[0] in ('neg', 'smul'):
            last[i - t[-1]] = i
    dead = [[] for _ in range(n)]
    for i, l in enumerate(last):
        dead[l].append(i)
    keep = set(outs or [])
    res = []
    for i, t in enumerate(prog):
        op = t[0]
        if op == 'fv':
            v = fins[t[1]]
        elif op == 'pv':
            v = pins[t[1]]
        elif op == 'cst':
            v = cst(complex(t[1], t[2]) * ULP)
        elif op == 'add':
            v = add(res[i - t[1]], res[i - t[2]])
        elif op == 'sub':
            v = add(res[i - t[1]], res[i - t[2]], -1.0)
        elif op == 'neg':
            v = smul(-1.0, res[i - t[1]])
        elif op == 'smul':
            v = smul(float(t[1]), res[i - t[2]])
        elif op == 'mul':
            v = mul(res[i - t[1]], res[i - t[2]], D)
        else:
            raise ValueError(op)
        res.append(v)
        if outs is not None:
            for q in dead[i]:
                if q not in keep and res[q] is not None and prog[q][0] not in ('fv', 'pv'):
                    res[q].F.clear()
                    if q != i:
                        res[q].c = None
    return res

class JTape:

    def __init__(self, prog, res):
        self.p = prog
        self.L = [r.L for r in res]
        self.dr = [r.drop for r in res]

    def errs(self, ef, ep):

        E = []
        L = self.L
        for i, t in enumerate(self.p):
            op = t[0]
            if op == 'fv':
                v = ef[t[1]]
            elif op == 'pv':
                v = ep[t[1]]
            elif op == 'cst':
                v = 0.0
            elif op in ('add', 'sub'):
                v = E[i - t[1]] + E[i - t[2]]
            elif op == 'neg':
                v = E[i - t[1]]
            elif op == 'smul':
                v = abs(float(t[1])) * E[i - t[2]]
            else:
                a, b = i - t[1], i - t[2]
                v = self.dr[i] + E[a] * (L[b] + E[b]) + E[b] * L[a]
            E.append(v)
        return E

def residual(sysm, cen, Y, pins, D):

    n = sysm.n
    res = run(sysm.Fprog, cen, pins, D, outs=sysm.Fo)
    F = [res[k] for k in sysm.Fo]
    out = []
    for i in range(n):
        acc, e = None, 0.0
        for j in range(n):
            t = mul(Y[i][j], F[j], D)
            acc = t.c if acc is None else _comb(Mod(acc, 0, 0, 0), t, 1.0)
            e = e + t.e
        out.append(l1(acc) + e)
    return np.stack(out, 1)

class Contr:

    def __init__(self, sysm, cen, Y, pins, D, cut=None):
        n = self.n = sysm.n
        self.sysm, self.ep = sysm, [p.e for p in pins]
        res = run(sysm.Jprog, cen, pins, D, outs=[k for row in sysm.Jo for k in row])
        self.tape = JTape(sysm.Jprog, res)
        self.cut = cut if cut is not None else np.zeros((1, n))
        nc = max(m.c.shape[0] for m in cen)
        self.S = np.zeros((nc, n, n))
        self.LY = np.stack([np.stack([Y[i][k].L * np.ones(nc) for k in range(n)], 1) for i in range(n)], 1)
        for i in range(n):
            for j in range(n):
                acc, dr = cst(1.0 if i == j else 0.0).c, 0.0
                for k in range(n):
                    b = res[sysm.Jo[k][j]]
                    if b.deg == 0 and not np.any(b.c):
                        continue
                    t = mul(Y[i][k], b, D)
                    acc = _comb(Mod(acc, 0, 0, 0), t, -1.0)
                    dr = dr + t.drop
                self.S[:, i, j] = l1(acc) + dr

    def B(self, rad):

        n = self.n
        ef = [rad[:, j] + self.cut[:, j] for j in range(n)]
        E = self.tape.errs(ef, self.ep)
        EJ = np.stack([np.stack([E[self.sysm.Jo[k][j]] * np.ones(rad.shape[0]) for j in range(n)], 1) for k in range(n)], 1)
        return self.S + np.einsum('cik,ckj->cij', self.LY, EJ)

def radii(ct, rho, slack=0.01, maxit=8):

    nc, n = rho.shape
    B0 = ct.B(np.zeros((nc, n)) + 2.0 ** -50)
    ok = np.zeros(nc, bool)
    rad = np.zeros((nc, n))
    BB = B0.copy()
    lam = np.array([max(abs(np.linalg.eigvals(b))) for b in B0])
    r = np.zeros((nc, n))
    act = lam < 0.97
    for c in np.where(act)[0]:
        s = np.linalg.solve(np.eye(n) - B0[c], rho[c])
        if np.min(s) <= 0:
            act[c] = False
        else:
            r[c] = s * 1.2 + 2.0 ** -52
    last = np.full(nc, np.inf)
    for it in range(maxit):
        if not act.any():
            break
        B = ct.B(r)
        tot = (rho + np.einsum('cij,cj->ci', B, r)) * (1 + slack)
        good_ = act & np.all(tot < r, axis=1)
        rad[good_], BB[good_] = r[good_], B[good_]
        ok |= good_
        act &= ~good_
        with np.errstate(all='ignore'):
            gr = np.max(tot / r, axis=1)
        act &= (np.max(tot, axis=1) < 0.5) & (gr < 30) & ~((it > 0) & (gr > 1.25) & (gr > 0.98 * last))
        last = gr
        r = np.where(act[:, None], tot * 1.3, r)
    return ok, rad, BB, lam
