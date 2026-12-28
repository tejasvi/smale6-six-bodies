"""Records for pairs of close solutions, later form (also killed pairs)."""
import math
import numpy as np
import steps
SC = 2 ** 80

def qpos(j0, i):
    return i if i < j0 else i - 1

def fidx(j0, q):
    return q if q < j0 else q + 1

class PairSys:

    def __init__(self, te, R, j0):
        self.te, self.R, self.j0 = (te, R, j0)

    def comp(self, z, k):
        return (z[0][k], z[1][k])

    def uh(self, z, i):
        R = self.R
        if i == self.j0:
            return R.const(1.0)
        return self.comp(z, 5 + qpos(self.j0, i))

    def wh(self, z, i):
        if i == self.j0:
            return self.comp(z, 4)
        return self.comp(z, 8 + qpos(self.j0, i))

    def F(self, z, A, Dt=None):
        te, R = (self.te, self.R)
        out = []
        for e in range(11):
            if e < 4:
                si = self.comp(z, e)
                v = te.tadd(R.mul(si, si, Dt), R.mul(self.wh(z, e), self.uh(z, e), Dt))
                lin = R.const(0.0)
                for k in range(4):
                    lin = te.tadd(lin, R.mul((A[0][e, k], A[1][e, k]), self.comp(z, k), Dt))
                out.append(te.tsub(v, lin))
            elif e < 8:
                i = e - 4
                si = self.comp(z, i)
                v = R.mul(te.tadd(si, si), self.uh(z, i), Dt)
                lin = R.const(0.0)
                for k in range(4):
                    lin = te.tadd(lin, R.mul((A[0][i, k], A[1][i, k]), self.uh(z, k), Dt))
                out.append(te.tsub(v, lin))
            else:
                out.append(te.tsub(self.comp(z, e), R.mul(self.comp(z, 4), self.comp(z, e - 3), Dt)))
        P = np.array([o[0] for o in out])
        E = np.array([o[1] for o in out])
        return (P, E)

    def J(self, z, A):
        te, R = (self.te, self.R)
        n = R.n
        P = np.zeros((11, 11, n), dtype=complex)
        E = np.zeros((11, 11))

        def put(e, k, tm):
            P[e, k] = tm[0]
            E[e, k] = tm[1]
        for e in range(11):
            for k in range(11):
                if e < 4:
                    if k < 4:
                        base = te.tadd(self.comp(z, e), self.comp(z, e)) if k == e else R.const(0.0)
                        put(e, k, te.tsub(base, (A[0][e, k], A[1][e, k])))
                    elif k == 4:
                        put(e, k, R.const(1.0) if e == self.j0 else R.const(0.0))
                    elif k < 8:
                        put(e, k, self.comp(z, k + 3) if e != self.j0 and 5 + qpos(self.j0, e) == k else R.const(0.0))
                    else:
                        put(e, k, self.comp(z, k - 3) if e != self.j0 and 8 + qpos(self.j0, e) == k else R.const(0.0))
                elif e < 8:
                    i = e - 4
                    if k < 4:
                        put(e, k, te.tadd(self.uh(z, i), self.uh(z, i)) if k == i else R.const(0.0))
                    elif k == 4:
                        put(e, k, R.const(0.0))
                    elif k < 8:
                        f = fidx(self.j0, k - 5)
                        base = te.tadd(self.comp(z, i), self.comp(z, i)) if f == i else R.const(0.0)
                        put(e, k, te.tsub(base, (A[0][i, f], A[1][i, f])))
                    else:
                        put(e, k, R.const(0.0))
                elif k == 4:
                    tm = self.comp(z, e - 3)
                    put(e, k, (-tm[0], tm[1]))
                elif k == e - 3:
                    tm = self.comp(z, 4)
                    put(e, k, (-tm[0], tm[1]))
                elif k == e:
                    put(e, k, R.const(1.0))
                else:
                    put(e, k, R.const(0.0))
        return (P, E)

def pair_record(R, te, yp, ym, rc, h, a, b, DY, regs, DF=0, DM=2, DK=2, need_kill=True):
    A = te.amat_tm(R, rc, h, a, b)
    yp = np.array(yp, dtype=complex)
    ym = np.array(ym, dtype=complex)
    s0 = (yp + ym) / 2
    d0 = (yp - ym) / 2
    j0 = int(np.argmax(np.abs(d0)))
    t0 = d0[j0]
    u0 = d0 / t0
    sig0 = t0 * t0
    free = [i for i in range(4) if i != j0]
    z0 = np.array(list(s0) + [sig0] + [u0[i] for i in free] + [sig0 * u0[i] for i in free], dtype=complex)
    ps = PairSys(te, R, j0)
    z = R.const(z0, (11,))
    J0 = ps.J(z, A)[0][:, :, 0]
    try:
        J0i = steps.inverse(J0)
    except np.linalg.LinAlgError:
        return dict(ok=False, why='J0 singular')
    for it in range(2 * (R.D + 2)):
        Fz = ps.F(z, A)[0]
        z = (z[0] - steps.product(J0i, Fz), np.zeros(11))
    Jz = ps.J(z, A)
    Jz = (Jz[0], np.zeros((11, 11)))
    X = (np.zeros((11, 11, R.n), dtype=complex), np.zeros((11, 11)))
    X[0][..., 0] = J0i
    I2 = R.const(2 * np.eye(11), (11, 11))
    for it in range(R.D + 2):
        JX = R.matmul(Jz, X)
        X = te.strip(R.matmul(X, te.tsub(I2, JX)))
    P = X[0].copy()
    P[..., R.deg > DY] = 0
    Y = (P, np.zeros((11, 11)))
    Fc = ps.F(z, A)
    YF = R.matvec(Y, Fc, min(R.D, DF))
    delta = float(np.max(te.tmag(YF)))
    ynorm = float(np.max(te.tmag(Y).sum(-1)))

    def kappa_box(r):
        zb = (z[0], np.full(11, r))
        Jb = ps.J(zb, A)
        M = te.tsub(R.const(np.eye(11), (11, 11)), R.matmul(Y, Jb, min(R.D, DM)))
        return float(np.max(te.tmag(M).sum(-1)))
    k0 = kappa_box(0.0)
    if k0 >= 1:
        return dict(ok=False, why='kraw', kap0=k0, delta=delta)
    r = 2 * delta / (1 - k0) if delta > 0 else 1e-18
    ok = False
    for it in range(40):
        kb = kappa_box(r)
        if delta + kb * r < r * (1 - 1e-09):
            ok = True
            break
        r *= 1.6
        if r > 1000.0:
            break
    if not ok:
        return dict(ok=False, why='kraw', kap0=k0, delta=delta)
    zb = (z[0], np.full(11, r))
    Sig = te.tmag(ps.comp(zb, 4))
    Umax = max((float(te.tmag(ps.uh(zb, j))) for j in range(4)))
    E = math.sqrt(max(Sig, 0.0)) * Umax * 1.0000001 + 1e-30
    c0 = z[0][:4, 0]
    jn = int(np.argmax(np.abs(c0)))
    sc = (z[0][:4], np.full(4, r + E))
    nzv = abs(c0[jn]) - te.tnc((sc[0][jn], sc[1][jn]))
    if nzv <= 0:
        return dict(ok=False, why='nz')
    Dk = min(R.D, DK)
    rho = []
    for t in range(3):
        Pm = np.zeros(R.n, dtype=complex)
        Pm[0] = rc[t]
        Pm[R.var[t]] = h[t]
        rho.append((Pm, 0.0))
    m = [R.const(1.0)] + rho
    s = [ps.comp(zb, j) for j in range(4)]
    uu = [ps.uh(zb, j) for j in range(4)]
    sg = ps.comp(zb, 4)
    mul = lambda x, y: R.mul(x, y, Dk)
    tri = lambda x: te.tadd(x, te.tadd(x, x))

    def wsum(fn):
        acc = fn(0)
        for j in range(1, 4):
            acc = te.tadd(acc, mul(m[j], fn(j)))
        return acc
    g0 = wsum(lambda j: mul(s[j], mul(s[j], s[j])))
    g1 = tri(wsum(lambda j: mul(mul(s[j], s[j]), uu[j])))
    g2 = tri(wsum(lambda j: mul(s[j], mul(uu[j], uu[j]))))
    g3 = wsum(lambda j: mul(uu[j], mul(uu[j], uu[j])))
    aa = te.tadd(g0, mul(sg, g2))
    bb = te.tadd(g1, mul(sg, g3))
    Pk = te.tsub(mul(aa, aa), mul(sg, mul(bb, bb)))
    kmargin = float(abs(Pk[0][0]) - te.tnc(Pk))
    if kmargin <= 0 and need_kill:
        return dict(ok=False, why='kill', kmargin=kmargin)
    cP = (z[0][:4], np.zeros(4))
    for yR, rR in regs:
        if not te.tm_disjoint(R, yR, rR, cP, r + E):
            return dict(ok=False, why='disj')
    return dict(ok=True, z=z, Y=Y, r=r, E=E, j0=j0, jn=jn, delta=delta, kap0=k0, kmargin=kmargin, ynorm=ynorm, killok=bool(kmargin > 0))
