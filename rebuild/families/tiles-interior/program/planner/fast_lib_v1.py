import numpy as np

ONE = 1 << 60
Q = 1 << 30

def torus(N, r=1.0):
    w = r * np.exp(2j * np.pi * np.arange(N) / N)
    A, B, C = np.meshgrid(w, w, w, indexing='ij')
    return A.ravel(), B.ravel(), C.ravel()

_M = {}

def masks(N):

    if N not in _M:
        g = np.arange(N)
        g = np.where(g < N // 2, g, 99)
        A, B, C = np.meshgrid(g, g, g, indexing='ij')
        s = A + B + C
        _M[N] = np.where((A == 99) | (B == 99) | (C == 99), 999, s)
    return _M[N]

def fft3(v, N):
    v = np.asarray(v)
    return np.fft.fftn(v.reshape(v.shape[:-1] + (N, N, N)), axes=(-3, -2, -1)) / N ** 3

def cut(C, N, d):

    M = masks(N)
    K = np.where(M <= d, C, 0)
    T = np.where((M > d) & (M < 900), np.abs(C), 0).sum(axis=(-3, -2, -1))
    return K, T

def values(K, N):
    V = np.fft.ifftn(K, axes=(-3, -2, -1)) * N ** 3
    return V.reshape(V.shape[:-3] + (N ** 3,))

def exps(N, d):
    k = (N, d)
    if k not in _M:
        M = masks(N)
        I = np.argwhere(M <= d)
        _M[k] = (tuple(I.T), [tuple(int(v) for v in r) for r in I])
    return _M[k]

def as_dict(K, N, d):
    ix, ex = exps(N, d)
    v = K[ix]
    return dict(zip(ex, v))

def newton_b(sysm, z, pv, iters):

    n = sysm.n
    shp = z[0].shape
    st = None
    for _ in range(iters):
        F = sysm.Fnum(z, pv)
        J = sysm.Jnum(z, pv)
        Fm = np.empty(shp + (n,), dtype=complex)
        Jm = np.empty(shp + (n, n), dtype=complex)
        for i in range(n):
            Fm[..., i] = F[i]
            for j in range(n):
                Jm[..., i, j] = J[i][j]
        try:
            dz = np.linalg.solve(Jm, Fm[..., None])[..., 0]
        except np.linalg.LinAlgError:
            return z, np.full(shp[0], np.inf)
        z = [z[k] - dz[..., k] for k in range(n)]
        st = np.max(np.stack([np.max(np.abs(dz[..., k]) / (np.abs(z[k]) + 0.05), axis=1) for k in range(n)]), axis=0)
    return z, np.where(np.isfinite(st), st, np.inf)

def series_track(P, chart, Z0, N, rho=0.25, N1=14, d1=11, batch=24, sysm=None, its=6, jmax=0.35):

    sysm = sysm or P.system_for(chart)
    n = sysm.n
    nc = Z0.shape[0]
    T1 = torus(N1, 1.0)
    pv1 = [np.asarray(v, dtype=complex) if np.ndim(v) else v for v in P.base(rho, rho, T=T1)]
    pvF = P.base(1.0, 1.0)
    sc = rho ** (-np.where(masks(N1) < 900, masks(N1), 0).astype(float))
    out = dict(z=[np.empty((nc, N ** 3), dtype=complex) for _ in range(n)], ok=np.zeros(nc, bool), jump=np.full(nc, np.inf), last=np.full(nc, np.inf), first=np.full(nc, np.inf), C1=np.empty((nc, n, N1, N1, N1), dtype=complex))
    with np.errstate(all='ignore'):
        for a in range(0, nc, batch):
            b = min(nc, a + batch)
            z = [np.repeat(Z0[a:b, k][:, None], N1 ** 3, axis=1).astype(complex) for k in range(n)]
            z, e1 = newton_b(sysm, z, pv1, its)
            Cs = [np.where(masks(N1) <= d1, fft3(v, N1) * sc, 0) for v in z]
            K = [np.zeros((b - a, N, N, N), dtype=complex) for _ in range(n)]
            m = N1 // 2
            for k in range(n):
                K[k][:, :m, :m, :m] = Cs[k][:, :m, :m, :m]
                out['C1'][a:b, k] = Cs[k]
            g = [values(v, N) for v in K]
            w, e2 = newton_b(sysm, [v.copy() for v in g], pvF, 3)
            w2, e3 = newton_b(sysm, [v.copy() for v in w], pvF, 1)
            jump = np.max(np.stack([np.max(np.abs(u - v) / (np.abs(u) + 0.05), axis=1) for u, v in zip(w2, g)]), axis=0)
            out['jump'][a:b], out['last'][a:b], out['first'][a:b] = jump, e3, e1
            out['ok'][a:b] = (e1 < 1e-9) & (e3 < 1e-9) & (jump < jmax)
            for k in range(n):
                out['z'][k][a:b] = w2[k]
    return out

def tube_deg(P, PG, R, sysm, zt, pins, D, dY=None, maxit=8, need=None):

    ly, N = P.G['ly'], P.G['N']
    n = sysm.n
    dY = dY or D
    O = ly.ONE
    C = fft3(np.stack(zt), N)
    K, tail = cut(C, N, D)
    cv = list(values(K, N))
    sz = [float(np.mean(np.abs(z))) + 1e-3 for z in zt]
    res = dict(tail=float(max(t / s for t, s in zip(tail, sz))), ok=False)
    try:
        cen = [PG.to_model(ly, as_dict(K[k], N, D))[1] for k in range(n)]
        J = sysm.Jnum(cv, P.base(1.0, 1.0))
        Jm = np.empty((N ** 3, n, n), dtype=complex)
        for i in range(n):
            for j in range(n):
                Jm[:, i, j] = J[i][j]
        Yv = np.linalg.inv(Jm)
        KY, tY = cut(fft3(np.moveaxis(Yv, 0, -1), N), N, dY)
        Ym = [[PG.to_model(ly, as_dict(KY[i, j], N, dY)) for j in range(n)] for i in range(n)]
    except (AssertionError, np.linalg.LinAlgError) as ex:
        res['why'] = 'layout' if isinstance(ex, AssertionError) else 'singular'
        return res
    Yd = [[m[1] for m in row] for row in Ym]
    Ym = [[m[0] for m in row] for row in Ym]
    _, rho, B0 = PG.tube_check_models(ly, sysm, cen, Ym, pins, [256] * n)
    W = np.array([[sz[j] / sz[i] for j in range(n)] for i in range(n)])
    res.update(rho=float(max(r / O / s for r, s in zip(rho, sz))), B0=float(max(abs(np.linalg.eigvals(np.array([[float(v) / O for v in row] for row in B0]) * W)))))

    Bf = np.array([[float(v) / O for v in row] for row in B0])
    try:
        r0 = np.linalg.solve(np.eye(n) - Bf, np.array([float(v) for v in rho]))
    except np.linalg.LinAlgError:
        r0 = np.array([float(v) for v in rho])
    if res['B0'] >= 0.97 or min(r0) <= 0:
        res['why'] = 'contraction at radius 0'
        return res
    rad = [int(v * 1.35) + 256 for v in r0]
    last = None
    for it in range(maxit):
        _, rho, Bm = PG.tube_check_models(ly, sysm, cen, Ym, pins, rad)
        tot = [rho[i] + sum(Bm[i][k] * rad[k] for k in range(n)) // O + 1 for i in range(n)]
        if all(a < b for a, b in zip(tot, rad)):
            res.update(ok=True, rad=[int(v) for v in rad], cen=cen, Y=Yd, relr=float(max(rad[k] / O / sz[k] for k in range(n))), its=it + 1)
            return res
        gr = max(a / b for a, b in zip(tot, rad))
        if max(tot) > O // 2 or gr > 30 or (last is not None and gr > 1.3 and gr > 0.98 * last):
            break
        last = gr
        rad = [t * 27 // 20 + 1 for t in tot]
    res['why'] = 'radius'
    return res

def kap(T0q, T1q):

    def icbrt(n):
        x = int(round(n ** (1 / 3)))
        while x ** 3 > n:
            x -= 1
        while (x + 1) ** 3 <= n:
            x += 1
        return x
    thq = icbrt(T1q << 60)
    thq += 0 if thq ** 3 == T1q << 60 else 1
    kl = ((1 << 10) * ((thq << 30) ** 3 + (thq ** 2 + (1 << 60)) ** 3)) // (thq << 30) ** 3
    tlq = icbrt(T0q << 60) if T0q > 0 else 0
    kh = 0 if tlq == 0 else -((-(1 << 10) * ((tlq << 30) ** 3 + (tlq ** 2 + (1 << 60)) ** 3)) // (tlq << 30) ** 3)
    if kh > 1 << 40:
        kh = 0
    return kl, kh

def kills(P, R, KL, PDA, KH, chart, cen, rad, pins, kl, kh):

    ly = P.G['ly']
    q = PDA.qkill(chart, cen, rad, pins, kl, kh)
    if q is not None:
        return 'K%d' % (q['kd'] + 1)
    f = [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)]
    conj = lambda M: (M[0], -M[1], M[2], M[3])

    def im_nz(t):
        M, ok = t
        return ok and KL.lo_ok(ly, (M[1], 0, M[2], M[3]), 1)

    def re_pos(M):
        c0 = KL.dig0(ly, M[0])
        Df = R.cm_sub((c0, 0, abs(c0), 0), (M[0], 0, M[2], M[3]))
        return Df[2] < ly.HALF and KL.hiv(ly, Df) < max(c0, 0)
    prog, KO = PDA.kp[(chart, None, ly.ONE)]
    res, okq = R.eval_prog(ly, prog, f, pins, [])
    N, Lq = R.node_at(res, KO[0]), R.node_at(res, KO[1])
    if okq:
        (a, oa), (b, ob) = R.cm_mul(ly, N, conj(N)), R.cm_mul(ly, Lq, conj(Lq))
        if oa and ob:
            if re_pos(R.cm_sub(R.cm_smul(kl * kl, b), R.cm_smul(1 << 20, a))):
                return 'c2'
            if kh and re_pos(R.cm_sub(R.cm_smul(1 << 20, a), R.cm_smul(kh * kh, b))):
                return 'c3'
    hp, ho = KH.program(chart)
    res, okh = R.eval_prog(ly, hp, f, pins, [])
    A, NH = R.node_at(res, ho[0]), R.node_at(res, ho[1])
    p5 = R.cm_mul(ly, NH, conj(A)) if okh else (None, False)
    if okh and im_nz(p5):
        return 'c0'
    p4 = R.cm_mul(ly, N, conj(Lq)) if okq else (None, False)
    if okq and im_nz(p4):
        return 'c1'
    if okq and okh and p5[1] and p4[1]:
        w, ow = R.cm_mul(ly, p5[0], p4[0])
        if ow and re_pos(R.cm_neg(w)):
            return 'c4'
    hk, _ = KH.hkill(P, R, KL, chart, f, pins, kl)
    return 'H' if hk is not None else None
