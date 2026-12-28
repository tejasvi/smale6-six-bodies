#!/usr/bin/env python3

# centre and polynomial preconditioner, k real parameters (normalized q in [-1,1]^k), n complex unknowns, realified rectangular boxes.
# SPEC v1 (what the Lean checker must reproduce bit-exactly):
# * scale 2^S (S = 64); real TM (c, e): c[i] Int coefficient of monomial i (total degree <= g, basis order: degree, then lex desc),
#   e >= 0 Int; value set at q: { sum_i c[i]/2^S q^alpha_i + eps : |eps| <= e/2^S }. Complex TM = (re TM, im TM).
# * add / sub / neg exact; kmul by a Gaussian integer exact; mul at order g:
#     kept c'[t] = floor(conv[t] / 2^S) for deg t <= g;
#     e' = ceil(HI / 2^S) + ceil((Na eb + Nb ea + ea eb) / 2^S) + nm(g)
#     with N_d = sum_{deg i = d} |c[i]|, Na = sum_d N_d(a), HI = sum_{d1 + d2 > g} N_d1(a) N_d2(b);
#   guard (packed slot capacity): Na * Nb < 2^(W-1), W = 256 (the checker fails if violated).
# * mag(T) = sum |c| + e (bound of |value| * 2^S); trunc to order g' moves sum_{deg > g'} |c| into e.
# * SLP rows: instructions v (variable), c (Gaussian-integer constant, exact), a, s, m, n, k (Gaussian-integer scalar), p (power m >= 2,
#   left-to-right products). Forward-mode slopes: S(v_j) = 1, S(m(a,b)) = A (x) S_b + S_a (x) B, S(p(a,m)) = (m A^(m-1)) (x) S_a.
# * series mode (option B centre / Y computation): the same kept parts, remainders dropped (no soundness needed there).
# * check: residual R_i = rows(P, Xc) at order gR; YF_i = sum_j Y_ij (x) R_j; A_a = mag(Re/Im YF);
#   box TMs: unknown j = trunc_gM(Xc_j) with e += rR_j (re), rI_j (im); slopes S_ij at order gM; M = I - Y (x) S;
#   realified B; row test A_a 2^S + sum_b B_ab rad_b < rad_a 2^S for all a < 2n, all rad > 0.
import itertools

S = 64
W = 256
ONE = 1 << S


OPS = {}


def _cnt(g, k=1):
    OPS[g] = OPS.get(g, 0) + k


def cdiv(a, b):
    return -((-a) // b)


class Basis:
    _cache = {}

    def __new__(cls, k, g):
        key = (k, g)
        if key in cls._cache:
            return cls._cache[key]
        self = object.__new__(cls)
        self.k, self.g = k, g
        monos = []
        for d in range(g + 1):
            for a in sorted(itertools.product(range(d + 1), repeat=k), reverse=True):
                if sum(a) == d:
                    monos.append(a)
        self.monos = monos
        self.nm = len(monos)
        self.idx = {a: i for i, a in enumerate(monos)}
        self.deg = [sum(a) for a in monos]
        pairs = []
        for i, a in enumerate(monos):
            for j, b in enumerate(monos):
                if sum(a) + sum(b) <= g:
                    pairs.append((i, j, self.idx[tuple(x + y for x, y in zip(a, b))]))
        self.pairs = pairs
        self.unit = [self.idx[tuple(1 if s == t else 0 for s in range(k))] for t in range(k)] if g >= 1 else []
        cls._cache[key] = self
        return self


class GuardFail(Exception):
    pass


# ------------------------------------------------------------------ real TMs: (c list, e) with basis B implicit
def r_const(B, x):
    c = [0] * B.nm
    c[0] = x
    return (c, 0)


def r_add(a, b):
    return ([x + y for x, y in zip(a[0], b[0])], a[1] + b[1])


def r_sub(a, b):
    return ([x - y for x, y in zip(a[0], b[0])], a[1] + b[1])


def r_neg(a):
    return ([-x for x in a[0]], a[1])


def r_kmul(a, k):
    return ([k * x for x in a[0]], abs(k) * a[1])


def norms(B, c):
    N = [0] * (B.g + 1)
    for i, x in enumerate(c):
        N[B.deg[i]] += abs(x)
    return N


def r_mag(a):
    return sum(abs(x) for x in a[0]) + a[1]


def r_mul(B, a, b, series=False):
    ca, cb = a[0], b[0]
    conv = [0] * B.nm
    for i, j, t in B.pairs:
        x, y = ca[i], cb[j]
        if x and y:
            conv[t] += x * y
    kept = [v >> S for v in conv]  # floor
    if series:
        return (kept, 0)
    Na, Nb = norms(B, ca), norms(B, cb)
    sa, sb = sum(Na), sum(Nb)
    if sa * sb >= (1 << (W - 1)):
        raise GuardFail('slot')
    g = B.g
    tail = [0] * (g + 2)
    for d in range(g, -1, -1):
        tail[d] = tail[d + 1] + Nb[d]
    hi = sum(Na[d1] * tail[g - d1 + 1] for d1 in range(g + 1))
    e = cdiv(hi, ONE) + cdiv(sa * b[1] + sb * a[1] + a[1] * b[1], ONE) + B.nm
    return (kept, e)


def r_trunc(Bfrom, Bto, a):
    c = [0] * Bto.nm
    drop = 0
    for i, m in enumerate(Bfrom.monos):
        j = Bto.idx.get(m)
        if j is None:
            drop += abs(a[0][i])
        else:
            c[j] = a[0][i]
    return (c, a[1] + drop)


# ------------------------------------------------------------------ complex TMs
def c_const(B, re, im):
    return (r_const(B, re), r_const(B, im))


def c_add(z, w):
    return (r_add(z[0], w[0]), r_add(z[1], w[1]))


def c_sub(z, w):
    return (r_sub(z[0], w[0]), r_sub(z[1], w[1]))


def c_neg(z):
    return (r_neg(z[0]), r_neg(z[1]))


def c_kmul(z, kre, kim):
    # (kre + i kim)(x + i y) = (kre x - kim y) + i (kre y + kim x), exact
    if kim == 0:
        return (r_kmul(z[0], kre), r_kmul(z[1], kre))
    if kre == 0:
        return (r_kmul(r_neg(z[1]), kim), r_kmul(z[0], kim))
    return (r_sub(r_kmul(z[0], kre), r_kmul(z[1], kim)), r_add(r_kmul(z[1], kre), r_kmul(z[0], kim)))


def c_mul(B, z, w, series=False):
    _cnt(B.g, 4)
    return (r_sub(r_mul(B, z[0], w[0], series), r_mul(B, z[1], w[1], series)),
            r_add(r_mul(B, z[0], w[1], series), r_mul(B, z[1], w[0], series)))


def c_trunc(Bf, Bt, z):
    return (r_trunc(Bf, Bt, z[0]), r_trunc(Bf, Bt, z[1]))


def c_iszero(z):
    return z[0][1] == 0 and z[1][1] == 0 and not any(z[0][0]) and not any(z[1][0])


# ------------------------------------------------------------------ SLP from sympy (exact Gaussian-integer constants)
class SLP:
    def __init__(self, exprs, syms):
        import sympy as sp
        self.sp = sp
        self.si = {s: i for i, s in enumerate(syms)}
        self.ins = []
        self.memo = {}
        self.out = [self._c(e) for e in exprs]

    def _emit(self, ins):
        if ins in self.memo:
            return self.memo[ins]
        self.ins.append(ins)
        r = len(self.ins) - 1
        self.memo[ins] = r
        return r

    @staticmethod
    def _gauss(e):
        re_, im_ = e.as_real_imag()
        if not (re_.is_Integer and im_.is_Integer):
            raise ValueError('non Gaussian-integer constant %s' % e)
        return int(re_), int(im_)

    def _c(self, e):
        sp = self.sp
        if e.is_Symbol:
            return self._emit(('v', self.si[e]))
        if e.is_number:
            kre, kim = self._gauss(e)
            return self._emit(('c', kre, kim))
        if e.is_Add:
            args = list(e.args)
            r = self._c(args[0])
            for a in args[1:]:
                if a.is_Mul and a.args[0].is_number and self._gauss(a.args[0]) == (-1, 0):
                    r = self._emit(('s', r, self._c(sp.Mul(*a.args[1:]))))
                else:
                    r = self._emit(('a', r, self._c(a)))
            return r
        if e.is_Mul:
            args = list(e.args)
            kc = None
            if args[0].is_number:
                kc = self._gauss(args[0])
                args = args[1:]
            r = self._c(args[0])
            for a in args[1:]:
                r = self._emit(('m', r, self._c(a)))
            if kc is not None and kc != (1, 0):
                r = self._emit(('n', r)) if kc == (-1, 0) else self._emit(('k', r, kc[0], kc[1]))
            return r
        if e.is_Pow:
            b, ex = e.args
            if not (ex.is_Integer and ex > 1):
                raise ValueError('bad power %s' % e)
            return self._emit(('p', self._c(b), int(ex)))
        raise ValueError('unsupported %s' % type(e))

    def counts(self):
        cnt = {}
        for x in self.ins:
            cnt[x[0]] = cnt.get(x[0], 0) + 1
        nmul = cnt.get('m', 0) + sum(x[2] - 1 for x in self.ins if x[0] == 'p')
        return cnt, nmul


def slp_values(slp, B, env, series=False):
    """env: list of complex TMs for the variables. Returns (V list per register, POW cache: register -> A^(m-1))."""
    V = [None] * len(slp.ins)
    PW = {}
    for r, ins in enumerate(slp.ins):
        t = ins[0]
        if t == 'v':
            V[r] = env[ins[1]]
        elif t == 'c':
            V[r] = c_const(B, ins[1] * ONE, ins[2] * ONE)
        elif t == 'd':
            V[r] = c_dyadic(B, ins[1], ins[2], ins[3])
        elif t == 'a':
            V[r] = c_add(V[ins[1]], V[ins[2]])
        elif t == 's':
            V[r] = c_sub(V[ins[1]], V[ins[2]])
        elif t == 'm':
            V[r] = c_mul(B, V[ins[1]], V[ins[2]], series)
        elif t == 'n':
            V[r] = c_neg(V[ins[1]])
        elif t == 'k':
            V[r] = c_kmul(V[ins[1]], ins[2], ins[3])
        elif t == 'p':
            A = V[ins[1]]
            acc = A
            for _ in range(ins[2] - 2):
                acc = c_mul(B, acc, A, series)
            PW[r] = acc  # A^(m-1)
            V[r] = c_mul(B, acc, A, series)
        else:
            raise ValueError(t)
    return V, PW


def slp_slopes(slp, B, V, PW, k, n, series=False):
    """forward-mode slopes w.r.t. the unknowns (variables k..k+n-1): list per register of dict j -> complex TM."""
    Sl = [None] * len(slp.ins)
    for r, ins in enumerate(slp.ins):
        t = ins[0]
        if t == 'v':
            j = ins[1] - k
            Sl[r] = {j: c_const(B, ONE, 0)} if 0 <= j < n else {}
        elif t in ('c', 'd'):
            Sl[r] = {}
        elif t in ('a', 's'):
            Sa, Sb = Sl[ins[1]], Sl[ins[2]]
            d = dict(Sa)
            for j, v in Sb.items():
                d[j] = (c_add(d[j], v) if t == 'a' else c_sub(d[j], v)) if j in d else (v if t == 'a' else c_neg(v))
            Sl[r] = d
        elif t == 'n':
            Sl[r] = {j: c_neg(v) for j, v in Sl[ins[1]].items()}
        elif t == 'k':
            Sl[r] = {j: c_kmul(v, ins[2], ins[3]) for j, v in Sl[ins[1]].items()}
        elif t == 'm':
            A, Bv = V[ins[1]], V[ins[2]]
            Sa, Sb = Sl[ins[1]], Sl[ins[2]]
            d = {}
            for j in set(Sa) | set(Sb):
                acc = None
                if j in Sb:
                    acc = c_mul(B, A, Sb[j], series)
                if j in Sa:
                    u = c_mul(B, Sa[j], Bv, series)
                    acc = u if acc is None else c_add(acc, u)
                d[j] = acc
            Sl[r] = d
        elif t == 'p':
            mA = c_kmul(PW[r], ins[2], 0)
            Sl[r] = {j: c_mul(B, mA, v, series) for j, v in Sl[ins[1]].items()}
        else:
            raise ValueError(t)
    return Sl


# ------------------------------------------------------------------ certificate check
def par_env(B, pc, h):
    """pc, h: Int lists (scale 2^S): p_t = pc_t + h_t q_t."""
    out = []
    for t in range(B.k):
        c = [0] * B.nm
        c[0] = pc[t]
        if B.g >= 1:
            c[B.unit[t]] = h[t]
        out.append(((c, 0), r_const(B, 0)))
    return out


def poly_to_basis(Bc, B, coeffs):
    """coeffs over basis Bc (lists of Ints) -> basis B (zero padded / truncated with drop into e)."""
    return r_trunc(Bc, B, (list(coeffs), 0))


def check(rows, cert, k, n, detail=False):
    ""
    gR, gM, cdeg, ydeg = cert['gR'], cert['gM'], cert['cdeg'], cert['ydeg']
    BR, BM, BC, BY = Basis(k, gR), Basis(k, gM), Basis(k, cdeg), Basis(k, ydeg)
    try:
        envR = par_env(BR, cert['pc'], cert['h']) + [(poly_to_basis(BC, BR, xr), poly_to_basis(BC, BR, xi)) for xr, xi in cert['X']]
        VR, _ = slp_values(rows, BR, envR)
        Rv = [VR[o] for o in rows.out]
        YR = [[(poly_to_basis(BY, BR, yr), poly_to_basis(BY, BR, yi)) for yr, yi in row] for row in cert['Y']]
        A = [0] * (2 * n)
        for a in range(n):
            acc = c_const(BR, 0, 0)
            for j in range(n):
                acc = c_add(acc, c_mul(BR, YR[a][j], Rv[j]))
            A[a] = r_mag(acc[0])
            A[n + a] = r_mag(acc[1])
        envM = par_env(BM, cert['pc'], cert['h'])
        for j, (xr, xi) in enumerate(cert['X']):
            tr = poly_to_basis(BC, BM, xr)
            ti = poly_to_basis(BC, BM, xi)
            envM.append(((tr[0], tr[1] + cert['rR'][j]), (ti[0], ti[1] + cert['rI'][j])))
        Vmid, PWM = slp_values(rows, BM, envM)
        SM = slp_slopes(rows, BM, Vmid, PWM, k, n)
        Smat = [[SM[o].get(j) for j in range(n)] for o in rows.out]
        YM = [[(poly_to_basis(BY, BM, yr), poly_to_basis(BY, BM, yi)) for yr, yi in row] for row in cert['Y']]
        Bm = [[0] * (2 * n) for _ in range(2 * n)]
        for a in range(n):
            for b in range(n):
                acc = c_const(BM, ONE if a == b else 0, 0)
                for j in range(n):
                    if Smat[j][b] is not None:
                        acc = c_sub(acc, c_mul(BM, YM[a][j], Smat[j][b]))
                mre, mim = r_mag(acc[0]), r_mag(acc[1])
                Bm[a][b] = mre
                Bm[a][n + b] = mim
                Bm[n + a][b] = mim
                Bm[n + a][n + b] = mre
    except GuardFail:
        return False, float('inf'), None, None
    rad = list(cert['rR']) + list(cert['rI'])
    if min(rad) <= 0:
        return False, float('inf'), A, Bm
    ok, worst = True, 0.0
    for a in range(2 * n):
        tot = A[a] * ONE + sum(Bm[a][b] * rad[b] for b in range(2 * n))
        lim = rad[a] * ONE
        worst = max(worst, float(tot // max(1, lim // (1 << 20))) / (1 << 20) if tot > lim * 1000 else tot / lim)
        if not tot < lim:
            ok = False
    return ok, worst, A, Bm


# ------------------------------------------------------------------ OPTION B: in-kernel series Newton from a seed (spec v1-B)
# seed: x0 (n complex Ints, scale 2^S), Y0 (n x n complex Ints, scale 2^S; may be coarse), box (pc, h).
# (1) point refinement of Y0 by Newton-Schulz at order 0: Y <- Y (2I - J0 Y), NY0 times (J0 = slopes at z = w = x0, order 0);

# (3) Y(q): J = slopes at z = w = trunc_ydeg(X) (series, order ydeg); Y = const(Y0); NY times: Y <- Y (2I - J Y);
# (4) check with (X, Y).  Op counter: real products per order (OPS[g]).
def c_mul_c(B, z, w, series):
    return c_mul(B, z, w, series)


def mat_mul(B, A, Bm, n, series=True):
    out = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = c_const(B, 0, 0)
            for l in range(n):
                if A[i][l] is not None and Bm[l][j] is not None:
                    acc = c_add(acc, c_mul_c(B, A[i][l], Bm[l][j], series))
            out[i][j] = acc
    return out


def jac_series(rows, B, env, k, n):
    V, PW = slp_values(rows, B, env, series=True)
    Sl = slp_slopes(rows, B, V, PW, k, n, series=True)
    return [[Sl[o].get(j) for j in range(n)] for o in rows.out], V


def seed_newton(rows, seed, k, n, cdeg, ydeg, NC=None, NY=3, NY0=3):
    BC, BY, B0 = Basis(k, cdeg), Basis(k, ydeg), Basis(k, 0)
    pc, h = seed['pc'], seed['h']
    x0 = seed['x0']
    # (1) point Newton-Schulz on Y0
    env0 = par_env(B0, pc, h) + [(r_const(B0, xr), r_const(B0, xi)) for xr, xi in x0]
    J0, _ = jac_series(rows, B0, env0, k, n)
    Y = [[c_const(B0, yr, yi) for yr, yi in row] for row in seed['Y0']]
    for _ in range(NY0):
        JY = mat_mul(B0, J0, Y, n)
        Z = [[c_sub(c_const(B0, 2 * ONE if i == j else 0, 0), JY[i][j]) for j in range(n)] for i in range(n)]
        Y = mat_mul(B0, Y, Z, n)
    Y0 = [[(Y[i][j][0][0][0], Y[i][j][1][0][0]) for j in range(n)] for i in range(n)]
    # (2) centre series
    YC = [[c_const(BC, yr, yi) for yr, yi in row] for row in Y0]
    X = [c_const(BC, xr, xi) for xr, xi in x0]
    P = par_env(BC, pc, h)
    for _ in range(NC if NC is not None else cdeg + 1):
        V, _ = slp_values(rows, BC, P + X, series=True)
        F = [V[o] for o in rows.out]
        for i in range(n):
            acc = c_const(BC, 0, 0)
            for j in range(n):
                acc = c_add(acc, c_mul_c(BC, YC[i][j], F[j], True))
            X[i] = c_sub(X[i], acc)
    # (3) Y(q) by Newton-Schulz at order ydeg
    XY = [c_trunc(BC, BY, x) for x in X]
    XY = [((zr[0], 0), (zi[0], 0)) for zr, zi in XY]
    J, _ = jac_series(rows, BY, par_env(BY, pc, h) + XY, k, n)
    Yq = [[c_const(BY, yr, yi) for yr, yi in row] for row in Y0]
    for _ in range(NY):
        JY = mat_mul(BY, J, Yq, n)
        Z = [[c_sub(c_const(BY, 2 * ONE if i == j else 0, 0), JY[i][j]) for j in range(n)] for i in range(n)]
        Yq = mat_mul(BY, Yq, Z, n)
    Xc = [(zr[0], zi[0]) for zr, zi in X]
    Yc = [[(y[0][0], y[1][0]) for y in row] for row in Yq]
    return Xc, Yc


def seed_newton_inc(rows, seed, k, n, cdeg, ydeg, NY0=3):
    ""
    B0 = Basis(k, 0)
    pc, h = seed['pc'], seed['h']
    x0 = seed['x0']
    env0 = par_env(B0, pc, h) + [(r_const(B0, xr), r_const(B0, xi)) for xr, xi in x0]
    J0, _ = jac_series(rows, B0, env0, k, n)
    Y = [[c_const(B0, yr, yi) for yr, yi in row] for row in seed['Y0']]
    for _ in range(NY0):
        JY = mat_mul(B0, J0, Y, n)
        Z = [[c_sub(c_const(B0, 2 * ONE if i == j else 0, 0), JY[i][j]) for j in range(n)] for i in range(n)]
        Y = mat_mul(B0, Y, Z, n)
    Y0 = [[(Y[i][j][0][0][0], Y[i][j][1][0][0]) for j in range(n)] for i in range(n)]
    Bprev = B0
    X = [c_const(B0, xr, xi) for xr, xi in x0]
    for i in range(1, cdeg + 1):
        Bi = Basis(k, i)
        X = [((r_trunc(Bprev, Bi, (z[0][0], 0))[0], 0), (r_trunc(Bprev, Bi, (z[1][0], 0))[0], 0)) for z in X]
        V, _ = slp_values(rows, Bi, par_env(Bi, pc, h) + X, series=True)
        F = [V[o] for o in rows.out]
        YC = [[c_const(Bi, yr, yi) for yr, yi in row] for row in Y0]
        for a in range(n):
            acc = c_const(Bi, 0, 0)
            for j in range(n):
                acc = c_add(acc, c_mul(Bi, YC[a][j], F[j], True))
            X[a] = c_sub(X[a], acc)
        X = [((z[0][0], 0), (z[1][0], 0)) for z in X]
        Bprev = Bi
    BY = Basis(k, ydeg)
    XY = [c_trunc(Bprev, BY, z) for z in X]
    XY = [((zr[0], 0), (zi[0], 0)) for zr, zi in XY]
    J, _ = jac_series(rows, BY, par_env(BY, pc, h) + XY, k, n)
    m = 0
    Yq = [[c_const(B0, yr, yi) for yr, yi in row] for row in Y0]
    Bq = B0
    while m < ydeg:
        m = min(2 * m + 1, ydeg)
        Bm_ = Basis(k, m)
        Yq = [[((r_trunc(Bq, Bm_, (y[0][0], 0))[0], 0), (r_trunc(Bq, Bm_, (y[1][0], 0))[0], 0)) for y in row] for row in Yq]
        Jm = [[None if J[i][j] is None else ((r_trunc(BY, Bm_, (J[i][j][0][0], 0))[0], 0), (r_trunc(BY, Bm_, (J[i][j][1][0], 0))[0], 0))
               for j in range(n)] for i in range(n)]
        JY = mat_mul(Bm_, Jm, Yq, n)
        Z = [[c_sub(c_const(Bm_, 2 * ONE if i == j else 0, 0), JY[i][j]) for j in range(n)] for i in range(n)]
        Yq = mat_mul(Bm_, Yq, Z, n)
        Yq = [[((y[0][0], 0), (y[1][0], 0)) for y in row] for row in Yq]
        Bq = Bm_
    Xc = [(zr[0], zi[0]) for zr, zi in X]
    Yc = [[(y[0][0], y[1][0]) for y in row] for row in Yq]
    return Xc, Yc


# ------------------------------------------------------------------ certified reciprocal + conj (kill programs; values only)
def c_conj(z):
    return (z[0], r_neg(z[1]))


def c_inv(B, z, newton_iters=None):
    """certified complex reciprocal of the TM z at order B.g: Y = series Newton inverse; E = 1 - z (x) Y (check mode);
    delta = mag(E.re) + mag(E.im) (>= |E|); fails (GuardFail) unless delta < ONE; result = Y with remainder
    ceil((mag(Y.re) + mag(Y.im)) * delta / (ONE - delta)) on both parts (|1/t - y| <= |y| delta / (1 - delta))."""
    a, b = z[0][0][0], z[1][0][0]
    den = a * a + b * b
    if den == 0:
        raise GuardFail('inv: zero constant term')
    y = (r_const(B, (a << (2 * S)) // den), r_const(B, ((-b) << (2 * S)) // den))
    zs = ((z[0][0], 0), (z[1][0], 0))
    two = c_const(B, 2 * ONE, 0)
    for _ in range(newton_iters if newton_iters is not None else B.g.bit_length() + 2):
        y = c_mul(B, y, c_sub(two, c_mul(B, zs, y, True)), True)
        y = ((y[0][0], 0), (y[1][0], 0))
    E = c_sub(c_const(B, ONE, 0), c_mul(B, z, y))
    delta = r_mag(E[0]) + r_mag(E[1])
    if delta >= ONE:
        raise GuardFail('inv: delta >= 1')
    my = r_mag(y[0]) + r_mag(y[1])
    ey = cdiv(my * delta, ONE - delta)
    return ((y[0][0], ey), (y[1][0], ey))


def c_dyadic(B, kr, ki, e):
    """exact dyadic constant (kr + i ki) / 2^e at scale 2^S (Lean MixHoTM.V0.Ins.cstD); exact only for e <= S"""
    if e > S:
        raise GuardFail('dyadic constant with e > S is not exact')
    return c_const(B, kr << (S - e), ki << (S - e))


def c_sqrt(B, z, newton_iters=None):
    ""
    import cmath
    a, b = z[0][0][0], z[1][0][0]
    s0 = cmath.sqrt(complex(a, b) / ONE)
    if s0.real <= 0:
        raise GuardFail('sqrt: constant term on or near the branch cut')
    y = (r_const(B, int(round(s0.real * ONE))), r_const(B, int(round(s0.imag * ONE))))
    zs = ((z[0][0], 0), (z[1][0], 0))
    two = c_const(B, 2 * ONE, 0)
    its = newton_iters if newton_iters is not None else B.g.bit_length() + 8
    for _ in range(its):
        a0, b0 = y[0][0][0], y[1][0][0]
        den = a0 * a0 + b0 * b0
        if den == 0:
            raise GuardFail('sqrt: zero iterate')
        u = (r_const(B, (a0 << (2 * S)) // den), r_const(B, ((-b0) << (2 * S)) // den))
        for _ in range(B.g.bit_length() + 3):
            u = c_mul(B, u, c_sub(two, c_mul(B, y, u, True)), True)
            u = ((u[0][0], 0), (u[1][0], 0))
        w = c_add(y, c_mul(B, zs, u, True))
        y = (([v >> 1 for v in w[0][0]], 0), ([v >> 1 for v in w[1][0]], 0))
    E = c_sub(z, c_mul(B, y, y))
    eps = r_mag(E[0]) + r_mag(E[1])
    cre = y[0][0]
    m = cre[0] - sum(abs(v) for v in cre[1:])
    if m <= 0:
        raise GuardFail('sqrt: Re y not bounded away from 0 on the box')
    ey = cdiv(eps * ONE, m)
    return ((y[0][0], ey), (y[1][0], ey))


def slp_values_k(slp_ins, B, env):
    """values-only evaluation for KILL programs (instructions v c d a s m n k p plus 'i' = inverse, 'j' = conj,
    'r' = principal square root, 'd' = exact dyadic constant)."""
    V = [None] * len(slp_ins)
    for r, ins in enumerate(slp_ins):
        t = ins[0]
        if t == 'v':
            V[r] = env[ins[1]]
        elif t == 'c':
            V[r] = c_const(B, ins[1] * ONE, ins[2] * ONE)
        elif t == 'a':
            V[r] = c_add(V[ins[1]], V[ins[2]])
        elif t == 's':
            V[r] = c_sub(V[ins[1]], V[ins[2]])
        elif t == 'm':
            V[r] = c_mul(B, V[ins[1]], V[ins[2]])
        elif t == 'n':
            V[r] = c_neg(V[ins[1]])
        elif t == 'k':
            V[r] = c_kmul(V[ins[1]], ins[2], ins[3])
        elif t == 'p':
            A = V[ins[1]]
            acc = A
            for _ in range(ins[2] - 1):
                acc = c_mul(B, acc, A)
            V[r] = acc
        elif t == 'd':
            V[r] = c_dyadic(B, ins[1], ins[2], ins[3])
        elif t == 'i':
            V[r] = c_inv(B, V[ins[1]])
        elif t == 'j':
            V[r] = c_conj(V[ins[1]])
        elif t == 'r':
            V[r] = c_sqrt(B, V[ins[1]])
        else:
            raise ValueError(t)
    return V
