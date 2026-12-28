#!/usr/bin/env python3
"""pk2_exact_v1.py): EXACT big-int Python twin of the Lean pair-tube check
PK2.XTV1 (outer-complex Taylor models XT over RouteA.GrAKraw inner models) + PK2.XCheckV1 (rowTestN, exclTest, xdata)
on evaluators MixHoTM.Eval.tvalues / tslopes, MixHoTM.ChkE.yfT / mT / resOuts / slopeOuts, op for op
(same foldl orders, same Nat truncations, same defaults).
* GrAKraw ops: verbatim copy of py/gra_port_copy_v1.py (port of GrAKrawV1 1d2d3213e0a7a077);
  knormTo / kmul / cstM: copy of py/gce2_exact_v1.py (= ZC13H1.GCE2.ProgV1).
* decG: mirror of ZC13H5.DecGV1.decG; enc_poly: the matching stream encoder (LSB first, field = magnitude << 1 | sign).
Programs: lists of tuples ('var', i) ('cst', kr, ki) ('add', a, b) ('sub', a, b) ('mul', a, b) ('neg', a) ('kmul', a, kr, ki)
('pow', a, m) ('cstD', kr, ki, e) (= MixHoTM.V0.Ins; register indices = 0-based instruction positions)."""
import sys

sys.set_int_max_str_digits(0)

# ------------------------------------------------------------------ GrAKraw (copy of gra_port_copy_v1.py)


def monos(D):
    out = []
    for g in range(D + 1):
        for a in range(g + 1):
            for b in range(g - a + 1):
                out.append((a, b, g - a - b))
    return out


def nmon(D):
    return (D + 1) * (D + 2) * (D + 3) // 6


class PL:
    def __init__(self, D, w):
        self.D = D
        self.w = w
        self.B = 2 * D + 1
        self._mon = monos(D)
        self._mask = None

    def pexp(self, t):
        return t[0] + self.B * t[1] + self.B * self.B * t[2]


def digit1(L):
    return 2 ** L.w - 1


def mask(L):
    if L._mask is None:
        acc = 0
        for t in monos(L.D):
            acc = acc + (digit1(L) << (L.w * L.pexp(t)))
        L._mask = acc
    return L._mask


class PM:
    __slots__ = ('p', 'm', 's', 'e', 'bd', 'ok')

    def __init__(self, p, m, s, e, bd, ok):
        self.p = p
        self.m = m
        self.s = s
        self.e = e
        self.bd = bd
        self.ok = ok


def pzero():
    return PM(0, 0, 0, 0, 0, True)


def dsum(L, x):
    return x % digit1(L)


def guard(L, b):
    return b < 2 ** (L.w - 16)


def shiftTo(L, sig, x):
    k = sig - x.s if sig >= x.s else 0
    return PM(x.p << k, x.m << k, sig, x.e << k, x.bd << k, x.ok and guard(L, x.bd << k))


def padd(L, x, y):
    sig = max(x.s, y.s)
    a = shiftTo(L, sig, x)
    b = shiftTo(L, sig, y)
    return PM(a.p + b.p, a.m + b.m, sig, a.e + b.e, a.bd + b.bd, a.ok and b.ok and guard(L, a.bd + b.bd))


def pneg(x):
    return PM(x.m, x.p, x.s, x.e, x.bd, x.ok)


def psub(L, x, y):
    return padd(L, x, pneg(y))


def pmul(L, MASK, x, y):
    xp = x.p * y.p + x.m * y.m
    xm = x.p * y.m + x.m * y.p
    kp = xp & MASK
    km = xm & MASK
    dropped = dsum(L, (xp - kp) + (xm - km))
    ax = dsum(L, x.p + x.m)
    ay = dsum(L, y.p + y.m)
    bd = 2 * nmon(L.D) * x.bd * y.bd
    return PM(kp, km, x.s + y.s, ax * y.e + ay * x.e + x.e * y.e + dropped, bd, x.ok and y.ok and guard(L, bd))


def czero():
    return (pzero(), pzero())


def cadd(L, x, y):
    return (padd(L, x[0], y[0]), padd(L, x[1], y[1]))


def csub(L, x, y):
    return (psub(L, x[0], y[0]), psub(L, x[1], y[1]))


def cneg(x):
    return (pneg(x[0]), pneg(x[1]))


def cmul(L, MASK, x, y):
    return (psub(L, pmul(L, MASK, x[0], y[0]), pmul(L, MASK, x[1], y[1])),
            padd(L, pmul(L, MASK, x[0], y[1]), pmul(L, MASK, x[1], y[0])))


def pmag(L, x):
    base = 2 ** L.w
    acc = x.e
    for t in L._mon:
        k = L.w * L.pexp(t)
        a = (x.p >> k) % base
        b = (x.m >> k) % base
        acc = acc + (a - b if b <= a else b - a)
    return acc


def pmagAt(L, St, x):
    m = pmag(L, x)
    if St <= x.s:
        sh = x.s - St
        return (m + (2 ** sh - 1)) >> sh
    return m << (St - x.s)


def pnegStrict(L, x):
    base = 2 ** L.w
    a0 = x.p % base
    b0 = x.m % base
    if b0 <= a0:
        return False
    negc0 = b0 - a0
    dev = x.e
    for t in L._mon[1:]:
        k = L.w * L.pexp(t)
        a = (x.p >> k) % base
        b = (x.m >> k) % base
        dev = dev + (a - b if b <= a else b - a)
    return x.ok and dev < negc0


def pconstS(L, S, v):
    if v < 0:
        av = -v
        return PM(0, av, S, 0, av, guard(L, av))
    return PM(v, 0, S, 0, v, guard(L, v))


# ------------------------------------------------------------------ GCE2 (copy of gce2_exact_v1.py)


def knormTo(L, St, x):
    if x.s <= St:
        return shiftTo(L, St, x)
    sh = x.s - St
    base = 2 ** L.w
    maskSh = 2 ** sh - 1
    np_ = 0
    nm = 0
    addE = 0
    nbd = 0
    for t in L._mon:
        k = L.w * L.pexp(t)
        a = (x.p >> k) % base
        b = (x.m >> k) % base
        if b <= a:
            v = a - b
            q = v >> sh
            rem = 0 if (v & maskSh) == 0 else 1
            np_ += q << k
            addE += rem
            nbd = q if nbd < q else nbd
        else:
            v = b - a
            q = v >> sh
            rem = 0 if (v & maskSh) == 0 else 1
            nm += q << k
            addE += rem
            nbd = q if nbd < q else nbd
    ne = ((x.e + maskSh) >> sh) + addE
    return PM(np_, nm, St, ne, nbd, x.ok and guard(L, nbd))


def cknormTo(L, St, x):
    return (knormTo(L, St, x[0]), knormTo(L, St, x[1]))


def kmul(L, M, S, x, y):
    return cknormTo(L, S, cmul(L, M, x, y))


def cstM(L, S, n):
    if 0 <= n:
        return (pconstS(L, S, n), pzero())
    return cneg((pconstS(L, S, -n), pzero()))


def getd(xs, i, d):
    return xs[i] if 0 <= i < len(xs) else d


# ------------------------------------------------------------------ PK2.XTV1


class XK:
    def __init__(self, L, S, DX):
        self.L = L
        self.S = S
        self.DX = DX


class XT:
    __slots__ = ('cs', 'er')

    def __init__(self, cs, er):
        self.cs = cs
        self.er = er


def kcok(c):
    return c[0].ok and c[1].ok


def cmagK(K, c):
    return pmagAt(K.L, K.S, c[0]) + pmagAt(K.L, K.S, c[1])


def smag(K, X):
    return sum(cmagK(K, c) for c in X.cs)


def allok(X):
    return all(kcok(c) for c in X.cs)


def ceilS(S, z):
    return (z + (2 ** S - 1)) >> S


def xfail(b):
    return XT([], b)


def xzero():
    return XT([], 0)


def zipL(f, xs, ys):
    n = min(len(xs), len(ys))
    return [f(xs[i], ys[i]) for i in range(n)] + list(xs[n:]) + list(ys[n:])


def xadd(K, a, b):
    r = XT(zipL(lambda x, y: cadd(K.L, x, y), a.cs, b.cs), a.er + b.er)
    if allok(r):
        return r
    return xfail(smag(K, a) + a.er + (smag(K, b) + b.er))


def xneg(a):
    return XT([cneg(c) for c in a.cs], a.er)


def xsub(K, a, b):
    return xadd(K, a, xneg(b))


def pcoef(K, a, b, m):
    acc = czero()
    MK = mask(K.L)
    for j in range(m + 1):
        mj = m - j if m >= j else 0
        if j < len(a) and mj < len(b):
            acc = cadd(K.L, acc, kmul(K.L, MK, K.S, getd(a, j, czero()), getd(b, mj, czero())))
    return acc


def plen(K, la, lb):
    if la == 0 or lb == 0:
        return 0
    return min(la + lb - 1, K.DX + 1)


def dropMag(K, a, b):
    acc = 0
    ma = [cmagK(K, c) for c in a]
    mb = [cmagK(K, c) for c in b]
    for j in range(len(a)):
        for k in range(len(b)):
            if K.DX < j + k:
                acc = acc + ma[j] * mb[k]
    return acc


def xmulRaw(K, a, b):
    sa = smag(K, a)
    sb = smag(K, b)
    cs = [pcoef(K, a.cs, b.cs, m) for m in range(plen(K, len(a.cs), len(b.cs)))]
    return XT(cs, ceilS(K.S, a.er * sb + b.er * sa + a.er * b.er + dropMag(K, a.cs, b.cs))), sa, sb


def xmul(K, a, b):
    r, sa, sb = xmulRaw(K, a, b)
    if allok(r):
        return r
    return xfail(ceilS(K.S, (sa + a.er) * (sb + b.er)))


def rconst(K, n):
    return cstM(K.L, K.S, n)[0]


def ccst(K, nr, ni):
    return (rconst(K, nr), rconst(K, ni))


def xcst(K, kr, ki):
    c = ccst(K, kr * 2 ** K.S, ki * 2 ** K.S)
    if kcok(c):
        return XT([c], 0)
    return xfail((abs(kr) + abs(ki)) * 2 ** K.S)


def xcstD(K, kr, ki, e):
    if e <= K.S:
        c = ccst(K, kr * 2 ** (K.S - e), ki * 2 ** (K.S - e))
        if kcok(c):
            return XT([c], 0)
        return xfail((abs(kr) + abs(ki)) * 2 ** (K.S - e))
    return xfail(abs(kr) + abs(ki))


def xkmul(K, a, kr, ki):
    return xmul(K, xcst(K, kr, ki), a)


class XOps:
    """the computational part of PK2.xops K hL"""

    def __init__(self, K):
        self.K = K

    def zero(self):
        return xzero()

    def cst(self, kr, ki):
        return xcst(self.K, kr, ki)

    def add(self, a, b):
        return xadd(self.K, a, b)

    def sub(self, a, b):
        return xsub(self.K, a, b)

    def mul(self, a, b):
        return xmul(self.K, a, b)

    def neg(self, a):
        return xneg(a)

    def kmul(self, a, kr, ki):
        return xkmul(self.K, a, kr, ki)

    def cstD(self, kr, ki, e):
        return xcstD(self.K, kr, ki, e)


# ------------------------------------------------------------------ MixHoTM.Eval / ChkE (registers kept forward; tget mirrors
# regs.getD (regs.length - 1 - i) on the reversed Lean list, Nat truncation included)


def tget(O, regs, i):
    n = len(regs)
    p = max(max(n - 1, 0) - i, 0)
    if p < n:
        return regs[n - 1 - p]
    return O.zero()


def tpowL(O, A, m):
    acc = A
    for _ in range(m):
        acc = O.mul(acc, A)
    return acc


def tvalues(O, env, prog):
    regs = []
    for ins in prog:
        t = ins[0]
        if t == 'var':
            v = env[ins[1]] if ins[1] < len(env) else O.zero()
        elif t == 'cst':
            v = O.cst(ins[1], ins[2])
        elif t == 'add':
            v = O.add(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 'sub':
            v = O.sub(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 'mul':
            v = O.mul(tget(O, regs, ins[1]), tget(O, regs, ins[2]))
        elif t == 'neg':
            v = O.neg(tget(O, regs, ins[1]))
        elif t == 'kmul':
            v = O.kmul(tget(O, regs, ins[1]), ins[2], ins[3])
        elif t == 'pow':
            A = tget(O, regs, ins[1])
            v = O.mul(tpowL(O, A, max(ins[2] - 2, 0)), A)
        elif t == 'cstD':
            v = O.cstD(ins[1], ins[2], ins[3])
        else:
            raise ValueError(ins)
        regs.append(v)
    return regs


def tsget(O, nu, st, i):
    n = len(st)
    p = max(max(n - 1, 0) - i, 0)
    if p < n:
        return st[n - 1 - p]
    return (O.zero(), [None] * nu)


def sAddSub(O, isadd, x, y):
    if x is None and y is None:
        return None
    if y is None:
        return x
    if x is None:
        return y if isadd else O.neg(y)
    return O.add(x, y) if isadd else O.sub(x, y)


def sMul(O, A, B, sa, sb):
    if sa is None and sb is None:
        return None
    if sa is None:
        return O.mul(A, sb)
    if sb is None:
        return O.mul(sa, B)
    return O.add(O.mul(A, sb), O.mul(sa, B))


def zipWith(f, xs, ys):
    return [f(xs[i], ys[i]) for i in range(min(len(xs), len(ys)))]


def tslopes(O, k, nu, env, prog):
    st = []
    for ins in prog:
        t = ins[0]
        if t == 'var':
            i = ins[1]
            val = env[i] if i < len(env) else O.zero()
            sl = [(O.cst(1, 0) if j == i - k else None) for j in range(nu)] if k <= i else [None] * nu
            st.append((val, sl))
        elif t == 'cst':
            st.append((O.cst(ins[1], ins[2]), [None] * nu))
        elif t in ('add', 'sub'):
            A, sa = tsget(O, nu, st, ins[1])
            B, sb = tsget(O, nu, st, ins[2])
            isadd = t == 'add'
            st.append((O.add(A, B) if isadd else O.sub(A, B), zipWith(lambda x, y: sAddSub(O, isadd, x, y), sa, sb)))
        elif t == 'mul':
            A, sa = tsget(O, nu, st, ins[1])
            B, sb = tsget(O, nu, st, ins[2])
            st.append((O.mul(A, B), zipWith(lambda x, y: sMul(O, A, B, x, y), sa, sb)))
        elif t == 'neg':
            A, sa = tsget(O, nu, st, ins[1])
            st.append((O.neg(A), [None if z is None else O.neg(z) for z in sa]))
        elif t == 'kmul':
            A, sa = tsget(O, nu, st, ins[1])
            kr, ki = ins[2], ins[3]
            st.append((O.kmul(A, kr, ki), [None if z is None else O.kmul(z, kr, ki) for z in sa]))
        elif t == 'pow':
            A, sa = tsget(O, nu, st, ins[1])
            m = ins[2]
            P = tpowL(O, A, max(m - 2, 0))
            st.append((O.mul(P, A), [None if z is None else O.mul(O.kmul(P, m, 0), z) for z in sa]))
        elif t == 'cstD':
            st.append((O.cstD(ins[1], ins[2], ins[3]), [None] * nu))
        else:
            raise ValueError(ins)
    return st


def mget(O, M, i, j):
    row = M[i] if i < len(M) else []
    return row[j] if j < len(row) else O.zero()


def yfT(O, Y, F, nu, a):
    acc = O.zero()
    for j in range(nu):
        acc = O.add(acc, O.mul(mget(O, Y, a, j), F[j] if j < len(F) else O.zero()))
    return acc


def mT(O, Y, Sm, nu, a, b):
    acc = O.cst(1 if a == b else 0, 0)
    for j in range(nu):
        row = Sm[j] if j < len(Sm) else []
        s = row[b] if b < len(row) else None
        if s is not None:
            acc = O.sub(acc, O.mul(mget(O, Y, a, j), s))
    return acc


def resOuts(O, envR, prog, out):
    regs = tvalues(O, envR, prog)
    return [tget(O, regs, o) for o in out]


def slopeOuts(O, k, nu, envM, prog, out):
    st = tslopes(O, k, nu, envM, prog)
    return [tsget(O, nu, st, o)[1] for o in out]


# ------------------------------------------------------------------ PK2.XCheckV1


def xmagN(K, X):
    return smag(K, X) + X.er


def row_test(KR, KM, nu, YR, F, YM, Sm, radN, diag=None):
    """rowTestN KR.S nu (AN KR ..) (BN KM ..) radN; diag gets per-row ratios"""
    OR = XOps(KR)
    OM = XOps(KM)
    S = KR.S
    A = [xmagN(KR, yfT(OR, YR, F, nu, a if a < nu else a - nu)) for a in range(2 * nu)]
    Bm = {}
    for a in range(nu):
        for b in range(nu):
            Bm[(a, b)] = xmagN(KM, mT(OM, YM, Sm, nu, a, b))

    def B(a, b):
        return Bm[(a if a < nu else a - nu, b if b < nu else b - nu)]
    ok = all(getd(radN, a, 0) > 0 for a in range(2 * nu))
    worst = 0.0
    for a in range(2 * nu):
        lhs = A[a] * 2 ** S + sum(B(a, b) * getd(radN, b, 0) for b in range(2 * nu))
        rhs = getd(radN, a, 0) * 2 ** S
        if not lhs < rhs:
            ok = False
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    if diag is not None:
        diag['A'] = A
        diag['B'] = Bm
        diag['worst'] = worst
    return ok


def exclT(K, G):
    acc = 0
    for k in range(len(G.cs)):
        acc = acc + (0 if k == 2 else cmagK(K, G.cs[k]))
    return acc + G.er


def excl_test(K, G, diag=None):
    if len(G.cs) < 3:
        return False
    T = exclT(K, G)
    c = ccst(K, T, 0)
    c2 = getd(G.cs, 2, czero())
    d = csub(K.L, c, c2)
    res = allok(G) and kcok(c) and kcok(d) and pnegStrict(K.L, d[0])
    if diag is not None:
        diag['T'] = T
        diag['c2re0'] = (c2[0].p % 2 ** K.L.w - c2[0].m % 2 ** K.L.w, c2[0].s)
    return res


# ------------------------------------------------------------------ data streams (ZC13H5.decG mirror + encoder)


def tdeg(t):
    return t[0] + t[1] + t[2]


def decG(L, S, wd, dk, ts, cur, p=0, m=0, e=0, bd=0):
    for t in ts:
        modv = 2 ** wd(tdeg(t))
        fld = cur % modv
        cur = cur // modv
        if tdeg(t) <= dk:
            mag = fld // 2
            sh = L.w * L.pexp(t)
            if fld % 2 == 1:
                m = m + (mag << sh)
            else:
                p = p + (mag << sh)
            bd = mag if bd < mag else bd
        else:
            e = e + fld // 2
    return PM(p, m, S, e, bd, guard(L, bd)), cur


def enc_poly(wd, ts, coef):
    """coef: dict monomial -> int (at scale S); returns the stream Nat (LSB-first fields)"""
    cur = 0
    off = 0
    for t in ts:
        v = coef.get(t, 0)
        mag = abs(v)
        w = wd(tdeg(t))
        assert mag < 2 ** (w - 1), ('field overflow', t, v, w)
        cur = cur + (((mag << 1) | (1 if v < 0 else 0)) << off)
        off = off + w
    return cur


def xdata(K, wd, ts, streams):
    return XT([(decG(K.L, K.S, wd, K.L.D, ts, r)[0], decG(K.L, K.S, wd, K.L.D, ts, i)[0]) for (r, i) in streams], 0)


def xwiden(X, d):
    return XT(X.cs, X.er + d)


def selftest():
    L = PL(2, 128)
    K = XK(L, 40, 4)
    ts = monos(2)

    def wd(dg):
        return 72
    a = xdata(K, wd, ts, [(enc_poly(wd, ts, {(0, 0, 0): 3 << 40}), 0), (0, enc_poly(wd, ts, {(1, 0, 0): 1 << 39}))])
    b = xmul(K, a, a)
    print('selftest: len', len(b.cs), 'er', b.er, 'ok', allok(b), 'smag', smag(K, b))


if __name__ == '__main__':
    selftest()
