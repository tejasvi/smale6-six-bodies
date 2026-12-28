"""end_cell.py: the Lean text of one cell near the end T = 0 of a chart.

A configuration is given by the masses m1, m2 (m3 = 1 - m1 - m2) and a number T > 0. The seven unknowns are z = (u2, u3, xi, eta, k12, k13, k23): u2, u3 the
leading values of two bodies on the axis, x = -u2 (1 + T xi), y = -u3 (1 + T eta) their distances, and k12, k13, k23 the three inverse distances between the bodies,
freed of a factor sqrt(T). They solve the seven equations equations(); at T = 0 there are twelve solutions.
A cell is a square of masses (middle m1c, m2c, half side hq) times an interval of T (middle Tc, half length dT), all whole numbers over 2^30.
For each of the twelve solutions the text holds a tube over the cell: polynomials of degree 6 in the three parameters for the unknowns, seven radii, and an
approximate inverse of the derivatives (degree 1). The kernel checks with whole numbers that every tube holds a solution, that the solutions in it meet an
exclusion criterion (one number is smaller in size than a bound times another one, last_test()), and that the twelve tubes and their mirror images lie apart.

Three forms of the text:
  plain    the radii are four times the smallest ones that pass (EndBlkV1M)
  sharp    the size of the equations at the middle of the tube is bounded by a product of degree 10 (EndBlkSV1)
  factor   sharp, and the two numbers of the last test are multiplied by a common polynomial of degree 3 where that is needed (EndBlkSGV1)"""
import math
import numerics as N
import models as M
import start
from rows import System, Rows
import mpmath as mp
np = N.np

SC, S = 60, 184
ONE, Q30 = 1 << SC, 1 << 30
GRID = 20
NU = 7


# ---------------------------------------------------------------- the equations
def parts(B):
    u2, u3, xi, et, k12, k13, k23 = (B.fv(j) for j in range(NU))
    m1, m2, m3, T = (B.pv(k) for k in range(4))
    one = B.one()
    a = B.mul(u2, u2)
    b = B.mul(u3, u3)
    Txi = B.mul(T, xi)
    Tet = B.mul(T, et)
    x = B.neg(B.mul(u2, B.add(one, Txi)))
    y = B.neg(B.mul(u3, B.add(one, Tet)))
    return u2, u3, xi, et, k12, k13, k23, m1, m2, m3, T, one, a, b, Txi, Tet, x, y


def equations(B):
    u2, u3, xi, et, k12, k13, k23, m1, m2, m3, T, one, a, b, Txi, Tet, x, y = parts(B)
    mul, add, sub, neg = B.mul, B.add, B.sub, B.neg
    two, three, I = B.cst(2 * ONE), B.cst(3 * ONE), B.cst(0, ONE)
    Tm, Tp = sub(T, I), add(T, I)
    TmTp = mul(Tm, Tp)
    m2s = mul(m2, m2)
    m1s = mul(m1, m1)
    # five nodes that the equations do not use; they stay in the list, because the numbering of the nodes is part of the Lean kit
    mul(mul(m1, m2s), mul(Tm, Tm))
    B.smul(2, mul(mul(m1s, m2), TmTp))
    add(mul(mul(m1s, m1), mul(Tp, Tp)), mul(add(mul(m2s, m2), mul(mul(m3, m3), m3)), mul(Tm, Tm)))
    B.smul(2, mul(mul(m1, m2s), TmTp))
    mul(mul(m1s, m2), mul(Tp, Tp))
    Q = add(add(mul(mul(m1, a), b), mul(m2, b)), mul(m3, a))
    EA = add(add(mul(mul(m3, Tm), u3), mul(m1, Tp)), mul(mul(m2, Tm), u2))
    s23 = add(mul(m2, u2), mul(m3, u3))
    px = add(add(three, B.smul(3, Txi)), mul(Txi, Txi))
    pz = add(add(three, B.smul(3, Tet)), mul(Tet, Tet))
    inner = add(mul(mul(m2, u2), mul(xi, px)), mul(mul(m3, u3), mul(et, pz)))
    R0 = sub(neg(B.smul(2, s23)), mul(Tp, inner))
    k12s, k13s, k23s = mul(k12, k12), mul(k13, k13), mul(k23, k23)
    E12 = sub(mul(mul(sub(a, one), mul(xi, add(two, Txi))), k12s), one)
    E13 = sub(mul(mul(sub(b, one), mul(et, add(two, Tet))), k13s), one)
    E23 = sub(mul(mul(mul(sub(b, a), sub(et, xi)), add(two, add(Txi, Tet))), k23s), one)
    a2, b2, x2, y2 = mul(a, a), mul(b, b), mul(x, x), mul(y, y)
    K = sub(sub(mul(mul(x, sub(a2, x2)), mul(k12s, k12)), mul(mul(y, sub(b2, y2)), mul(k13s, k13))),
            mul(mul(mul(x, y), sub(mul(a2, y2), mul(b2, x2))), mul(k23s, k23)))
    return [Q, EA, R0, E12, E13, E23, K]


def last_test(B):
    """the numbers of the last test: a b num, L0', T, x, y"""
    u2, u3, xi, et, k12, k13, k23, m1, m2, m3, T, one, a, b, Txi, Tet, x, y = parts(B)
    mul, add, sub = B.mul, B.add, B.sub
    num = add(add(m1, mul(mul(m2, a), x)), mul(mul(m3, b), y))
    abnum = mul(mul(a, b), num)
    k12c = mul(mul(k12, k12), k12)
    k13c = mul(mul(k13, k13), k13)
    L0 = add(mul(mul(mul(b, m2), mul(x, sub(mul(a, a), mul(x, x)))), k12c), mul(mul(mul(a, m3), mul(y, sub(mul(b, b), mul(y, y)))), k13c))
    return [abnum, L0, T, x, y]


EQ = System(ONE, NU, equations)
_K = Rows(ONE)
TEST, TESTO = _K.program(last_test(_K))
assert EQ.Fo == [32, 39, 59, 68, 74, 82, 103] and TESTO == [28, 47, 9, 17, 20]      # the places that the Lean kit names


# ---------------------------------------------------------------- the cell
class Cell:
    def __init__(self, m1q, m2q, m1c, m2c, hq, Tc, dT):
        self.m1q, self.m2q, self.m1cq, self.m2cq, self.hq, self.Tcq, self.dTq = m1q, m2q, m1c, m2c, hq, Tc, dT
        self.m1c, self.m2c, self.h, self.Tc, self.rT = m1c / Q30, m2c / Q30, hq / Q30, Tc / Q30, dT / Q30
        self.T = N.torus3(GRID)
        self.ly = M.Lay(3, 6, SC, S)
        self.pins = self.parameters(self.ly)
        T1 = Tc + dT
        th = int(round((T1 * 2 ** 60) ** (1.0 / 3.0)))      # the cube root of T1 2^60, rounded up
        while th ** 3 < T1 * 2 ** 60:
            th += 1
        while (th - 1) ** 3 >= T1 * 2 ** 60:
            th -= 1
        A = (th * 2 ** 30) ** 3
        self.thq, self.kl = th, (2 ** 10 * (A + (th ** 2 + 2 ** 60) ** 3)) // A
        self.Mq = T1
        self.r15 = math.isqrt(T1 ** 3 << 30) + 1
        assert T1 ** 3 * 2 ** 30 <= self.r15 ** 2

    def parameters(self, ly):
        """m1, m2, m3, T as models"""
        c = lambda a: (M.big(a), M.big(0), abs(a), 0)
        t = lambda i, a: (M.big(a) * (1 << (ly.s * ly.D ** i)), M.big(0), abs(a), 0)
        Q = 1 << (ly.SC - 30)
        return [M.add(c(self.m1cq * Q), t(0, self.hq * Q)), M.add(c(self.m2cq * Q), t(1, self.hq * Q)),
                M.add(M.add(c((Q30 - self.m1cq - self.m2cq) * Q), t(0, -(self.hq * Q))), t(1, -(self.hq * Q))), M.add(c(self.Tcq * Q), t(2, self.dTq * Q))]

    def values(self, sm, sT, T=None, mc=None, Tcen=None):
        """the four parameters on the torus, masses blown up by sm, T by sT"""
        t0, t1, t2 = self.T if T is None else T
        m1c, m2c = (self.m1c, self.m2c) if mc is None else mc
        Tc = self.Tc if Tcen is None else Tcen
        v = [np.asarray(w, dtype=complex) for w in (m1c + self.h * sm * t0, m2c + self.h * sm * t1, Tc + self.rT * sT * t2)]
        shp = np.broadcast(*v).shape
        m1, m2, T = [np.broadcast_to(w, shp) for w in v]
        return [m1, m2, 1 - m1 - m2, T]


# ---------------------------------------------------------------- following a solution into the cell
def step(z, pvf, s0, s1, depth):
    z1, err = N.newton(EQ, z, pvf(s1), iters=4)
    move = max(float(np.max(np.abs(u - v) / (np.abs(v) + 0.5))) for u, v in zip(z1, z))
    if np.all(np.isfinite(err)) and err <= 1e-7 and move < 0.2:
        return z1
    if depth <= 0:
        raise SystemExit('a solution is lost on the way')
    sm = 0.5 * (s0 + s1)
    return step(step(z, pvf, s0, sm, depth - 1), pvf, sm, s1, depth - 1)


def follow(c, z7):
    """from T = 0 at the masses of the start point to T of the cell, to the masses of the cell, over the masses of the torus, over T of the torus"""
    z = [np.full(1, v, dtype=complex) for v in z7]
    mb = (c.m1q / Q30, c.m2q / Q30)
    one = np.ones(1, dtype=complex)
    P1 = (one * 0, one * 0, one * 0)
    n = max(8, int(math.ceil(c.Tc / 0.003)))
    for k in range(1, n + 1):
        z = step(z, lambda s: c.values(0.0, 0.0, T=P1, mc=mb, Tcen=s * c.Tc), (k - 1) / n, k / n, 7)
    if mb != (c.m1c, c.m2c):
        for k in range(1, 9):
            z = step(z, lambda s: c.values(0.0, 0.0, T=P1, mc=(mb[0] + s * (c.m1c - mb[0]), mb[1] + s * (c.m2c - mb[1]))), (k - 1) / 8, k / 8, 7)
    T2 = tuple(t[::GRID] for t in c.T)
    z = [np.repeat(v, GRID * GRID) for v in z]
    grid = np.linspace(0, 1, 21)
    for s0, s1 in zip(grid[:-1], grid[1:]):
        z = step(z, lambda s: c.values(s, 0.0, T=T2), s0, s1, 7)
    z = [np.repeat(v, GRID) for v in z]
    for k in range(1, 51):
        z = step(z, lambda s: c.values(1.0, s), (k - 1) / 50, k / 50, 7)
    z, err = N.newton(EQ, z, c.values(1.0, 1.0), iters=2)
    if not (np.all(np.isfinite(err)) and err < 1e-9):
        raise SystemExit('a solution does not settle')
    return z


# ---------------------------------------------------------------- the tube
def polynomials(c, z):
    """the middle of the tube (degree 6) and the inverse of the derivatives along it (degree 1), rounded to whole numbers"""
    cos = [N.taylor3(v, GRID, 6) for v in z]
    cen = [N.packed(c.ly, co) for co in cos]
    T0, T1, T2 = c.T
    Jv = EQ.Jnum([N.value3(co, T0, T1, T2) for co in cos], c.values(1.0, 1.0))
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(NU)], -1) for i in range(NU)], -2)
    Yv = np.linalg.inv(Jm)
    Y = [[N.packed(c.ly, N.taylor3(Yv[..., i, j], GRID, 1)) for j in range(NU)] for i in range(NU)]
    return cos[0], cen, Y


def size_at_middle(ly, cen, Y, pins):
    """bounds of |Y F| at the middle of the tube"""
    res, ok = M.run(ly, EQ.Fprog, cen, pins)
    F = [res[k] for k in EQ.Fo]
    out = []
    for row in Y:
        acc = M.cst(0, 0)
        for m, f in zip(row, F):
            t, o = M.mul(ly, m, f)
            ok = ok and o
            acc = M.add(acc, t)
        acc, o = M.norm(ly, acc)
        ok = ok and o
        out.append(acc[2] + acc[3])
    return out, ok


def contraction(ly, cen, Y, pins, rad):
    """bounds of |1 - Y J| on the tube"""
    res, ok = M.run(ly, EQ.Jprog, [M.widen(m, r) for m, r in zip(cen, rad)], pins)
    Jt = [[res[k] for k in row] for row in EQ.Jo]
    B = []
    for i in range(NU):
        row = []
        for j in range(NU):
            acc = M.cst(ONE, 0) if i == j else M.cst(0, 0)
            for k in range(NU):
                t, o = M.mul(ly, Y[i][k], Jt[k][j])
                ok = ok and o
                acc = M.sub(acc, t)
            acc, o = M.norm(ly, acc)
            ok = ok and o
            row.append(acc[2] + acc[3])
        B.append(row)
    return B, ok


def radii_plain(c, cen, Y):
    rho, okF = size_at_middle(c.ly, cen, Y, c.pins)

    def check(rad):
        B, ok = contraction(c.ly, cen, Y, c.pins, rad)
        return B, okF and ok and all(rho[i] * ONE + sum(B[i][j] * rad[j] for j in range(NU)) < rad[i] * ONE for i in range(NU))
    rad = [1 << (SC - 40)] * NU
    for _ in range(12):
        B, ok = check(rad)
        if ok:
            rad = [4 * r for r in rad]
            assert check(rad)[1], 'the wider tube does not pass'
            return rad
        rad = [max(1, (rho[i] + sum(B[i][j] * rad[j] for j in range(NU)) // ONE) * 27 // 20 + 1) for i in range(NU)]
        assert max(rad) <= 64 * ONE
    raise SystemExit('no radii')


def radii_sharp(c, cenP, YP, cen, Y, lh, pinsh):
    up = lambda p: M.data(lh, lh.pack(c.ly.unpack(p[0])), lh.pack(c.ly.unpack(p[1])))[0]
    rho, ok = size_at_middle(lh, [up(p) for p in cenP], [[up(p) for p in row] for row in YP], pinsh)
    assert ok
    rho = [v + v // 100 + 16 for v in rho]
    rad, last = [r * 27 // 20 + 64 for r in rho], None
    for _ in range(9):
        B, _ok = contraction(c.ly, cen, Y, c.pins, rad)
        tot = [rho[i] + sum(B[i][k] * rad[k] for k in range(NU)) // ONE for i in range(NU)]
        tot = [t + t // 100 + 8 for t in tot]
        if all(a < b for a, b in zip(tot, rad)):
            return rad
        gr = max(t / r for t, r in zip(tot, rad))
        assert not (max(tot) > ONE // 2 or gr > 60 or (last is not None and gr > 1.3 and gr > 0.98 * last)), 'no radii'
        last = gr
        rad = [t * 27 // 20 + 1 for t in tot]
    raise SystemExit('no radii')


def factor(c, z):
    """a polynomial of degree 3 close to 1 / L0'"""
    m1, m2, m3, T = c.values(1.0, 1.0)
    u2, u3, xi, et, k12, k13 = z[:6]
    a, b = u2 * u2, u3 * u3
    x = -u2 * (1 + T * xi)
    y = -u3 * (1 + T * et)
    L0 = b * m2 * x * (a * a - x * x) * k12 ** 3 + a * m3 * y * (b * b - y * y) * k13 ** 3
    return N.packed(c.ly, N.taylor3(1.0 / L0, GRID, 3))


# ---------------------------------------------------------------- the text
def short(ly, X):
    """the short form of a packed polynomial: one sign and one common bit length for the coefficients, common zeros at the end taken out; order of the
    coefficients: total degree, then the exponents of the third and of the second parameter"""
    co = ly.unpack(X)
    assert ly.pack(co) == X
    C = [co[a] for a in sorted(ly.K, key=lambda a: (sum(a), a[2], a[1]))]
    nz = [k for k, d in enumerate(C) if d]
    if not nz:
        return 0
    m = nz[-1] + 1
    e = min((abs(C[k]) & -abs(C[k])).bit_length() - 1 for k in nz)
    g = [abs(d) >> e for d in C[:m]]
    w = max(v.bit_length() for v in g) + 1
    assert e < 256 and w < 256 and m < 1024
    n = e | (w << 8) | (m << 16)
    for k in range(m):
        n |= ((g[k] << 1) | (1 if C[k] < 0 else 0)) << (26 + k * w)
    return n


def ilit(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)


def nlit(v):
    assert v >= 0
    return '(nat_lit %d)' % v


def text(tag, form, box, root, labels, lead, c):
    """tag: end of the module name; form: plain, sharp or factor; box, root, labels: names that the text repeats; lead: first digits of (u2, u3) at T = 0"""
    mp.mp.dps = 40
    m1b, m2b = mp.mpf(c.m1q) / Q30, mp.mpf(c.m2q) / Q30
    u2, u3 = start.lead(m1b, m2b, mp.mpc(*lead[0]), mp.mpc(*lead[1]))
    ly, T1 = c.ly, c.Mq
    w0 = 2j * float(m1b)
    sw0 = complex(mp.sqrt(mp.mpc(w0)))
    f1, f2 = c.m1q / Q30, c.m2q / Q30
    f3 = 1 - f1 - f2
    a0 = -complex(u2)
    b0 = -(f1 * (0.0 + 1j) + f2 * (0.0 - 1j) * a0) / (f3 * (0.0 - 1j))
    if form != 'plain':
        lh = M.Lay(3, 10, SC, S)
        pinsh = c.parameters(lh)
    X, tubes, discs, rough = [], [], [], None
    need = 0
    for z in start.twelve(m1b, m2b, u2, u3):
        ly.memo.clear()
        if form != 'plain':
            lh.memo.clear()
        zc = [complex(v) for v in z]
        z0 = [np.array([v], dtype=complex) for v in [a0, b0, w0 * zc[2], w0 * zc[3], zc[4] / sw0, zc[5] / sw0, zc[6] / sw0]]
        zz, err = N.newton(EQ, z0, [np.array([v], dtype=complex) for v in (f1, f2, f3, 0.0)], iters=8)
        assert np.isfinite(err) and err < 1e-10, 'start'
        zt = follow(c, [complex(v[0]) for v in zz])
        co, cenP, YP = polynomials(c, zt)
        cen = [M.data(ly, *p)[0] for p in cenP]
        Y = [[M.data(ly, *p)[0] for p in row] for row in YP]
        rad = radii_plain(c, cen, Y) if form == 'plain' else radii_sharp(c, cenP, YP, cen, Y, lh, pinsh)
        tube = [M.widen(m, r) for m, r in zip(cen, rad)]
        res, ok = M.run(ly, TEST, tube, c.pins)
        assert ok
        Nm, L0, Tn, Xn, Yn = [res[k] for k in TESTO]

        def passes(A, L):
            l = M.low(ly, L)
            return A[2] < ly.HALF and l > 0 and M.low_ok(ly, L, l) and M.high(ly, A) * c.r15 * 1024 < c.kl * l * 2 ** 60, l
        ok, lL = passes(Nm, L0)
        g = None
        if form == 'factor':                    # the factor is 1 where the test passes without one
            for g in ([(M.big(ONE), M.big(0))] if ok else []) + [None]:
                g = g or factor(c, zt)
                G = M.data(ly, *g)[0]
                (A, o1), (L, o2) = M.mul(ly, Nm, G), M.mul(ly, L0, G)
                ok, lL = passes(A, L)
                if ok and o1 and o2:
                    break
        assert ok, 'the last test does not pass'
        lX, lY = M.low(ly, Xn), M.low(ly, Yn)
        assert lX > 0 and lY > 0 and M.low_ok(ly, Xn, lX) and M.low_ok(ly, Yn, lY)
        dd = []
        for k, V in ((0, Xn), (1, Yn)):
            m = (M.mid(ly, V[0]), M.mid(ly, V[1]))
            dd.append((k, m, M.high(ly, M.sub(V, M.cst(*m))) + 1))
        discs.append(dd)
        if rough is None:                       # an affine disc for u2, from the first tube
            Q = Q30
            r2 = lambda v, q: (round(v.real * q), round(v.imag * q))
            u = r2(co[(0, 0, 0)], Q)
            g1, g2, gT = [(round(v.real * 2 ** 60 / h), round(v.imag * 2 ** 60 / h)) for v, h in ((co[(1, 0, 0)], c.hq), (co[(0, 1, 0)], c.hq), (co[(0, 0, 1)], c.dTq))]
            t = lambda i, v, h: (M.big(v[0] * h) * (1 << (ly.s * ly.D ** i)), M.big(v[1] * h) * (1 << (ly.s * ly.D ** i)), abs(v[0] * h) + abs(v[1] * h), 0)
            disc = M.add(M.add(M.add(M.cst(u[0] * Q, u[1] * Q), t(0, g1, c.hq)), t(1, g2, c.hq)), t(2, gT, c.dTq))
            rough = [v for p in (u, g1, g2, gT) for v in p]
        need = max(need, -(-(M.high(ly, M.sub(cen[0], disc)) + rad[0]) // Q30) + 1)
        tubes.append(tube)
        X.append((cenP, YP, rad, lL, lX, lY, g))
    n = len(X)
    # a coordinate in which two tubes lie apart; mirror: k12, k13, k23 with the other sign
    S2 = []

    def apart(i, j, mirror):
        best, at = 0, None
        for k in range(NU):
            l = M.low(ly, (M.add if (mirror and k >= 4) else M.sub)(tubes[i][k], tubes[j][k]))
            if l > best:
                best, at = l, k
        assert at is not None, 'two tubes meet'
        S2.append('⟨%d, %d, %d, %s, %s⟩' % (i, j, at, 'true' if mirror else 'false', nlit(best)))
    for j in range(n):
        for i in range(j):
            apart(i, j, False)
            apart(i, j, True)
    for i in range(n):
        apart(i, i, True)
    ns = 'MmInt1.E.D_' + tag
    LAY = 'PTMF3Leaf.LAY6'
    kit, T, V, s = {'plain': ('EndBlkV1M', 'EndT', '', ''), 'sharp': ('EndBlkSV1', 'EndTS', 'S', 'S'), 'factor': ('EndBlkSGV1', 'EndTSG', 'SG', 'SG')}[form]
    L = ['import MmInt1.' + kit, '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
         '/-! # END block data, cell constants: box %s root %s, m1c %d m2c %d hq %d Tc %d dT %d (mmInt1 py/mmi_endtile_v6.py --lean, PTM.Pack form) -/' % (
             box, root, c.m1cq, c.m2cq, c.hq, c.Tcq, c.dTq), '',
         'namespace ' + ns, '', 'open PTM MmGroup1 MmGroup1.S3 MmInt1.E', '',
         'noncomputable def B : D3PTM.NP2.NPBox := ⟨%s, %s, %s, %s, %s, 0, 0, 0, [], [], [], [], [], [], []⟩' % (LAY, LAY, nlit(c.m1cq), nlit(c.m2cq), nlit(c.hq)),
         'noncomputable def t : TileB := ⟨B, %s, %s, ⟨%s, %s⟩, %s, %s, 0, 0, []⟩' % (
             ilit(c.Tcq), ilit(c.dTq), ', '.join(ilit(v) for v in rough), nlit(need), nlit(c.thq), nlit(c.kl)),
         'def r15 : ℕ := ' + nlit(c.r15), 'def Mq : ℕ := ' + nlit(T1), '/-- the pins of the cell -/',
         'noncomputable def pins : List CM := pinsE %s (B.m1c : ℤ) (B.m2c : ℤ) (B.hq : ℤ) t.Tc t.dT' % LAY]
    if s:
        L += ['/-- the pins of the cell in the residual layout (degree 10) -/',
              'noncomputable def pinsH : List CM := pinsE MmDisc1.PD.LAYh (B.m1c : ℤ) (B.m2c : ℤ) (B.hq : ℤ) t.Tc t.dT']
    many = lambda v: '[%s]' % ', '.join(v)
    for i, (cenP, YP, rad, lL, lX, lY, g) in enumerate(X):
        cn = [short(ly, v) for p in cenP for v in p]
        yn = [short(ly, v) for row in YP for p in row for v in p]
        r = many(nlit(v) for v in rad)
        ends = '%s, %s, %s' % (nlit(lL), nlit(lX), nlit(lY))
        cn, yn = many(nlit(v) for v in cn), many(nlit(v) for v in yn)
        L += ['', '/-- class %d (label %d) -/' % (i, labels[i])]
        if form == 'plain':
            L.append('noncomputable def x%d : EndT := ⟨Pack.pairs %s.s PTMF3Leaf.POS6 7 %s,\n  %s,\n  Pack.rows %s.s PTMF3Leaf.POS6 7 7 %s,\n  %s⟩' % (i, LAY, cn, r, LAY, yn, ends))
        else:
            tail = ',\n  ' + many(nlit(short(ly, v)) for v in g) if form == 'factor' else ''
            L.append('noncomputable def x%d : %s := ⟨%s,\n  %s,\n  %s,\n  %s%s⟩' % (i, T, cn, yn, r, ends, tail))
        L.append('noncomputable def mv%d : List MDisc := %s' % (i, many(
            '⟨%d, (%s, %s), (0, 0), (0, 0), (0, 0), 0, 0, 0, %s⟩' % (k, ilit(m[0]), ilit(m[1]), nlit(q)) for k, m, q in discs[i])))
        two = ' MmDisc1.PD.LAYh pins pinsH' if s else ' pins'
        L.append('theorem x%d_ok : classOK%s %s%s t.kl r15 t.r (B.hq : ℤ) t.dT x%d mv%d = true := by decide +kernel' % (i, V, LAY, two, i, i))
    L += ['', '/-- the cell: tubes, discs, separation entries -/',
          'noncomputable def C : EndC%s := ⟨t, %s,\n  %s,\n  [%s],\n  Mq, r15⟩' % (s, many('x%d' % i for i in range(n)), many('mv%d' % i for i in range(n)), ',\n  '.join(S2)), '',
          'theorem sep_ok : sepOK %s %s C.S = true := by decide +kernel' % (LAY, '(C.xs.map %s.toT)' % T if s else 'C.xs'), '',
          'theorem C_ok : C.ok = true := by',
          '  refine EndC%s.ok_of (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) ?_ sep_ok' % s,
          '  intro i hi', "  have hi' : i < %d := hi" % n, '  interval_cases i']
    L += ['  · exact x%d_ok' % i for i in range(n)]
    L += ['', '/-- the END block of the cell -/', 'noncomputable def E : Blk := ofE C' + ('.toC' if s else ''), '', 'theorem E_ok : E.OK := ofE%s_ok C_ok' % s, '',
          'end ' + ns, '', '#print axioms %s.E_ok' % ns]
    return '\n'.join(L) + '\n'
