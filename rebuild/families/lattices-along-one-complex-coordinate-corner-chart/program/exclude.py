"""exclude.py: over the core of a cell (|e - t0| <= 3/4 h) there is at most one point with given m2 and m3, or a pair around a fold.

M3(a, b) is the polynomial of m3 in a cell, a = (m2 - s0) / hs, b = (e - t0) / rt.  The core disc is cut into squares, and the range of a into equal pieces where one is
not enough.  For each square one of these is shown, in exact fractions as the kernel does it:
    mono   the derivative of M3 by b stays away from zero by more than its variation and the radius allow: M3 takes no value twice there;
    imag   the imaginary part of M3 stays away from zero: no real m3;
    fold   the square lies in a rectangle around a real zero of the derivative, and there the second derivative stays away from zero.
choose4 (chart 31) and choose5 (charts 2 and 3) try the ways one after the other, the cheap ones first:
    base   one test for the whole disc;   grid   n x n squares;   sgrid, sgrid2   the same with m pieces of the range of a, sgrid2 with imag beside mono;
    sqtree a quadtree of squares for each piece of the range of a (choose5 only).
The results are the terms of type KillCert4 or KillCert5 in the file K of a lattice, printed by text4 and text5."""
import math
from fractions import Fraction as Fr

SC = 1152921504606846976


def cabs(x):
    return abs(x[0]) + abs(x[1])


def uadd(p, q):
    if not p:
        return list(q)
    if not q:
        return list(p)
    return [(p[0][0] + q[0][0], p[0][1] + q[0][1])] + uadd(p[1:], q[1:])


def uder(r):
    if not r:
        return []
    rest = list(r[1:])
    return uadd(rest, [(0, 0)] + uder(rest))


def bder(p):
    return [uder(r) for r in p]


def chead(p):
    row = p[0] if p else []
    return row[0] if row else (0, 0)


def zhead(p):
    if not p:
        return []
    if not p[0]:
        return [[]] + [list(r) for r in p[1:]]
    return [[(0, 0)] + list(p[0][1:])] + [list(r) for r in p[1:]]


def umajR(rho, r):
    acc = Fr(0)
    for a in reversed(r):
        acc = Fr(cabs(a)) + rho * acc
    return acc


def bmajR(rho, p):
    return sum((umajR(rho, r) for r in p), Fr(0))


def kq(d, j):
    Kc = d['Kc']
    return Fr(Kc[j] if j < len(Kc) else 0, SC)


def C5(d):
    C = d['C']
    return C[5] if len(C) > 5 else []


def mono_data(d, rc, rho1):
    """first derivative against its variation, for the whole core"""
    rc, rho1 = (Fr(rc), Fr(rho1))
    p1 = bder(C5(d))
    c = chead(p1)
    rtq = Fr(d['rt'], SC)
    M = bmajR(rc / rtq, zhead(p1)) / SC
    T = rtq * kq(d, 5) * Fr(99, 70) * Fr(d['rs']) / rho1
    ok = 0 < rho1 and 0 <= rc and (rc + rho1 < rtq) and (0 < d['rt']) and (0 <= T) and ((M + T) ** 2 * SC ** 2 < c[0] ** 2 + c[1] ** 2)
    den = float(M + T) * SC
    margin = math.hypot(c[0], c[1]) / den if den > 0 else float('inf')
    return (ok, margin)


def fold_data(d, rc, rho1):
    """second derivative against its variation, for the whole core"""
    rc, rho1 = (Fr(rc), Fr(rho1))
    p2 = bder(bder(C5(d)))
    c = chead(p2)
    rtq = Fr(d['rt'], SC)
    if not (0 < rho1 and 0 <= rc and (rc + rho1 < rtq) and (0 < d['rt'])):
        return (False, 0.0)
    M2 = bmajR(rc / rtq, zhead(p2)) / SC / rtq ** 2
    E2 = kq(d, 5) * Fr(99, 70) * Fr(d['rs']) / rho1 / ((rtq - rho1 - rc) / 2)
    ok = 0 <= E2 and (M2 + E2) ** 2 * (SC * rtq ** 2) ** 2 < c[0] ** 2 + c[1] ** 2
    den = float(M2 + E2) * SC * float(rtq) ** 2
    margin = math.hypot(c[0], c[1]) / den if den > 0 else float('inf')
    return (ok, margin)


def monoOK(d, rc, rho1):
    return mono_data(d, rc, rho1)[0]


def foldOK(d, rc, rho1):
    return fold_data(d, rc, rho1)[0]


def symOK(d):
    """all numbers of the cell are real"""
    if d['t0'][1] != 0:
        return False
    for i in range(6):
        p = d['C'][i] if i < len(d['C']) else []
        for r in p:
            for c in r:
                if c[1] != 0:
                    return False
    return True


def choose(d, rc):
    """one test for the whole core"""
    rc = Fr(rc)
    rtq = Fr(d['rt'], SC)
    if rc >= rtq:
        return None
    r1 = (rtq - rc) * Fr(63, 64)
    if monoOK(d, rc, r1):
        return ('mono', r1)
    r2 = (rtq - rc) / 2
    if symOK(d) and foldOK(d, rc, r2):
        return ('fold', r2)
    return None


def fr_lit(x):
    """a fraction as a Lean term"""
    x = Fr(x)
    if x.numerator >= 0:
        return '(%d / %d : ℚ)' % (x.numerator, x.denominator)
    return '((%d) / %d : ℚ)' % (x.numerator, x.denominator)


Z = (Fr(0), Fr(0))


def qadd1(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qmul1(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qabs1(a):
    return abs(a[0]) + abs(a[1])


def qaddL(p, q):
    if not p:
        return list(q)
    if not q:
        return list(p)
    return [qadd1(p[0], q[0])] + qaddL(p[1:], q[1:])


def qsmulL(c, p):
    return [qmul1(c, a) for a in p]


def ushiftQ(c, r):
    if not r:
        return []
    q = ushiftQ(c, r[1:])
    return qaddL([r[0]], qaddL(qsmulL(c, q), [Z] + q))


def bshiftQ(c, p):
    """the polynomial around another middle in b"""
    return [ushiftQ(c, r) for r in p]


def bpq(p):
    return [[(Fr(x[0], SC), Fr(x[1], SC)) for x in r] for r in p]


def umajQ(rho, r):
    acc = Fr(0)
    for a in reversed(r):
        acc = qabs1(a) + rho * acc
    return acc


def bmajQ(rho, p):
    return sum((umajQ(rho, r) for r in p), Fr(0))


def qchead(p):
    row = p[0] if p else []
    return row[0] if row else Z


def qzhead(p):
    if not p:
        return []
    if not p[0]:
        return [[]] + [list(r) for r in p[1:]]
    return [[Z] + list(p[0][1:])] + [list(r) for r in p[1:]]


def gcen(rho, n, a):
    return -rho + (Fr(a) + Fr(1, 2)) * (2 * rho / n)


def cellSkip(rho, n, a, b):
    """the square lies outside the core"""
    dx = max(abs(gcen(rho, n, a)) - rho / n, Fr(0))
    dy = max(abs(gcen(rho, n, b)) - rho / n, Fr(0))
    return rho ** 2 < dx ** 2 + dy ** 2


def cellMono_data(d, rho1, rho, n, a, b, p1q=None):
    """mono for one square of the grid"""
    if p1q is None:
        p1q = bpq(bder(C5(d)))
    q = bshiftQ((gcen(rho, n, a), gcen(rho, n, b)), p1q)
    T = Fr(d['rt'], SC) * kq(d, 5) * Fr(99, 70) * Fr(d['rs']) / rho1
    A = bmajQ(Fr(99, 70) * (rho / n), qzhead(q)) + T
    c = qchead(q)
    ok = 0 <= A and A ** 2 < c[0] ** 2 + c[1] ** 2
    return (ok, math.hypot(float(c[0]), float(c[1])) / float(A) if A > 0 else float('inf'))


def cellIn(rho, n, a, b, fr):
    fx, wx, wy = (fr[0], fr[1], fr[2])
    return abs(gcen(rho, n, a) - fx) + rho / n <= wx and abs(gcen(rho, n, b)) + rho / n <= wy


def foldRect_data(d, fr, p2q=None):
    """fold for one rectangle"""
    fx, wx, wy, rR, wR, r1, r2 = fr
    rtq = Fr(d['rt'], SC)
    if p2q is None:
        p2q = bpq(bder(bder(C5(d))))
    q2 = bshiftQ((fx, Fr(0)), p2q)
    if not (0 < r1 and 0 < r2):
        return (False, 0.0)
    B = bmajQ(wR, qzhead(q2)) / rtq ** 2 + kq(d, 5) * Fr(99, 70) * Fr(d['rs']) / r1 / r2
    c = qchead(q2)
    ok = 0 < r1 and 0 < r2 and (0 <= wR) and (wx ** 2 + wy ** 2 <= wR ** 2) and (0 <= rR) and ((abs(fx) + wx) ** 2 + wy ** 2 <= rR ** 2) and (rR * rtq + r1 + r2 < rtq) and (0 <= B) and (B ** 2 * rtq ** 4 < c[0] ** 2 + c[1] ** 2)
    margin = math.hypot(float(c[0]), float(c[1])) / (float(B) * float(rtq) ** 2) if B > 0 else float('inf')
    return (ok, margin)


def gridOK(d, rc, rho1, n, frs):
    """every square is outside, mono or inside a rectangle"""
    rtq = Fr(d['rt'], SC)
    if not (0 < rho1 and 0 < rc and (rc + rho1 < rtq) and (0 < d['rt']) and (0 < n)):
        return False
    rho = rc / rtq
    p1q = bpq(bder(C5(d)))
    for a in range(n):
        for b in range(n):
            if cellSkip(rho, n, a, b):
                continue
            if cellMono_data(d, rho1, rho, n, a, b, p1q)[0]:
                continue
            if any((cellIn(rho, n, a, b, fr) for fr in frs)):
                continue
            return False
    p2q = bpq(bder(bder(C5(d))))
    if not all((foldRect_data(d, fr, p2q)[0] for fr in frs)):
        return False
    return not frs or symOK(d)


def killOK2(d, cert):
    kind, data = cert
    if kind == 'base':
        k, rc, rho1 = data
        return monoOK(d, rc, rho1) if k == 'mono' else foldOK(d, rc, rho1) and symOK(d)
    rc, rho1, n, frs = data
    return gridOK(d, rc, rho1, n, frs)


def sqrt_up(x, den=2 ** 24):
    """a fraction above the square root"""
    u = Fr(math.ceil(math.sqrt(float(x)) * den) + 1, den)
    while u * u < x:
        u += Fr(1, den)
    return u


def fold_rect_for(d, rho, n, cells):
    """a rectangle around the squares that are not mono"""
    xs = [gcen(rho, n, a) for a, b in cells]
    ys = [abs(gcen(rho, n, b)) for a, b in cells]
    h = rho / n
    fx = (min(xs) + max(xs)) / 2
    wx = (max(xs) - min(xs)) / 2 + h
    wy = max(ys) + h
    rR = sqrt_up((abs(fx) + wx) ** 2 + wy ** 2)
    wR = sqrt_up(wx ** 2 + wy ** 2)
    rtq = Fr(d['rt'], SC)
    room = rtq - rR * rtq
    if room <= 0:
        return None
    r = room * Fr(63, 128)
    return (fx, wx, wy, rR, wR, r, r)


def kill_choose2(d, rc, ns_try=(2, 4, 6, 8, 12)):
    """base, then grid"""
    rc = Fr(rc)
    ch = choose(d, rc)
    if ch is not None:
        return ('base', (ch[0], rc, ch[1]))
    rtq = Fr(d['rt'], SC)
    if not 0 < rc < rtq:
        return None
    rho1 = (rtq - rc) * Fr(63, 64)
    rho = rc / rtq
    p1q = bpq(bder(C5(d)))
    for n in ns_try:
        fails = []
        for a in range(n):
            for b in range(n):
                if cellSkip(rho, n, a, b):
                    continue
                if not cellMono_data(d, rho1, rho, n, a, b, p1q)[0]:
                    fails.append((a, b))
        if not fails:
            cert = ('grid', (rc, rho1, n, []))
            if killOK2(d, cert):
                return cert
            continue
        if not symOK(d):
            continue
        fr = fold_rect_for(d, rho, n, fails)
        if fr is None:
            continue
        cert = ('grid', (rc, rho1, n, [fr]))
        if killOK2(d, cert):
            return cert
    return None


def kc2_lit(cert):
    kind, data = cert
    if kind == 'base':
        k, rc, rho1 = data
        return 'E1ESC.Kill.KillCert2.base (E1ESC.Kill.KillCert.%s %s %s)' % (k, fr_lit(rc), fr_lit(rho1))
    rc, rho1, n, frs = data
    frl = '[' + ', '.join(('⟨%s⟩' % ', '.join((fr_lit(v) for v in fr)) for fr in frs)) + ']'
    return 'E1ESC.Kill.KillCert2.grid %s %s %d %s' % (fr_lit(rc), fr_lit(rho1), n, frl)


SGRID_TRIES = ((2, 2), (4, 1), (2, 4), (4, 2), (8, 1), (4, 4), (8, 2), (8, 4), (4, 6), (8, 6), (8, 8))


def baddL(p, q):
    if not p:
        return [list(r) for r in q]
    if not q:
        return [list(r) for r in p]
    return [qaddL(p[0], q[0])] + baddL(p[1:], q[1:])


def bsmulL(c, p):
    return [qsmulL(c, r) for r in p]


def sshiftQ(c, p):
    """the polynomial around another middle in a"""
    if not p:
        return []
    q = sshiftQ(c, p[1:])
    return baddL([list(p[0])], baddL(bsmulL(c, q), [[]] + q))


def sscaleQ(r, p):
    """the polynomial with a / m in place of a"""
    if not p:
        return []
    return [list(p[0])] + bsmulL((Fr(r), Fr(0)), sscaleQ(r, p[1:]))


def scellPoly_from_tau(q0, m, i):
    return sscaleQ(Fr(1, m), sshiftQ((gcen(Fr(1), m, i), Fr(0)), q0))


def scellMono_data(d, rho1, rho, m, n, i, a, b, q0=None, p1q=None):
    """mono for one square and one piece of the range of a"""
    if q0 is None:
        if p1q is None:
            p1q = bpq(bder(C5(d)))
        q0 = bshiftQ((gcen(rho, n, a), gcen(rho, n, b)), p1q)
    q = scellPoly_from_tau(q0, m, i)
    T = Fr(d['rt'], SC) * kq(d, 5) * Fr(99, 70) * Fr(d['rs']) / rho1
    A = bmajQ(Fr(99, 70) * (rho / n), qzhead(q)) + T
    c = qchead(q)
    ok = 0 <= A and A ** 2 < c[0] ** 2 + c[1] ** 2
    return (ok, math.hypot(float(c[0]), float(c[1])) / float(A) if A > 0 else float('inf'))


def sgridOK(d, rc, rho1, m, n, stop_at_fail=True):
    """every square is mono for every piece"""
    rc, rho1 = (Fr(rc), Fr(rho1))
    rtq = Fr(d['rt'], SC)
    if not (0 < rho1 and 0 < rc and (rc + rho1 < rtq) and (0 < d['rt']) and (0 < n) and (0 < m)):
        return False
    rho = rc / rtq
    p1q = bpq(bder(C5(d)))
    ok_all = True
    for a in range(n):
        for b in range(n):
            if cellSkip(rho, n, a, b):
                continue
            q0 = bshiftQ((gcen(rho, n, a), gcen(rho, n, b)), p1q)
            for i in range(m):
                if not scellMono_data(d, rho1, rho, m, n, i, a, b, q0=q0)[0]:
                    ok_all = False
                    if stop_at_fail:
                        return False
    return ok_all


def kill_choose3(d, rc, tries=SGRID_TRIES):
    """base, grid, then sgrid"""
    c2 = kill_choose2(d, rc)
    if c2 is not None:
        return ('v2', c2)
    rc = Fr(rc)
    rtq = Fr(d['rt'], SC)
    if not 0 < rc < rtq:
        return None
    rho1 = (rtq - rc) * Fr(63, 64)
    for m, n in tries:
        if sgridOK(d, rc, rho1, m, n):
            return ('sgrid', (rc, rho1, m, n))
    return None


def kc3_lit(cert):
    kind, data = cert
    if kind == 'v2':
        return 'E1ESC.Kill.KillCert3.v2 (%s)' % kc2_lit(data)
    rc, rho1, m, n = data
    return 'E1ESC.Kill.KillCert3.sgrid %s %s %d %d' % (fr_lit(rc), fr_lit(rho1), m, n)


SGRID2_TRIES = ((4, 2), (4, 4), (8, 2), (8, 4), (8, 6), (16, 4), (8, 8), (16, 6), (16, 8))


def head0(r):
    return r[0] if r else (Fr(0), Fr(0))


def imMajRest(w, p):
    acc = Fr(0)
    for r in p:
        acc += abs(head0(r)[1]) + w * umajQ(w, r[1:])
    return acc


def imMaj(w, p):
    """variation of the imaginary part for real a"""
    if not p:
        return Fr(0)
    return w * umajQ(w, p[0][1:]) + imMajRest(w, p[1:])


def scellImag_data(d, rho, m, n, i, a, b, q0=None, p0q=None):
    """imag for one square and one piece"""
    if q0 is None:
        if p0q is None:
            p0q = bpq(C5(d))
        q0 = bshiftQ((gcen(rho, n, a), gcen(rho, n, b)), p0q)
    q = scellPoly_from_tau(q0, m, i)
    w = Fr(99, 70) * (rho / n)
    lhs = imMaj(w, q) + kq(d, 5) * Fr(99, 70) * Fr(d['rs'])
    c = qchead(q)
    return (lhs < abs(c[1]), float(abs(c[1])) / float(lhs) if lhs > 0 else float('inf'))


def sgrid2OK(d, rc, rho1, m, n, stop_at_fail=True):
    """every square is mono or imag for every piece"""
    rc, rho1 = (Fr(rc), Fr(rho1))
    rtq = Fr(d['rt'], SC)
    if not (0 < rho1 and 0 < rc and (rc + rho1 < rtq) and (0 < d['rt']) and (0 < n) and (0 < m)):
        return False
    rho = rc / rtq
    p1q = bpq(bder(C5(d)))
    p0q = bpq(C5(d))
    ok_all = True
    for a in range(n):
        for b in range(n):
            if cellSkip(rho, n, a, b):
                continue
            c = (gcen(rho, n, a), gcen(rho, n, b))
            q1 = bshiftQ(c, p1q)
            q0 = None
            for i in range(m):
                if scellMono_data(d, rho1, rho, m, n, i, a, b, q0=q1)[0]:
                    continue
                if q0 is None:
                    q0 = bshiftQ(c, p0q)
                if scellImag_data(d, rho, m, n, i, a, b, q0=q0)[0]:
                    continue
                ok_all = False
                if stop_at_fail:
                    return False
    return ok_all


def kill_choose4(d, rc, tries=SGRID2_TRIES):
    """base, grid, sgrid, then sgrid2"""
    c3 = kill_choose3(d, rc)
    if c3 is not None:
        return ('v3', c3)
    rc = Fr(rc)
    rtq = Fr(d['rt'], SC)
    if not 0 < rc < rtq:
        return None
    rho1 = (rtq - rc) * Fr(63, 64)
    for m, n in tries:
        if sgrid2OK(d, rc, rho1, m, n):
            return ('sgrid2', (rc, rho1, m, n))
    return None


def kc4_lit(cert):
    kind, data = cert
    if kind == 'v3':
        return 'E1ESC.Kill.KillCert4.v3 (%s)' % kc3_lit(data)
    rc, rho1, m, n = data
    return 'E1ESC.Kill.KillCert4.sgrid2 %s %s %d %d' % (fr_lit(rc), fr_lit(rho1), m, n)


SQTREE_TRIES = ((16, 10), (32, 10), (32, 12))


def sqPoly(p, cx, cy, m, i):
    return sscaleQ(Fr(1, m), sshiftQ((gcen(Fr(1), m, i), Fr(0)), bshiftQ((Fr(cx), Fr(cy)), bpq(p))))


class PieceCtx:
    """the polynomial of m3 in a cell with its two derivatives and the radius"""

    def __init__(self, d):
        self.d = d
        self.C5 = C5(d)
        self.p1 = bder(self.C5)
        self.p2 = bder(self.p1)
        self.rtq = Fr(d['rt'], SC)
        self.k5 = kq(d, 5) * Fr(99, 70) * Fr(d['rs'])


def sqMonoOK(P, rho1, m, i, S):
    cx, cy, hw = S
    if hw < 0:
        return False
    q = sqPoly(P.p1, cx, cy, m, i)
    A = bmajQ(Fr(99, 70) * hw, qzhead(q)) + P.rtq * P.k5 / rho1
    c = qchead(q)
    return 0 <= A and A ** 2 < c[0] ** 2 + c[1] ** 2


def sqImagOK(P, m, i, S):
    cx, cy, hw = S
    if hw < 0:
        return False
    q = sqPoly(P.C5, cx, cy, m, i)
    return imMaj(Fr(99, 70) * hw, q) + P.k5 < abs(qchead(q)[1])


def sfoldRectOK(P, m, i, fr):
    fx, wx, wy, rR, wR, r1, r2 = fr
    rtq = P.rtq
    if not (0 < r1 and 0 < r2):
        return False
    q2 = sqPoly(P.p2, fx, 0, m, i)
    B = bmajQ(wR, qzhead(q2)) / rtq ** 2 + P.k5 / r1 / r2
    c = qchead(q2)
    return 0 <= wR and wx ** 2 + wy ** 2 <= wR ** 2 and (0 <= rR) and ((abs(fx) + wx) ** 2 + wy ** 2 <= rR ** 2) and (rR * rtq + r1 + r2 < rtq) and (0 <= B) and (B ** 2 * rtq ** 4 < c[0] ** 2 + c[1] ** 2)


def sqMiss(S, rho):
    """the square lies outside the core"""
    cx, cy, hw = S
    dx = max(Fr(0), abs(cx) - hw)
    dy = max(Fr(0), abs(cy) - hw)
    return 0 <= rho and rho ** 2 < dx ** 2 + dy ** 2


def inside(S, fr):
    """the square lies in the rectangle"""
    cx, cy, hw = S
    return abs(cx - fr[0]) + hw <= fr[1] and abs(cy) + hw <= fr[2]


def children(S):
    cx, cy, hw = S
    h2 = hw / 2
    return [(cx - h2, cy - h2, h2), (cx + h2, cy - h2, h2), (cx - h2, cy + h2, h2), (cx + h2, cy + h2, h2)]


def fev(P, s, t):
    acc = 0j
    for r in reversed(P):
        u = 0j
        for c in reversed(r):
            u = complex(c[0], c[1]) / SC + t * u
        acc = u + s * acc
    return acc


def real_crits(Pc, s, rho):
    """real zeros of the derivative, in floating point (only a proposal, the test is exact)"""
    out = []
    for k in range(61):
        x = -rho - 0.1 + (2 * rho + 0.2) * k / 60
        for it in range(80):
            f = fev(Pc.p1, s, complex(x, 0)).real
            g = fev(Pc.p2, s, complex(x, 0)).real
            if g == 0:
                break
            dx = f / g
            x -= dx
            if abs(dx) < 1e-15 or abs(x) > 3:
                break
        if abs(x) <= rho + 0.1 and abs(fev(Pc.p1, s, complex(x, 0))) < 1e-14 * max(1.0, abs(fev(Pc.p2, s, complex(x, 0)))) and all((abs(x - y) > 1e-09 for y in out)):
            out.append(x)
    return sorted(out)


def dy_floor(x, k=16):
    return Fr(math.floor(x * 2 ** k), 2 ** k)


def dy_ceil(x, k=16):
    return Fr(math.ceil(x * 2 ** k), 2 ** k)


def fold_rects_row(P, m, i, rho):
    """rectangles around the folds of one piece of the range of a"""
    if not symOK(P.d):
        return []
    s_lo, s_hi = (-1 + 2 * i / m, -1 + 2 * (i + 1) / m)
    a, b = (real_crits(P, s_lo, float(rho)), real_crits(P, s_hi, float(rho)))
    if len(a) != len(b):
        return []
    rects = []
    for x0, x1 in zip(a, b):
        lo, hi = (min(x0, x1), max(x0, x1))
        for dk in (6, 7, 8, 9, 10, 11, 12):
            delta = Fr(1, 2 ** dk)
            fx = dy_floor((lo + hi) / 2)
            wx = dy_ceil(max(abs(hi - float(fx)), abs(float(fx) - lo))) + delta
            wy = delta
            rR = sqrt_up((abs(fx) + wx) ** 2 + wy ** 2)
            wR = sqrt_up(wx ** 2 + wy ** 2)
            room = P.rtq - rR * P.rtq
            if room <= 0:
                continue
            r = room * Fr(63, 128)
            fr = (fx, wx, wy, rR, wR, r, r)
            if sfoldRectOK(P, m, i, fr):
                rects.append(fr)
                break
    return rects


def build_tree(P, rho1, rho, m, i, frs, S, depth, D, stats):
    """the quadtree of one piece, None if a square of the last level fails"""
    if sqMiss(S, rho):
        return ('leaf', 'skip')
    if sqMonoOK(P, rho1, m, i, S):
        return ('leaf', 'mono')
    if sqImagOK(P, m, i, S):
        return ('leaf', 'imag')
    for k, fr in enumerate(frs):
        if inside(S, fr):
            return ('leaf', ('fold', k))
    if depth >= D:
        stats['fail'] += 1
        return None
    kids = []
    for c in children(S):
        t = build_tree(P, rho1, rho, m, i, frs, c, depth + 1, D, stats)
        if t is None:
            return None
        kids.append(t)
    return ('node', kids)


def try_sqtree(d, rc, m, D):
    """quadtrees for m pieces"""
    P = PieceCtx(d)
    rc = Fr(rc)
    if not 0 < rc < P.rtq:
        return None
    rho1 = (P.rtq - rc) * Fr(63, 64)
    rho = rc / P.rtq
    rows = []
    for i in range(m):
        frs = fold_rects_row(P, m, i, rho)
        stats = {'fail': 0}
        T = build_tree(P, rho1, rho, m, i, frs, (Fr(0), Fr(0), rho), 0, D, stats)
        if T is None:
            return None
        rows.append((frs, T))
    return ('sqtree', (rc, rho1, m, rows))


def kill_choose5(d, rc, tries=SQTREE_TRIES):
    """the way of kill_choose4, then sqtree"""
    c4 = kill_choose4(d, rc)
    if c4 is not None:
        return ('v4', c4)
    for m, D in tries:
        c = try_sqtree(d, rc, m, D)
        if c is not None:
            return c
    return None


def tag_lit(tag):
    if tag in ('skip', 'mono', 'imag'):
        return 'LeafTag.%s' % tag
    return '(LeafTag.fold %d)' % tag[1]


def tree_lit(T):
    if T[0] == 'leaf':
        return '(QT.leaf %s)' % tag_lit(T[1])
    return '(QT.node %s)' % ' '.join((tree_lit(t) for t in T[1]))


def foldrect_lit(fr):
    return '⟨%s⟩' % ', '.join((fr_lit(v) for v in fr))


def rows_lit(rows):
    return '[%s]' % ',\n   '.join(('([%s], %s)' % (', '.join((foldrect_lit(fr) for fr in frs)), tree_lit(T)) for frs, T in rows))


def kc5_lit(cert, rows_name=None):
    kind, data = cert
    if kind == 'v4':
        return 'E1ESC.Kill.KillCert5.v4 (%s)' % kc4_lit(data)
    rc, rho1, m, rows = data
    return 'E1ESC.Kill.KillCert5.sqtree %s %s %d %s' % (fr_lit(rc), fr_lit(rho1), m, rows_name if rows_name else rows_lit(rows))
