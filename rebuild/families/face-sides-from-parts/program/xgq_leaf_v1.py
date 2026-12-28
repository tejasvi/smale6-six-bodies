"""one of the programs behind write_sides.py; README.md says what they do"""
import ast
import json
import math
import re
import sys
from fractions import Fraction as Fr

sys.dont_write_bytecode = True
D = 1 << 60

def nsq(a, b):
    return a * a + b * b

def log2(n):
    return n.bit_length() - 1 if n > 0 else 0

def nstep(n, x):
    return (x + (n // x if x else 0)) // 2 + 1

def root(n):
    return nstep(n, nstep(n, nstep(n, 1 << (log2(n) // 2 + 1))))

def up(a, b):
    n = nsq(a, b)
    r = root(n)
    return r if n <= r * r else abs(a) + abs(b)

def low(a, b):
    u = up(a, b)
    return nsq(a, b) // u if u else 0

def tsub(x, y):
    return x - y if x > y else 0

def idiv(x, y):
    return x // y if y else 0

def cR(a, b, c, d):
    return a * c - b * d

def cI(a, b, c, d):
    return a * d + b * c

class SB:
    def __init__(self, l, h):
        self.l, self.h = l, h

    def lo(self, k):
        return self.l ** k * D // 2 ** (30 * k)

    def hi(self, k):
        return self.h ** k * D // 2 ** (30 * k) + 1

PAIRS = {0: [(0, 0)], 1: [(0, 1), (1, 0)], 2: [(0, 2), (2, 0)], 3: [(0, 3), (3, 0)], 4: [(0, 4), (4, 0), (1, 1)],
         5: [(0, 5), (5, 0), (1, 2), (2, 1)], 6: [(0, 6), (6, 0), (1, 3), (3, 1)], 7: [(0, 7), (7, 0), (2, 2)],
         8: [(0, 8), (8, 0), (2, 3), (3, 2)], 9: [(0, 9), (9, 0), (3, 3)]}
QT = {4: (1, 1, 1), 5: (2, 1, 2), 6: (2, 1, 3), 7: (1, 2, 2), 8: (2, 2, 3), 9: (1, 3, 3)}
NOPS = [0]

class GQ:
    __slots__ = ('o', 'a', 'b', 'r')

    def __init__(self, o, a, b, r):
        self.o, self.a, self.b, self.r = o, list(a), list(b), r

    def linL(self):
        return sum(up(self.a[k], self.b[k]) for k in (1, 2, 3))

    def linQ(self):
        return sum(up(self.a[k], self.b[k]) for k in range(4, 10))

    def U(self):
        return up(self.a[0], self.b[0]) + self.linL() + self.linQ()

    def lean(self):
        f = [self.o]
        for k in range(10):
            f += [self.a[k], self.b[k]]
        f.append(self.r)
        return '⟨' + ', '.join(str(x) for x in f) + '⟩'

def cst(o, a, b, r):
    A = [0] * 10
    B = [0] * 10
    A[0], B[0] = a, b
    return GQ(o, A, B, r)

def gint(k):
    return cst(0, k * D, 0, 0)

def spow(o):
    return cst(o, D, 0, 0)

THIRD = cst(0, 384307168202282325, 0, 1)

def neg(g):
    return GQ(g.o, [-x for x in g.a], [-x for x in g.b], g.r)

def mul(g, h):
    NOPS[0] += 1
    a = [sum(cR(g.a[i], g.b[i], h.a[j], h.b[j]) for i, j in PAIRS[k]) // D for k in range(10)]
    b = [sum(cI(g.a[i], g.b[i], h.a[j], h.b[j]) for i, j in PAIRS[k]) // D for k in range(10)]
    gU, hU, gL, hL, gQ, hQ = g.U(), h.U(), g.linL(), h.linL(), g.linQ(), h.linQ()
    return GQ(g.o + h.o, a, b, (gU * h.r + hU * g.r + g.r * h.r + gL * hQ + gQ * hL + gQ * hQ) // D + 21)

def sq(g):
    return mul(g, g)

def cube(g):
    return mul(sq(g), g)

def addE(g, h):
    return GQ(g.o, [x + y for x, y in zip(g.a, h.a)], [x + y for x, y in zip(g.b, h.b)], g.r + h.r)

def drop(S, g, k):
    if k == 0:
        return g
    lo, hi = S.lo(k), S.hi(k)
    m = lo + hi
    return GQ(g.o - k, [x * m // (2 * D) for x in g.a], [x * m // (2 * D) for x in g.b], (2 * hi * g.r + tsub(hi, lo) * g.U()) // (2 * D) + 21)

def add(S, g, h):
    NOPS[0] += 1
    if g.o <= h.o:
        return addE(g, drop(S, h, h.o - g.o))
    return addE(h, drop(S, g, g.o - h.o))

def sub(S, g, h):
    return add(S, g, neg(h))

def ok(g):
    return g.linL() + g.linQ() + g.r < low(g.a[0], g.b[0])

def pp(a, b):
    return a * a - b * b

def qq(a, b):
    return -2 * a * b

def ivR(a, b, a0, b0):
    return -(D * D) * (a * pp(a0, b0) - b * qq(a0, b0))

def ivI(a, b, a0, b0):
    return -(D * D) * (a * qq(a0, b0) + b * pp(a0, b0))

def p3R(a, b):
    return a * a * a - 3 * a * b * b

def p3I(a, b):
    return b * b * b - 3 * a * a * b

def qNR(f, ai, bi, aj, bj, ak, bk, a0, b0):
    return (D * D) * (f * cR(cR(ai, bi, aj, bj), cI(ai, bi, aj, bj), p3R(a0, b0), p3I(a0, b0)) - nsq(a0, b0) * cR(ak, bk, pp(a0, b0), qq(a0, b0)))

def qNI(f, ai, bi, aj, bj, ak, bk, a0, b0):
    return (D * D) * (f * cI(cR(ai, bi, aj, bj), cI(ai, bi, aj, bj), p3R(a0, b0), p3I(a0, b0)) - nsq(a0, b0) * cI(ak, bk, pp(a0, b0), qq(a0, b0)))

def inv(g):
    NOPS[0] += 1
    a0, b0 = g.a[0], g.b[0]
    n = nsq(a0, b0)
    A = [0] * 10
    B = [0] * 10
    A[0], B[0] = idiv(a0 * D * D, n), idiv(-b0 * D * D, n)
    for k in (1, 2, 3):
        A[k] = idiv(ivR(g.a[k], g.b[k], a0, b0), n * n)
        B[k] = idiv(ivI(g.a[k], g.b[k], a0, b0), n * n)
    for k, (f, i, j) in QT.items():
        A[k] = idiv(qNR(f, g.a[i], g.b[i], g.a[j], g.b[j], g.a[k], g.b[k], a0, b0), n ** 3)
        B[k] = idiv(qNI(f, g.a[i], g.b[i], g.a[j], g.b[j], g.a[k], g.b[k], a0, b0), n ** 3)
    lo, L, Q, r = low(a0, b0), g.linL(), g.linQ(), g.r
    m = tsub(tsub(tsub(lo, L), Q), r)
    num = D * D * (r * lo * m + (Q + r) * (2 * L + Q + r) * m + (L + Q + r) ** 3)
    return GQ(-g.o, A, B, idiv(num, lo ** 3 * m) + 21)

def og_chain(S, y0, R, e, h, g12, g13, g23, C):
    A_ = lambda x, y: add(S, x, y)
    M_ = lambda x, y: sub(S, x, y)
    g1, g2, g3 = gint(1), gint(2), gint(3)
    iuG = spow(-12)
    ie, iy0, ih = inv(e), inv(y0), inv(h)
    R2 = sq(R)
    iR2 = inv(R2)
    Y2 = sq(iy0)
    Y3 = mul(Y2, R2)
    h3, g123, g133, g233, ie3 = cube(h), cube(g12), cube(g13), cube(g23), cube(ie)
    a2, a3, a23, hm = M_(Y2, g1), M_(Y3, g1), mul(Y2, M_(R2, g1)), M_(h3, g1)
    GN = M_(mul(ie3, M_(mul(g133, a3), mul(mul(h3, g123), a2))), mul(g233, a23))
    m1 = mul(hm, inv(GN))
    r5 = mul(A_(M_(mul(g123, a2), mul(g133, a3)), mul(g233, a23)), inv(neg(hm)))
    m2 = mul(iuG, m1)
    m3 = mul(C, m2)
    m5 = mul(r5, m1)
    iuC = mul(C, iuG)
    S4 = mul(m1, A_(A_(A_(g1, iuG), iuC), r5))
    Eb = A_(A_(A_(A_(A_(mul(iuG, g12), mul(iuC, g13)), mul(e, r5)), mul(mul(iuG, iuC), g23)), mul(iuG, r5)), mul(mul(iuC, r5), h))
    E = mul(mul(sq(m1), ie), Eb)
    y2 = mul(sq(e), Y2)
    y3 = mul(y2, mul(R2, sq(ih)))
    v2, v3 = M_(g1, y2), M_(g1, y3)
    iv2, iv3 = inv(v2), inv(v3)
    c12, c13, c23, c35 = mul(g123, ie3), mul(g133, ie3), mul(g233, ie3), mul(h3, ie3)
    d12, d13, d23, d35 = mul(g12, ie), mul(g13, ie), mul(g23, ie), mul(h, ie)
    x2 = sq(y0)
    x3 = mul(x2, iR2)
    w2, w3 = M_(g1, x2), M_(g1, x3)
    w23 = mul(mul(x2, x3), a23)
    Y1 = M_(A_(A_(mul(mul(m2, c12), v2), mul(mul(m3, c13), v3)), m5), g1)
    Ycom = A_(A_(A_(mul(m1, A_(Y1, g1)), mul(m2, A_(Y1, y2))), mul(m3, A_(Y1, y3))), mul(m5, Y1))
    mA = mul(m5, Y1)
    al = mul(mul(m1, y2), y3)
    be = mul(mul(m2, ie), mul(R2, sq(ih)))
    ga = mul(mul(m3, ie), mul(h3, iR2))
    nA = mul(mul(m5, v2), v3)
    nB = mul(mul(m2, d12), mul(v3, iv2))
    nC = mul(mul(m3, d13), mul(v2, iv3))
    f0 = mul(mul(mul(mul(ie3, neg(hm)), m2), mul(y2, y3)), THIRD)
    f1 = mul(mul(mul(neg(m2), mul(v2, v3)), mul(ie3, M_(g133, g123))), THIRD)
    e0a = mul(mul(A_(m1, m2), d12), sq(inv(w2)))
    e0b = mul(mul(A_(m2, m3), d23), sq(inv(w23)))
    e0c = mul(mul(m5, ie), sq(Y2))
    e0d = mul(mul(m2, d13), sq(inv(w3)))
    e0 = mul(g3, M_(A_(A_(e0a, e0b), e0c), e0d))
    n32 = A_(A_(A_(g2, m5), mul(m2, c12)), mul(m3, c13))
    n33, n34, n42 = neg(mul(m2, c12)), neg(mul(m3, c13)), neg(mul(m1, c12))
    n43 = A_(A_(A_(g2, mul(m5, ie3)), mul(m1, c12)), mul(m3, c23))
    n44 = neg(mul(m3, c23))
    e2, e3, e4 = M_(n42, n32), M_(n43, n33), M_(n44, n34)
    Zr0 = mul(m2, A_(A_(A_(g2, mul(m5, c35)), mul(m1, c13)), mul(A_(m2, m3), c23)))
    iy3 = mul(mul(sq(ie), x2), mul(sq(h), iR2))
    Za = mul(mul(g3, mul(m3, m5)), mul(d35, sq(iy3)))
    Zb = mul(mul(g3, mul(m1, m3)), mul(d13, sq(iv3)))
    Zc = mul(mul(g3, mul(m2, m3)), mul(d23, sq(mul(sq(d23), w23))))
    sA = neg(A_(A_(nA, nB), nC))
    M02, M03, M04 = M_(mul(f0, sA), mul(al, f1)), M_(mul(f0, nB), mul(be, f1)), M_(mul(f0, nC), mul(ga, f1))
    M23, M24, M34 = M_(mul(al, nB), mul(be, sA)), M_(mul(al, nC), mul(ga, sA)), M_(mul(be, nC), mul(ga, nB))
    M243 = M_(mul(al, A_(nB, nC)), mul(A_(be, ga), sA))
    M043 = M_(mul(f0, A_(nB, nC)), mul(A_(be, ga), f1))
    Dz0 = M_(M_(mul(Zb, M_(M34, M23)), mul(Zc, M243)), mul(Za, M23))
    Dz2 = M_(M_(mul(Zr0, M34), mul(Zc, M043)), mul(A_(Za, Zb), M03))
    Dz3 = M_(M_(mul(Zr0, M24), mul(Zb, A_(M04, M02))), mul(A_(Za, Zc), M02))
    Dz4 = A_(M_(mul(Zr0, M23), mul(Zb, M03)), mul(Zc, M02))
    NN = A_(M_(mul(e2, Dz2), mul(e3, Dz3)), mul(e4, Dz4))
    KG = mul(mul(mul(x3, C), mul(GN, inv(hm))), M_(mul(NN, inv(Dz0)), e0))
    oks = dict(y0=ok(y0), R2=ok(R2), e=ok(e), h=ok(h), hm=ok(hm), nhm=ok(neg(hm)), GN=ok(GN), v2=ok(v2), v3=ok(v3), w2=ok(w2), w3=ok(w3),
               w23=ok(w23), Dz0=ok(Dz0))
    return dict(S4=S4, E=E, mA=mA, Ycom=Ycom, KG=KG, oks=oks)

def iv_add(I, J):
    return (I[0] + J[0], I[1] + J[1])

def iv_neg(I):
    return (-I[1], -I[0])

def iv_sq(I):
    if I[0] >= 0:
        return (I[0] * I[0], I[1] * I[1])
    if I[1] <= 0:
        return (I[1] * I[1], I[0] * I[0])
    return (Fr(0), max(I[0] * I[0], I[1] * I[1]))

def iv_mul(I, J):
    p = (I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])
    return (min(p), max(p))

def iv_divpos(I, N):
    return (min(I[0] / N[0], I[0] / N[1]), max(I[1] / N[0], I[1] / N[1]))

def r_add(R, S):
    return (iv_add(R[0], S[0]), iv_add(R[1], S[1]))

def r_neg(R):
    return (iv_neg(R[0]), iv_neg(R[1]))

def r_mul(R, S):
    return (iv_add(iv_mul(R[0], S[0]), iv_neg(iv_mul(R[1], S[1]))), iv_add(iv_mul(R[0], S[1]), iv_mul(R[1], S[0])))

R_ONE = ((Fr(1), Fr(1)), (Fr(0), Fr(0)))

def r_nsq(R):
    return iv_add(iv_sq(R[0]), iv_sq(R[1]))

def r_inv(R):
    N = r_nsq(R)
    return (iv_divpos(R[0], N), iv_divpos(iv_neg(R[1]), N))

def r_sgn(b, R):
    return R if b else r_neg(R)

def y_rect_of(cls, RX, tH):
    uP = ((1 - 2 * tH * tH, Fr(1)), (Fr(0), 2 * tH))
    uM = ((1 - 2 * tH * tH, Fr(1)), (-2 * tH, Fr(0)))
    if cls == 'mix1':
        return r_add(uP, RX)
    if cls == 'mix2':
        return r_add(R_ONE, r_mul(RX, uP))
    return r_mul(r_add(R_ONE, RX), uM)

def g_iv(c, RX, RY):
    if c == 0:
        return iv_add(r_nsq(r_add(RX, RY)), (Fr(-1), Fr(-1)))
    if c == 1:
        return iv_add(r_nsq(RX), iv_neg(r_nsq(r_add(R_ONE, RY))))
    return iv_add(r_nsq(RY), iv_neg(r_nsq(r_add(R_ONE, RX))))

def l_iv(c, RX, RY):
    den = {0: r_add(r_add(RX, RY), r_neg(R_ONE)), 1: r_add(r_add(R_ONE, RY), r_neg(RX)), 2: r_add(r_add(R_ONE, RX), r_neg(RY))}[c]
    a = r_nsq(den)
    return iv_add((6859 * a[0], 6859 * a[1]), iv_neg(r_nsq(r_add(r_add(RX, RY), R_ONE))))

OWNCOMBO = {'mix1': (0, False, True), 'mix2': (1, False, False), 'mix3': (2, True, True)}
CAN = {'mix1': 'mix2', 'mix2': 'mix1', 'mix3': 'mix3'}

def non_own_ok(cls, RX, RY):
    k, o2, o3 = OWNCOMBO[cls]
    out = {}
    for b2 in (False, True):
        for b3 in (False, True):
            if (b2, b3) == (o2, o3):
                continue
            g = g_iv(k, r_sgn(b2, RX), r_sgn(b3, RY))
            lt = l_iv(k, r_sgn(b2, RX), r_sgn(b3, RY))
            out[(b2, b3)] = (g[1] < 0 or 0 < g[0] or 0 < lt[0], float(g[0]), float(g[1]), float(lt[0]))
    return all(v[0] for v in out.values()), out

def rect_q(g):
    R = g.linL() + g.linQ() + g.r
    return ((Fr(g.a[0] - R, D), Fr(g.a[0] + R, D)), (Fr(g.b[0] - R, D), Fr(g.b[0] + R, D)))

def lQ(g):
    return Fr(low(g.a[0], g.b[0]) - g.linL() - g.linQ() - g.r, D)

def uQ(g):
    return Fr(g.U() + g.r, D)

def pwQ(S, e):
    if e >= 0:
        return Fr(S.hi(e), D)
    lo = S.lo(-e)
    return Fr(D, lo) if lo else Fr(0)

def pwOK(S, e):
    return e >= 0 or S.lo(-e) > 0

def okL(K, L):
    T, dl, ab, m, tH, c1, ga, gy = (K[k] for k in ('T', 'dl', 'ab', 'm', 'tH', 'c1', 'ga', 'gy'))
    return (T > 0 and dl >= 0 and ab >= 0 and m >= 0 and tH >= 0 and m ** 4 < 1 and tH <= m ** 3 and L > 0 and
            c1 * ((1 + 1 / T) ** 2 * (1 + dl) ** 6) <= T ** 4 and 2 * (1 + m ** 4) ** 2 * (1 + m ** 2) ** 2 <= ga * L ** 4 and
            2 * (1 + m ** 4) ** 2 * tH ** 2 <= gy * (L ** 4 * (1 - m ** 4) ** 2))

def lg(x):
    x = float(x)
    return round(math.log10(x), 3) if x > 0 else None

def lean_list(txt, name):
    m = re.search(r'def ' + name + r' : [^:]*?:= (\[.*?\])\n\n', txt, re.S)
    if not m:
        raise ValueError('no ' + name)
    return ast.literal_eval(m.group(1).replace('\n', ' '))

def field_dig(wd, cur):
    v = cur % (1 << wd)
    return -(v // 2) if v % 2 == 1 else v // 2

def parse(sec):
    wd = int(re.search(r'def wd : ℕ := (\d+)', sec).group(1))
    ts6, rin, cen, pcs = (lean_list(sec, n) for n in ('ts6', 'rinN', 'cenSt', 'pcs'))
    assert ts6[0] == (0, 0, 0) and len(cen) == 6 and all(len(c) == 1 for c in cen) and len(rin) == 12, 'tube form'
    for i in range(3):
        assert len(pcs[i]) == 2 and pcs[i][0][0] == (0, 0, 0) and pcs[i][1][0] == tuple(1 if k == i else 0 for k in range(3)), 'pcs form'
    polys = []
    for l in range(6):
        out = []
        for w in cen[l][0]:
            p = {(0, 0, 0): field_dig(wd, w)}
            cur = w >> wd
            for t in ts6[1:]:
                p[t] = field_dig(wd, cur)
                cur >>= wd
            out.append(p)
        polys.append(tuple(out))
    box = [(pcs[i][0][1], pcs[i][1][1]) for i in range(3)]
    return polys, rin, box

MON2 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]

def y_form(pr, pim, rinR, rinI, EX, E2):

    sh = 4 - E2
    assert sh >= 0
    A = [pr.get(t, 0) >> sh for t in MON2]
    B = [pim.get(t, 0) >> sh for t in MON2]
    rest = rinR + rinI + sum(abs(c) for t, c in pr.items() if sum(t) >= 3) + sum(abs(c) for t, c in pim.items() if sum(t) >= 3)
    r = -((-rest) >> sh) + 2 * len(MON2)
    return GQ(EX, A, B, r)

def main():
    sec_path, rows_path, cls, side, modname, out_lean, out_json = sys.argv[1:8]
    T = Fr(int(sys.argv[8])) if len(sys.argv) > 8 else Fr(10000)
    rtxt = open(rows_path).read()
    mm = re.search(r'^K, EX, MU, MC, MT, E2 = (.*)$', rtxt, re.M)
    Kr, EX, MU, MC, MT, E2 = ast.literal_eval('(' + mm.group(1) + ')')
    assert MU == 12, 'MU'
    polys, rin, box = parse(open(sec_path).read())
    (sc, sr), (Cc, Cr), (tc, tr) = box
    sr, Cr, tr = abs(sr), abs(Cr), abs(tr)
    S = SB(max(sc - sr, 0) >> 34, -((-(sc + sr)) >> 34))
    tHn = -((-(tc + tr)) >> 34)
    tH = Fr(tHn, 1 << 30)
    A2 = [0] * 10
    B2 = [0] * 10
    A2[0], A2[2] = Cc >> 4, Cr >> 4
    Cd = GQ(0, A2, B2, 2)
    A3 = [0] * 10
    A3[0], A3[3] = tc >> 4, tr >> 4
    td = GQ(0, A3, [0] * 10, 2)
    Y = [y_form(polys[j][0], polys[j][1], abs(rin[j]), abs(rin[6 + j]), EX[j], E2[j]) for j in range(6)]
    sd = side == 'B'
    c = CAN[cls]
    iQ = cst(0, 0, D, 0)
    pl = add(S, gint(1), mul(iQ, td))
    mi = sub(S, gint(1), mul(iQ, td))
    ua = mul(spow(12), Y[0])
    if c == 'mix1':
        P2 = add(S, mul(pl, ua), mi)
    elif c == 'mix2':
        P2 = add(S, mul(mi, ua), pl)
    else:
        P2 = mul(mi, add(S, gint(1), ua))
    ccq = {'mix1': mi, 'mix2': mi, 'mix3': pl}[c]
    Cq = mul(Cd, ccq)
    sg = (lambda g: neg(g)) if sd else (lambda g: g)
    rec = dict(sec=sec_path.split('/')[-1], cls=cls, side=side, module=modname, S=[S.l, S.h], tH=str(tH),
               s_range=[float(Fr(S.l, 1 << 30)), float(Fr(S.h, 1 << 30))], Y_o=[g.o for g in Y], Y_r_log10=[lg(Fr(g.r, D)) for g in Y])
    okCq = ok(Cq)
    O = og_chain(S, Y[0], mul(P2, inv(Cq)), Y[1], Y[2], sg(Y[3]), sg(Y[5]), sg(Y[4]), Cd)
    S4, E, A, Yc, KG = O['S4'], O['E'], O['mA'], O['Ycom'], O['KG']
    iy = inv(Y[0])
    R0 = rect_q(drop(S, ua, max(ua.o, 0)))
    RX = r_inv(R0)
    RY = y_rect_of(c, RX, tH)
    nOK, ndet = non_own_ok(c, RX, RY)
    rec.update(okCq=okCq, oks=O['oks'], okY0=ok(Y[0]), okY1=ok(Y[1]), ua_o=ua.o, R0=[[float(x) for x in R0[0]], [float(x) for x in R0[1]]],
               rNsq_lo=float(r_nsq(R0)[0]), nonOwn=nOK, nonOwn_detail={str(k): v for k, v in ndet.items()},
               grades=dict(S4=S4.o, E=E.o, A=A.o, Y=Yc.o, KG=KG.o, iy=iy.o))
    lS, lE, uE, uK, uA, uY = lQ(S4), lQ(E), uQ(E), uQ(KG), uQ(A), uQ(Yc)
    e1, eA, eY = 6 * E.o - 10 * S4.o, 2 * KG.o + 2 * A.o - S4.o - E.o, 2 * KG.o + 2 * Yc.o - S4.o - E.o
    rec.update(lS=lg(lS), lE=lg(lE), uE=lg(uE), uK=lg(uK), uA=lg(uA), uY=lg(uY), e1=e1, eA=eA, eY=eY,
               pwOK=[pwOK(S, e1), pwOK(S, eA), pwOK(S, eY), pwOK(S, iy.o)])
    ab = Fr(1, 2)
    j = 1
    while Fr(j, 64) ** 3 < tH:
        j += 1
    m = Fr(j, 64)
    L = 1 - tH - ab ** 3 * (1 + tH)

    def ceil_d(x, k=20):
        return Fr(-((-x.numerator * (1 << k)) // x.denominator), 1 << k)

    def floor_d(x, k=20):
        return Fr((x.numerator * (1 << k)) // x.denominator, 1 << k)
    ga = ceil_d(2 * (1 + m ** 4) ** 2 * (1 + m ** 2) ** 2 / L ** 4)
    gy = ceil_d(2 * (1 + m ** 4) ** 2 * tH ** 2 / (L ** 4 * (1 - m ** 4) ** 2))
    K = dict(T=T, ab=ab, m=m, tH=tH, ga=ga, gy=gy, dl=Fr(1), c1=Fr(0))
    good = lS > 0 and lE > 0 and all(rec['pwOK'])
    if good:
        p1, pA, pY = pwQ(S, e1), pwQ(S, eA), pwQ(S, eY)
        D2 = uK ** 2 * (ga * uA ** 2 * pA + gy * uY ** 2 * pY) / (T * lS * lE)
        c1min = p1 * uE ** 6 / lS ** 10
        D1 = (float(T) ** 4 / ((1 + 1 / float(T)) ** 2 * float(c1min))) ** (1 / 6.0) - 1 if c1min > 0 else 1e300
        rec.update(D2=lg(D2), D1=lg(D1) if D1 > 0 else None, c1min=lg(c1min))
        if D1 > 0 and float(D2) < D1:
            k = round(0.5 * (math.log2(max(float(D2), 1e-300)) + math.log2(D1)))
            dl = Fr(2) ** k
            if not dl > D2:
                dl = Fr(2) ** (math.ceil(math.log2(max(float(D2), 1e-300))) + 1)
            c1 = floor_d(T ** 4 / ((1 + 1 / T) ** 2 * (1 + dl) ** 6))
            K.update(dl=dl, c1=c1)
    chk = dict(lS=lS > 0, lE=lE > 0, pw=all(rec['pwOK']), C1=bool(good and pwQ(S, e1) * uE ** 6 < K['c1'] * lS ** 10),
               C2=bool(good and uK ** 2 * (K['ga'] * uA ** 2 * pwQ(S, eA) + K['gy'] * uY ** 2 * pwQ(S, eY)) < K['dl'] * K['T'] * lS * lE),
               C3=bool(uQ(iy) * pwQ(S, iy.o) < K['ab']), okL=okL(K, L), uao=ua.o >= 0, rpos=r_nsq(R0)[0] > 0, nonOwn=nOK, okCq=okCq,
               okAll=all(O['oks'].values()), okY0=ok(Y[0]), okY1=ok(Y[1]))
    rec.update(K={k: str(v) for k, v in K.items()}, a2_up=lg(uQ(iy) * pwQ(S, iy.o)), chk=chk, chkQ=all(chk.values()), nops=NOPS[0])
    print(json.dumps(rec))
    with open(out_json, 'w') as f:
        f.write(json.dumps(rec) + '\n')
    if not rec['chkQ']:
        print('MIRROR: chkQ FALSE, no Lean file')
        sys.exit(1)

    def q(x):
        return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)
    lines = ['import XGQ.LeafV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
             '/-! # %s (xingEB1, generated by ea/lean/py/xgq_leaf_v1.py, input 3 hXN)' % modname, '',
             'ONE ENERGY LEAF, form A (B3HT.ET.leafA through XGQ.L.leafQ), ONE piece = the whole box of the tube side %s %s' % (rec['sec'].split('.')[0], side),
             '(class %s, chart rows %s): `H` = the degree-2 forms of the piece read off the tube certificate, `K` = the constants' % (cls, rows_path.split('/')[-1]),
             '(T = 10^4, ab = 1/2), `leaf` = `RLF1.LeafCloseDXrG 10000 (B3HT.ET.setA cls sd H.Own) (clsIdx (canCls cls))`, one `decide +kernel`.',
             'Standard axioms only. -/', '', 'namespace %s' % modname, '', 'open XGQ XGQ.L', '', 'def H : HQ where', '  cls := .%s' % cls,
             '  sd := %s' % ('true' if sd else 'false'), '  S := ⟨%d, %d⟩' % (S.l, S.h), '  Cd := %s' % Cd.lean(), '  td := %s' % td.lean(),
             '  tH := %s' % q(tH)]
    for jj in range(6):
        lines.append('  Y%d := %s' % (jj, Y[jj].lean()))
    lines += ['', 'def K : B3HT.ET.KE := ⟨%s⟩' % ', '.join(q(K[k]) for k in ('T', 'dl', 'ab', 'm', 'tH', 'c1', 'ga', 'gy')), '',
              'theorem leaf : RLF1.LeafCloseDXrG 10000 (B3HT.ET.setA H.cls H.sd H.Own) (R0SE.NonOwn.clsIdx (C1PD.canCls H.cls)) := by',
              '  have h := leafQ H K (by decide +kernel)', '  have e : ((K.T : ℚ) : ℝ) = 10000 := by norm_num [K]', '  rw [e] at h', '  exact h', '',
              'end %s' % modname, '', '#print axioms %s.leaf' % modname, '']
    with open(out_lean, 'w') as f:
        f.write('\n'.join(lines))
    print('LEAN', out_lean)

if __name__ == '__main__':
    main()
