#!/usr/bin/env python3
"""pkbr_conv_v1.py: CONVERTER certificate of kit PK2 -> packed PTM centre models and radii of a PART of its box.
Lean side: PKBR.Defs (partB), PKBR.BridgeV1 (cert_inPD).  Exact integers only.

A certificate (pk2_gen1 / pk2fast JSON, builder XGSingleV1.buildProg1, affine parameters) holds one zero over u in [-1, 1]^3 within rinN / 2^S of the centre polynomials cen_st
(fields of wd bits, sign in the low bit, monomials monos(DC), digits at 2^S, S = SDATA = 64).
A PART is u_t = (a_t + w_t b_t) / 2^k with |a_t| + w_t <= 2^k (k = 0, a = 0, w = 1: the whole box).  part(C, ly, k, a, w) returns
  cs, hs   PTM box at 2^SC (pins (cs + hs b) / 2^SC = the certificate's parameters, checked exact)
  cenD     packed centre pairs of the N unknowns: the centre polynomial re-expanded in b, every coefficient rounded to 2^-SC, degree at most ly.d
  X        the bound of the difference (exact twin of PKBR.cenX), units 2^-SC
  rad      ceil(sqrt(rin_re^2 + rin_im^2)) + X, units 2^-SC (if SC < S: rounded up)
ly = ptmc1_base_v1.Lay(3, d, SC, s) of the PTM twin (module B, given by the caller; python-flint patch welcome)."""
import math
from fractions import Fraction as Fr
from math import comb

Z4 = (0, 0, 0, 0)


def monos(D):
    return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]


def dig(x, n, wd):
    """the n signed fields of a stream word"""
    m = (1 << wd) - 1
    out = []
    for _ in range(n):
        f = x & m
        out.append(-(f >> 1) if f & 1 else f >> 1)
        x >>= wd
    assert x == 0, 'stream longer than the monomials'
    return out


def digits(C):
    """per unknown the list of (re, im) digits at 2^S in the order of monos(DC)"""
    n, wd = len(monos(C['DC'])), C.get('wd', 96)
    res = []
    for l in range(C['N']):
        assert len(C['cen_st'][l]) == 1 and C['par_st'][l] == [], 'only one-coefficient centres and empty frames'
        re, im = C['cen_st'][l][0]
        res.append((dig(int(re), n, wd), dig(int(im), n, wd)))
    return res


def pins(C, SC, k, a, w):
    S = C.get('SDATA', 64)
    cs, hs = [], []
    for t in range(3):
        e = [0, 0, 0]
        e[t] = 1
        d = {tuple(m): int(v) for m, v in C['pcs'][t]}
        assert [tuple(m) for m, _ in C['pcs'][t]] == [(0, 0, 0), tuple(e)], 'parameters must be [(1, c), (u_t, h)]'
        c, h = d[(0, 0, 0)], d[tuple(e)]
        num_c, num_h = (c * 2 ** k + h * a[t]) * 2 ** SC, h * w[t] * 2 ** SC
        assert num_c % 2 ** (S + k) == 0 and num_h % 2 ** (S + k) == 0 and num_h > 0, 'pins not exact at 2^%d' % SC
        cs.append(num_c >> (S + k))
        hs.append(num_h >> (S + k))
    return cs, hs


def shift(ds, ts, k, a, w):
    """coefficients (Fraction, scale of ds) of the polynomial in b for u_t = (a_t + w_t b_t) / 2^k"""
    if k == 0 and list(a) == [0, 0, 0] and list(w) == [1, 1, 1]:
        return {t: Fr(c) for t, c in zip(ts, ds) if c}
    P = {t: Fr(c) for t, c in zip(ts, ds) if c}
    for ax in range(3):
        nd = {}
        for t, c in P.items():
            for j in range(t[ax] + 1):
                f = comb(t[ax], j) * a[ax] ** (t[ax] - j) * w[ax] ** j
                if f:
                    t2 = t[:ax] + (j,) + t[ax + 1:]
                    nd[t2] = nd.get(t2, 0) + c * f / Fr(2 ** (k * t[ax]))
        P = nd
    return P


def rnd(q):
    return math.floor(q + Fr(1, 2))


def pack(ly, cd):
    D = 2 * ly.d + 1
    return sum(c << (ly.s * (t[0] + t[1] * D + t[2] * D * D)) for t, c in cd.items() if c)


# ---- exact twin of PKBR.Defs
def uM(B, ly, k, a, w, t):
    x = 2 ** (ly.SC - k)
    c = B.cst(a[t] * x, 0)
    h = w[t] * x
    return B.add(c, (h * (1 << (ly.VSH[t])), 0, abs(h), 0))


def tabM(B, ly, k, a, w, DC, ts):
    ok = True
    P = []
    for t in range(3):
        x = uM(B, ly, k, a, w, t)
        L = [B.cst(ly.ONE, 0)]
        for _ in range(DC):
            m, g = B.mul(ly, L[-1], x)
            L.append(m)
            ok = ok and g
        P.append(L)
    T = []
    for m in ts:
        q, g1 = B.mul(ly, P[0][m[0]], P[1][m[1]])
        r, g2 = B.mul(ly, q, P[2][m[2]])
        T.append(r)
        ok = ok and g1 and g2
    return T, ok


def xmul(a, b):
    k1 = b[0] * (a[0] + a[1])
    k2 = a[0] * (b[1] - b[0])
    k3 = a[1] * (b[0] + b[1])
    return (k1 - k3, k1 + k2, a[2] * b[2], a[3] * (b[2] + b[3]) + b[3] * a[2])


def cenX(B, ly, sh, sl, tab, dre, dim, c):
    row = [B.cst(-(sl * ly.ONE), 0)] + [B.cst(x * sh, y * sh) for x, y in zip(dre, dim)]
    acc = Z4
    for p, q in zip(row, [c] + tab):
        y = xmul(p, q)
        acc = (acc[0] + y[0], acc[1] + y[1], acc[2] + y[2], acc[3] + y[3])
    _, k1, d1 = B.part(ly, acc[0])
    _, k2, d2 = B.part(ly, acc[1])
    return B.cdivN(k1 + d1 + k2 + d2 + acc[3], ly.SC), acc[2] < ly.HALF


def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def part(B, ly, C, k=0, a=(0, 0, 0), w=(1, 1, 1)):
    S, SC, N, DC = C.get('SDATA', 64), ly.SC, C['N'], C['DC']
    assert k <= SC and all(abs(a[t]) + w[t] <= 2 ** k for t in range(3)), 'part outside the box'
    ts = monos(DC)
    cs, hs = pins(C, SC, k, a, w)
    sh, sl = 2 ** max(SC - S, 0), 2 ** max(S - SC, 0)
    tab, g = tabM(B, ly, k, a, w, DC, ts)
    assert g, 'guard of the monomials'
    cenD, X, rad = [], [], []
    for l, (dre, dim) in enumerate(digits(C)):
        pr = []
        for ds in (dre, dim):
            P = shift(ds, ts, k, a, w)
            pr.append(pack(ly, {t: rnd(c * Fr(2) ** (SC - S)) for t, c in P.items() if sum(t) <= ly.d}))
        c, ok = B.mk(ly, pr[0], pr[1])
        assert ok, 'packed centre %d fails mk' % l
        x, g = cenX(B, ly, sh, sl, tab, dre, dim, c)
        assert g, 'guard of centre %d' % l
        r1, r2 = int(C['rinN'][l]) * sh, int(C['rinN'][N + l]) * sh
        cenD.append((pr[0], pr[1]))
        X.append(x)
        rad.append(-((-(isqrt_up(r1 * r1 + r2 * r2) + x)) // sl))
    return dict(k=k, a=list(a), w=list(w), cs=cs, hs=hs, cenD=cenD, X=X, rad=rad)


# ---- Lean text
def num(x):
    return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)


def zz(x):
    return '(Int.ofNat (%s))' % num(x) if x >= 0 else '(Int.negSucc (%s))' % num(-x - 1)


def data_lean(p):
    """definitions k a w cs hs cenD rad of a part"""
    j = ', '.join
    return ['noncomputable def k : Nat := %d' % p['k'], 'noncomputable def a : List Int := [%s]' % j('(%d)' % x for x in p['a']), 'noncomputable def w : List Nat := [%s]' % j(str(x) for x in p['w']),
            'noncomputable def cs : List Int := [%s]' % j(zz(x) for x in p['cs']), 'noncomputable def hs : List Nat := [%s]' % j(num(x) for x in p['hs']),
            'noncomputable def cenD : List (Int × Int) := [%s]' % ',\n  '.join('(%s, %s)' % (zz(x), zz(y)) for x, y in p['cenD']),
            'noncomputable def rad : List Nat := [%s]' % j(num(x) for x in p['rad'])]


def part_lean(C, lay, cert):
    """the theorem of a part; cert = namespace of the certificate data (pkl_emit_v2: parSt, cenSt, pcs, rinN)"""
    K = 'MixTMKitsW192.K%d' % C['LR']
    return 'theorem pt : PKBR.partB %s %s %d %d %d %s.pcs %s.parSt %s.cenSt %s.rinN k a w cs hs cenD rad = true := by decide +kernel' % (lay, K, C['N'], C['DC'], C.get('wd', 96), cert, cert, cert, cert)
