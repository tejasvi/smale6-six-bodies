#!/usr/bin/env python3
"""(fam_hx_v1.rows_HX; chart HX has no D1 check here, its records are certified
 Needs sympy for fam_hx_v1. v1 text:
verify_lowneck_v1.py (Python standard library only): tube certificate for the 120 classes of the crossover u-root on a
LOWER-NECK box of the D3 light tail, U0a corner, MP kind with sig = +1 (zz2 = (t^3 - i)/(t^3 + i), zz3 = 1).

Base map (EXACT, dc007714's lower-neck chart with box variable q, models in s = q^4): G = e^3 s^3, m1 = e^4 s^3 = e G,
m2 - m3 = (4/3) G S(v), t - 1 = -(4/3) G C(v), m1 + m2 + m3 = 1, S(v) = v (201/128 - 165/256 v^2 + 19/256 v^4),
C(v) = (1 - v^2)(1 - 55/256 v^2); T = t^3 = 1 + G tau3, Tp = T + i, Tm = T - i, D (T + i)^2 = G Fn.
Box (data field box = [[ea, eb, ek], [qa, qb, qk], [vc, vh, vk]]): e = (ea + eb + (eb - ea) t0)/2^(ek+1), q in
[qa, qb]/2^qk through s = q^4 = (qa^4 + qb^4 + (qb^4 - qa^4) t1)/2^(4 qk + 1) (q >= 0, so the q box and the s box are the
same set), v = (vc + vh t2)/2^vk, t in [-1, 1]^3 (MONO models on the polydisc |t_i| <= 1).
Charts (chart_ln_v1, rows emitted by codegen_ln_v1 into fam_ln_v1): u2, u3 = e (U2, U3) in every chart, delta = e s;
  O (x, y, c12, c13, c23 unscaled, 1/w = Wi), S (x, y, c12, c13, c23 = delta (.), 1/w = delta^3 Wi; rows L1, L2c of O and
  S multiplied by Wi, and |Wi| > 0 is checked on the tube, so w = 1/Wi), Oa (the x ~ a classes: x, y, c12, c13, c23 =
  A (.), 1/w = A^3 Wi, A = a = e^2 U2^2, rows also divided by U2^k, |A| > 0 checked), HR (resolved H: x, y, c23 =
  (.)/G with Y = X + G Yp, c12, c13 unscaled, rows R12 G^2, R13 G^2, R23 G^4, Gc G^2, Kp G^4, w from L1), OaNp and
  OaNm (resolved real class-N x ~ a roots: Oa weights with X = X0 + G Xp, Y = X0 + G Yp, X0 = +1 or -1, m2 = m3 - G P,
  U3 = i U2 + G V3, unknowns Xp, Yp, C12, C13, C23, rows r12, r13, r23, Gc/G, Kp u2^2 y^2/G, w from L1 = A1 + w B1).
u-row: Q' = Tp^2 Q = Fn U2^2 + 2 m2^2 Tm Tp U2 + m2 G Tp^2 + e^3 U2^2 (m2 Tm U2 + G Tp)^2, U3 = -(G Tp + m2 Tm U2)/(m3 Tp).
Checks (exit 0 and LOWNECK_ALL_PASS only if every item holds; with kind NONE classes exit 3 and LOWNECK_TUBES_PASS):
  A. EXACT identities (integer Laurent polynomials and exact rationals): A1 raw rows = lowest monomial x emitted rows for
     O and S, A2 the u-row identity, A3 kill identities, A4 the base map code on exact rationals (the factor 4/3 exact),
     A5 homogeneity, A6 the model code (qrow, u3_of, wrappers, kills) on Laurent polynomials, A9 the HR rows, the V3 identity,
     the HR kill identities and L2c + a y^2 L1 = w Kp (so L2c = 0 iff Kp = 0 where L1 = 0 and w != 0).
  B. Per class: U2 Krawczyk (1 x 1 on Q'), fibre Krawczyk (6 x 6 for O and S, 5 x 5 for HR) on the whole box, the same
     tests in the fat tube (radius 2^-rfat_log2): exactly one zero of the chart rows in the tube at every base point.
  C. Kills at real base points: K form (num != +-kapT L0; the K form may test t^3 K3 A^-kpow with A = e^2 U2^2, which
     is nonzero on the tube), T2 (Im M5 != 0) or T1 (|M5| > 1/9000, certified not light).  In OaNp and OaNm the K form
     tests K3res and K3fres with K3 = G K3res (L0x = G L0h/XYb, num = G numh), so the kill holds where G > 0 (q > 0,
     m1 > 0).  Kind NONE certifies the tube
     only: the class is counted by the glue and listed under KILLS_OPEN, never as killed.
usage: verify_lowneck_v1.py data.json [--nohash] [--noA] [--jobs N] [--class NAME,..]"""
import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from math import isqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_ln_v1 as FL  # noqa: E402  (generated chart rows, checked exactly in part A)
import fam_oan_v1 as FO  # noqa: E402  (chart OaN rows and kill polynomials, emitted by LNA's lnoaN_v1, checked in part A)
import fam_hx_v1 as FH  # noqa: generator radii only)

DATA_SHA256 = {               # file name -> sha256 (filled at packaging by 711c4677)
    'band_BE1.json': '00a155369586681167f6c3310a9649f92295a4e529c3cdab619f4a88e6285092',
    'band_BE2.json': 'ff6a6a3ba7657742e712b52ab4afadbee3813f8e555ec186b569f4abea7dedbc',
    'band_BQ1.json': 'eeebb419c62aec0b549997c455ee1c9d4553096d9be78d0bf446567e6fd4a345',
    'band_BQ2.json': 'a45c44e5498d209b2c1ec8a56cfc7d9c4cd02097ae4e8d13bb4cf6aa33ae67b3',
    'band_BQ3.json': 'b212de433f09babd3b55bb866fa0bc9103805df84ce4a3c5bfe902b8b5109369',
    'band_BQ4.json': 'ec968fa4b733732e1e9841a48ba179131fec458b1d9cda4e1201cdbfdc50807f',
    'band_BV1a.json': '5e537e5331aae49db33efa4fe77c1f233f18ead05acbdf881d628af47a4a7b4d',
    'band_BV1b.json': 'db04bc08c9d12ab2e236e8237dde8dc9c23ec3c0a08442f7135dcb30cbdf3c0f',
    'band_BV2a.json': '0dd0a1c1b84d45da66311ef01878d98a5455c4a7ceb4362304cdd397adf9d885',
    'band_BV2b.json': 'b09625532bff74a2bc62c205afd8798f95998fcdf111e61b85fcf78d221ffccb',
    'band_BV3a.json': '8b1c3f74f3dbfdcbe4c6ce524829519e15cec44bc1a494a180393457a47b894e',
    'band_BV3b.json': '13fb58e32d3ab2186c385a707041a4f0656bc8d35699fdeced6b49844cf76ad8',
    'band_BV4a.json': 'c74ddc1e880bbc26b329f52b8d2a509e8a01f44dc2d555e73c28a51c28e9c4b6',
    'band_BV4b.json': '88a133ee750fc68f50da9b8a35f4e508c0a2a02866ba017fc0d6b7bbd48e6752',
    'band_v1.json': '24fccf0cc96adf093e3423ec152bbe93c380c956f63e172ceca5f0906ecbc625',
    'prod_EQ1.json': '6c26bd380d23ba1d78b03e864d3b75ea79fb1fd424c1b4a2f42639ce7512dc43',
    'prod_EQ2.json': 'bad1e2aaf7968033f4a1f41905c46e08a9e08e56795a59a67000742bb6e599c2',
    'prod_EQ3.json': '5c0f9292b9118ea50d14b759b07beaf77ea6ad663865de38b86c605d9ca3bb64',
    'prod_EQ4.json': '57545bfca6b86d520d12c2183875a1455c97a83f2202918519b30a9641d7df15',
    'prod_EQ5.json': '52989528c8e827c676c09ff1be0469fe0f3bc85b895bd48163ab45e5ab48a051',
    'prod_EQ6.json': 'd05f51d88456354800142f3b71233d115c098c5f53d9f5d7f461bd1e70413d76',
    'prod_EQ7.json': '0fc2e033eb1f94ea4950c648e12fcc9e0db07bc55a69f90a85fec39ab7cfcb38',
    'prod_EQ8.json': 'a826500b09c150ea78843cb0d9442ff01495851b84c520eb0c59f1bb62521b25',
    'prod_FE1a.json': '7b559d0cb0318f51497d354810eba7cf66290377df02792a5e5eefcf06e4d48b',
    'prod_FE1b.json': '1265a42cb713e36114459cc20524a88ee903b6f78898db286e88aa870e498160',
    'prod_FE2a.json': '2bb9dde740355a2b5f40b8eeb000b6693c5cbcad0f237645fa538764ddfe6f41',
    'prod_FE2b.json': 'f6fd74aa022f0d3920998b21ec77eabfb1815d62e470a3aacdaa4d8d86fe9eae',
    'prod_FE3a.json': 'b80ae65f6e770cb4607273b664e6ce3ffd3b9745dd7ab1588046659617056396',
    'prod_FE3b.json': '688488268d1fcf2b331be10bc1758bc1f3638f1fe5934a257fcaf63269979692',
    'prod_FE4a.json': '40a3542bc93fd752cbce53dbb0423d0e2aabe8e230a7e5e5afc8914b39e4a341',
    'prod_FE4b.json': '4e92ee525d3e2cb3826c82e89bca7b4c78e6bbbe6dd0320ff66c061ffb384bf3',
    'prod_FF1a1.json': 'db8f09484d1e4194f6565646ff0588dceb7bfd1ad6a1b986aab73542f8b5d7e6',
    'prod_FF1a2.json': '544e7887d0cf3c20cecc918bb405e3540b63a454ee430d9027f6d6135524aa1d',
    'prod_FF1b1.json': '8f138c0ceffc5ad444e60337393c40f763e0eb3d15a4f459dddd94e48b63fbca',
    'prod_FF1b2.json': 'dfa9f4b475b28dfdbf31f4231fc41b2cb4fbc925b8aef556e2970bd8c7c5675f',
    'prod_FF2a1.json': 'a11fb936b426fa3923620a16f654da37a3d0a80da22954f489b4a833627a33d1',
    'prod_FF2a2.json': 'c3f1f4f0101101e8372b99f83e1230c593b86750da3f387a8d893908a6ab37df',
    'prod_FF2b1.json': '9490c28970c0c74b7821e2dbb345d8ccab67613b0fae9e9ee89a0240eae8f8dc',
    'prod_FF2b2.json': 'ecfbbed37b07fc3e66e4858998f76b1c1685ebfda80694c59b7267853750937d',
    'prod_FF3a1.json': 'a5cd263f5ee61788c1fb8c7bd7b4050e61b91a8b35da2fa75500018186c7a56a',
    'prod_FF3a2.json': '52d6c6d383dfb3a46b176051462593e66335cce48e5f717a9c7e90057e4199b8',
    'prod_FF3b1.json': '122be3cc63a622f4c3bcf1714d2acb2a9c404f9bca9e3ccb94e291a294788e2a',
    'prod_FF3b2.json': 'e78dadc5cc177530aba04f4cae727a30a9ded5dcc8dea81e022e6bc0a1ce6266',
    'prod_FF4a1.json': '7e4c801bb8b81b19891a73ae3ac4321dd7140135f68b53003d7975ef72a6c8e2',
    'prod_FF4a2.json': '3ec151f750c5e24b0bcd8eabf1d44b0bf9f7cf5b98ee58a5f514f39705053c0e',
    'prod_FF4b1.json': 'c61bffbd77cd3bda6d9099d3714547c49b0c1d02ae1665a4c19b0ce4b17e3b99',
    'prod_FF4b2.json': '75c22ecf1079e35025f529a5d093e944825c46e0f73a6a4336dfabcaa435e345',
    'prod_FQ1.json': 'e852e9c6d81d1413cbdff27c1959af2e60fdc41d4f0f9d939763548e003b0912',
    'prod_FQ2.json': '418c98fe295d09e076276e8f5565a8cbf9a3b67c920271de24516cd22c50de83',
    'prod_FQ3.json': '6515d5c2ca3c56dc08928995032f5fa8d1d805a7dcf7d7d688493f60ea982265',
    'prod_FQ4.json': 'b0bace83a34ce14114d91cf377df0fc7fba5afbf4714452786179224d6258a51',
    'prod_HeK_hi.json': 'ef8cd37a0cd9cfa9ecdff50f6d4c32effe6f7bccba11b47aef400ab88900bf56',
    'prod_HeK_lo.json': '369ffd1f4d36d15af8dcceac88bac0882b5df6eb8954011550e837ee1b356e62',
    'prod_He_hi.json': '831631b64f5bc1b2b51736689062578ebb7186c1b5369304711a7f3d117405a1',
    'prod_He_lo.json': '44aa9ef49a476850bdf5e5d7bd6a20312d6caea750b74060c761a014ef3a107f',
    'prod_Q1.json': '90f353e26bedc1fea82e45e12194ad7be5409eb344182134dc9f5d11d78cfe32',
    'prod_Q2.json': '15d8872d021c77c8657d165209b4f1548b4a2f9c416cfcdde2a9d44007c5e511',
    'prod_Q3.json': '6a71b8a2436599c9c7774a3293ce3064fe9a8ee6a8a624e76c2336faf961e5cf',
    'prod_Q4.json': '017ac99f5bfa72bd58b73bddb2d024aa394373dfc57194464b755273dc0c31d1',
    'prod_QN1.json': '1011099ee79b9f98c268aef7cd48d9099234bbf50aec5ea8be0abd00d3a053fb',
    'prod_QN2.json': '375e0ff70fb6c5274ccb087abb1727566e228f132c587f9a312a3193ddb3722b',
    'prod_QN3.json': '24409e1c8298c798de8b5d868a98a9310cb10e6618023965efd8d5b876add35a',
    'prod_QN4.json': '47e75d3fc943cc0721f2b5deae6836a35a855291d32a71572194a7f12be80b7d',
    'prod_W.json': '62e543b27a14232780545fc1869d1ea6fbf28d82d5cfe0c9642c916fa108d69f',
    'prod_W2.json': '1c6c6f7f2b93d045e9b81e98dea09ae7135d52de5e31c4070c55376c18767ea5',
    'prod_tEQ1.json': 'a048773dbe0ed1325f5507eca021637ad013d15f6e37d41d15e0e0284a089917',
}
RFAT_LOG2 = 10
MUT = set()
SYMS = ['e', 'q', 'G', 'm2', 'm3', 'zz2', 'F', 'U2', 'U3', 'X', 'Y', 'C12', 'C13', 'C23', 'W', 'kT', 'Tp', 'Tm', 'Fn', 'T',
        'P', 'V3', 'Yp', 'tau', 'sS', 'Wi', 's']
BITS = 10
BIAS = 1 << (BITS - 1)
BIASKEY = sum(BIAS << (BITS * i) for i in range(len(SYMS)))
ONE = {BIASKEY: 1}


class VerifyError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise VerifyError(msg)


# =============================================================================================== polynomial models
class Ring:
    """3-variable Chebyshev models on [-1, 1]^3, index set {w0 i + w1 j + w2 k <= N}, fixed point scale 2^P."""

    def __init__(self, wts, N, P, basis='cheb'):
        need(basis in ('cheb', 'mono'), 'unknown basis')
        self.basis = basis
        self.wts = tuple(wts)
        self.N = N
        self.P = P
        w0, w1, w2 = wts
        self.mon = [(i, j, k) for i in range(N // w0 + 1) for j in range(N // w1 + 1) for k in range(N // w2 + 1)
                    if w0 * i + w1 * j + w2 * k <= N]
        self.idx = {m: q for q, m in enumerate(self.mon)}
        self.n = len(self.mon)
        idx = self.idx
        tab = []
        for (i, j, k) in self.mon:
            row = []
            for (a, b, c) in self.mon:
                kept = []
                nd = 0
                if basis == 'cheb':
                    targets = [(ii, jj, kk) for ii in (i + a, abs(i - a)) for jj in (j + b, abs(j - b))
                               for kk in (k + c, abs(k - c))]
                else:
                    targets = [(i + a, j + b, k + c)]
                for m in targets:
                    q = idx.get(m, -1)
                    if q >= 0:
                        kept.append(q)
                    else:
                        nd += 1
                row.append((tuple(kept), nd))
            tab.append(row)
        self.tab = tab
        self.xshift = 3 if basis == 'cheb' else 0      # Chebyshev products carry the factor 1/8
        self.nmul = 0

    def zero(self):
        return PM(self, [0] * self.n, [0] * self.n, 0)

    def const(self, re, im=0):
        r = [0] * self.n
        i = [0] * self.n
        r[0] = re
        i[0] = im
        return PM(self, r, i, 0)

    def mul(self, A, B):
        """T_i T_a = (T_(i+a) + T_|i-a|)/2 per variable; terms outside the index set go to the error."""
        self.nmul += 1
        n = self.n
        accr = [0] * n
        acci = [0] * n
        drop = 0
        are, aim, bre, bim = A.re, A.im, B.re, B.im
        nza = [k for k in range(n) if are[k] or aim[k]]
        nzb = [k for k in range(n) if bre[k] or bim[k]]
        if len(nza) < len(nzb):
            nza, nzb, are, aim, bre, bim = nzb, nza, bre, bim, are, aim
        tab = self.tab
        breal = not any(bim[k] for k in nzb)
        for k1 in nza:
            ar = are[k1]
            ai = aim[k1]
            row = tab[k1]
            if breal:
                for k2 in nzb:
                    br = bre[k2]
                    pr = ar * br
                    pi = ai * br
                    kept, nd = row[k2]
                    for t in kept:
                        accr[t] += pr
                        acci[t] += pi
                    if nd:
                        drop += nd * (abs(pr) + abs(pi))
            else:
                for k2 in nzb:
                    br = bre[k2]
                    bi = bim[k2]
                    pr = ar * br - ai * bi
                    pi = ar * bi + ai * br
                    kept, nd = row[k2]
                    for t in kept:
                        accr[t] += pr
                        acci[t] += pi
                    if nd:
                        drop += nd * (abs(pr) + abs(pi))
        sh = self.P + self.xshift
        re = [v >> sh for v in accr]
        im = [v >> sh for v in acci]
        e = -((-drop) >> sh) + 2 * n
        if A.e or B.e:
            e += -((-(A.l1() * B.e + B.l1() * A.e + A.e * B.e)) >> self.P)
        return PM(self, re, im, e)

    def recip(self, Z):
        """enclosure of 1/Z: Newton hint q on the polynomial part, 1/Z = q + q s/(1 - s), s = 1 - Z q, sup|s| < 1/2."""
        P = self.P
        zr, zi = Z.re[0], Z.im[0]
        den = zr * zr + zi * zi
        need(den != 0, 'recip: zero constant term')
        q = self.const((zr << (2 * P)) // den, -((zi << (2 * P)) // den))
        Zp = PM(self, Z.re, Z.im, 0)
        for _ in range(7):
            t = self.mul(Zp, q)
            t = PM(self, [-v for v in t.re], [-v for v in t.im], 0).addc(2)
            q = self.mul(q, t)
            q = PM(self, q.re, q.im, 0)
        s = (-self.mul(Z, q)).addc(1)
        sig = s.sup()
        need(2 * sig < (1 << P), 'recip: |1 - Z q| >= 1/2')
        extra = -((-(q.l1() * sig)) // ((1 << P) - sig))
        return PM(self, q.re, q.im, extra)


class PM:
    """Chebyshev model sum c_m T_i(t0) T_j(t1) T_k(t2) (c_m = (re + i im)/2^P) with |error| <= e/2^P on [-1, 1]^3."""
    __slots__ = ('R', 're', 'im', 'e')

    def __init__(self, R, re, im, e=0):
        self.R = R
        self.re = re
        self.im = im
        self.e = e

    def addc(self, c):
        re = list(self.re)
        re[0] += c << self.R.P
        return PM(self.R, re, self.im, self.e)

    def __add__(self, b):
        if isinstance(b, int):
            return self.addc(b)
        if isinstance(b, Jet):
            return NotImplemented
        return PM(self.R, [x + y for x, y in zip(self.re, b.re)], [x + y for x, y in zip(self.im, b.im)], self.e + b.e)

    __radd__ = __add__

    def __neg__(self):
        return PM(self.R, [-x for x in self.re], [-x for x in self.im], self.e)

    def __sub__(self, b):
        if isinstance(b, int):
            return self.addc(-b)
        if isinstance(b, Jet):
            return NotImplemented
        return PM(self.R, [x - y for x, y in zip(self.re, b.re)], [x - y for x, y in zip(self.im, b.im)], self.e + b.e)

    def __rsub__(self, b):
        return (-self).addc(b)

    def __mul__(self, b):
        if isinstance(b, int):
            return PM(self.R, [x * b for x in self.re], [x * b for x in self.im], self.e * abs(b))
        if isinstance(b, Jet):
            return NotImplemented
        return self.R.mul(self, b)

    __rmul__ = __mul__

    def shr(self, k):
        """multiplication by 2^-k (floor rounding, error accounted)."""
        n = self.R.n
        return PM(self.R, [x >> k for x in self.re], [x >> k for x in self.im], -((-self.e) >> k) + 2 * n)

    def mulI(self):
        return PM(self.R, [-x for x in self.im], list(self.re), self.e)

    def widen(self, r):
        return PM(self.R, self.re, self.im, self.e + r)

    def l1(self):
        s = 0
        for x, y in zip(self.re, self.im):
            if x or y:
                s += isqrt(x * x + y * y) + 1
        return s

    def sup(self):
        return self.l1() + self.e

    def _tail_re(self):
        if self.R.basis == 'cheb':                      # T_k real on the real box
            return sum(abs(x) for x in self.re[1:])
        return self._tail_abs()                         # complex polydisc: |c_k t^k| <= |c_k|

    def _tail_im(self):
        if self.R.basis == 'cheb':
            return sum(abs(x) for x in self.im[1:])
        return self._tail_abs()

    def _tail_abs(self):
        s = 0
        for x, y in zip(self.re[1:], self.im[1:]):
            if x or y:
                s += isqrt(x * x + y * y) + 1
        return s

    def re_lo(self):
        return self.re[0] - self._tail_re() - self.e

    def re_hi(self):
        return self.re[0] + self._tail_re() + self.e

    def im_lo(self):
        return self.im[0] - self._tail_im() - self.e

    def im_hi(self):
        return self.im[0] + self._tail_im() + self.e

    def im_absmin(self):
        return abs(self.im[0]) - self._tail_im() - self.e

    # bounds at REAL base points only (t real in [-1, 1]^3, where monomials and Chebyshev polynomials are real with modulus
    # at most 1): Re model = sum Re(c_k) t^k + Re(error), Im likewise
    def re_lo_real(self):
        return self.re[0] - sum(abs(x) for x in self.re[1:]) - self.e

    def im_absmin_real(self):
        return abs(self.im[0]) - sum(abs(x) for x in self.im[1:]) - self.e


class Jet:
    """value and first derivatives with respect to the fibre unknowns (forward mode), entries are PM."""
    __slots__ = ('v', 'd')

    def __init__(self, v, d):
        self.v = v
        self.d = d

    def __add__(self, b):
        if isinstance(b, (int, PM)):
            return Jet(self.v + b, self.d)
        d = dict(self.d)
        for j, x in b.d.items():
            d[j] = d[j] + x if j in d else x
        return Jet(self.v + b.v, d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, {j: -x for j, x in self.d.items()})

    def __sub__(self, b):
        if isinstance(b, (int, PM)):
            return Jet(self.v - b, self.d)
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            return Jet(self.v * b, {j: x * b for j, x in self.d.items()})
        if isinstance(b, PM):
            return Jet(self.v * b, {j: x * b for j, x in self.d.items()})
        d = {}
        for j, x in b.d.items():
            d[j] = self.v * x
        for j, x in self.d.items():
            t = x * b.v
            d[j] = d[j] + t if j in d else t
        return Jet(self.v * b.v, d)

    def __rmul__(self, b):
        return self.__mul__(b)


def cst(x):
    """a PM or Jet constant wrapper: PM stays PM (treated as a Jet without derivatives when mixed)."""
    return x


def load_pm(R, coefs, e=0):
    re = [0] * R.n
    im = [0] * R.n
    for i, j, k, a, b in coefs:
        need((i, j, k) in R.idx, 'coefficient index out of range')
        q = R.idx[(i, j, k)]
        re[q] = a
        im[q] = b
    return PM(R, re, im, e)


def fmt(v, P, digs=6):
    return '%.*g' % (digs, v / (1 << P))


def lp_mul(a, b):
    if len(a) > len(b):
        a, b = b, a
    r = {}
    for k1, c1 in a.items():
        kk = k1 - BIASKEY
        for k2, c2 in b.items():
            k = kk + k2
            r[k] = r.get(k, 0) + c1 * c2
    return {k: v for k, v in r.items() if v}


def lp_add(a, b, sb=1):
    r = dict(a)
    for k, c in b.items():
        v = r.get(k, 0) + sb * c
        if v:
            r[k] = v
        else:
            r.pop(k, None)
    return r


class Sy:
    """integer Laurent polynomial in SYMS (packed exponent keys)."""
    __slots__ = ('n',)

    def __init__(self, n):
        self.n = n

    @staticmethod
    def sym(name, power=1):
        return Sy({BIASKEY + (power << (BITS * SYMS.index(name))): 1})

    @staticmethod
    def of(c):
        return Sy({BIASKEY: c} if c else {})

    def __add__(self, b):
        if isinstance(b, int):
            b = Sy.of(b)
        return Sy(lp_add(self.n, b.n))

    __radd__ = __add__

    def __neg__(self):
        return Sy({k: -v for k, v in self.n.items()})

    def __sub__(self, b):
        if isinstance(b, int):
            b = Sy.of(b)
        return Sy(lp_add(self.n, b.n, -1))

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            return Sy({k: v * b for k, v in self.n.items()} if b else {})
        return Sy(lp_mul(self.n, b.n))

    __rmul__ = __mul__

    def __pow__(self, k):
        r = Sy.of(1)
        for _ in range(k):
            r = r * self
        return r

    def is_zero(self):
        return len(self.n) == 0


class GSy:
    """Gaussian Laurent polynomial re + i im with re, im of class Sy (part A9); operands are lifted to GSy."""
    __slots__ = ('re', 'im')

    def __init__(self, re, im=None):
        self.re = re if isinstance(re, Sy) else Sy.of(re)
        self.im = im if im is not None else Sy.of(0)

    @staticmethod
    def lift(x):
        return x if isinstance(x, GSy) else GSy(x)

    def __add__(self, b):
        b = GSy.lift(b)
        return GSy(self.re + b.re, self.im + b.im)

    __radd__ = __add__

    def __neg__(self):
        return GSy(-self.re, -self.im)

    def __sub__(self, b):
        b = GSy.lift(b)
        return GSy(self.re - b.re, self.im - b.im)

    def __rsub__(self, b):
        return GSy.lift(b) - self

    def __mul__(self, b):
        b = GSy.lift(b)
        return GSy(self.re * b.re - self.im * b.im, self.re * b.im + self.im * b.re)

    __rmul__ = __mul__

    def __pow__(self, k):
        r = GSy(1)
        for _ in range(k):
            r = r * self
        return r

    def is_zero(self):
        return self.re.is_zero() and self.im.is_zero()


class QP:
    """exact polynomial with Fraction coefficients in the variables (lam3, d, P, Q) (dict exponent tuple -> coefficient)."""
    __slots__ = ('c',)

    def __init__(self, c):
        self.c = {k: v for k, v in c.items() if v}

    @staticmethod
    def var(i):
        k = [0, 0, 0, 0]
        k[i] = 1
        return QP({tuple(k): Fraction(1)})

    @staticmethod
    def of(x):
        return QP({(0, 0, 0, 0): Fraction(x)})

    def __add__(self, b):
        b = b if isinstance(b, QP) else QP.of(b)
        r = dict(self.c)
        for k, v in b.c.items():
            r[k] = r.get(k, 0) + v
        return QP(r)

    __radd__ = __add__

    def __neg__(self):
        return QP({k: -v for k, v in self.c.items()})

    def __sub__(self, b):
        return self + (-(b if isinstance(b, QP) else QP.of(b)))

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, QP):
            return QP({k: v * b for k, v in self.c.items()})
        r = {}
        for k1, v1 in self.c.items():
            for k2, v2 in b.c.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                r[k] = r.get(k, 0) + v1 * v2
        return QP(r)

    __rmul__ = __mul__

    def shr(self, k):
        return QP({kk: v / (1 << k) for kk, v in self.c.items()})

    def is_zero(self):
        return not self.c


def mono_inv(x):
    """inverse of a Laurent monomial with coefficient +-1 (exact)."""
    need(len(x.n) == 1, 'mono_inv of a non-monomial')
    (k, c), = x.n.items()
    need(c in (1, -1), 'mono_inv coefficient')
    return Sy({2 * BIASKEY - k: c})



# ============================================================================================ base map
def s_ends(qa, qb, qk):
    """ends of the s range (s = q^4) over 2^k: q box (qa, qb, qk), or directly s in [qa, qb] / 2^-qk when qk < 0 (exact halves of a box in s)"""
    return (qa, qb, -qk) if qk < 0 else (qa ** 4, qb ** 4, 4 * qk)


def box_specs(box):
    """(ea, eb, ek), (qa, qb, qk), (vc, vh, vk): e in [ea, eb]/2^ek, q in [qa, qb]/2^qk (models in s = q^4),
    v = (vc + vh t2)/2^vk."""
    (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = [tuple(int(x) for x in p) for p in box[:3]]
    need(0 < ea < eb and 0 <= qa < qb and vh > 0 and abs(vc) + vh <= (1 << vk), 'bad box ranges')
    return (ea, eb, ek), (qa, qb, qk), (vc, vh, vk)


def pm_div(x, k):
    """x/k for a positive integer k: floor rounding of every coefficient, error accounted (n coefficients)."""
    R = x.R
    return PM(R, [v // k for v in x.re], [v // k for v in x.im], -((-x.e) // k) + R.n)


def angle_polys(v, div):
    """S(v), C(v) of dc007714 and the base-map inputs Pv = -(4/3) S, Qv = (4/3) C (div(y, 3) = y/3, exact on QP)."""
    v2 = v * v
    v4 = v2 * v2
    S = (v * (402 - 165 * v2 + 19 * v4)).shr(8)          # v (201/128 - 165/256 v^2 + 19/256 v^4)
    C = ((1 - v2) * (256 - 55 * v2)).shr(8)               # (1 - v^2)(1 - 55/256 v^2)
    Pv = -div(4 * S, 3)
    Qv = div(4 * C, 3)
    return S, C, Pv, Qv


def base_formulas(m1, G, Pv, Qv):
    """masses, t, T = t^3, tau3, Re and Im of Fn and kTn = t^3 kapT(t) from m1 = e G, G, Pv, Qv (ring operations and shr
    only: run on polynomial models and, in part A4, on exact rational polynomials)."""
    dl = -(G * Pv)                        # m2 - m3 = (4/3) G S
    s = (1 - m1).shr(1)
    hdl = dl.shr(1)
    m2 = s + hdl
    m3 = s - hdl
    tau = -(G * Qv)                       # t - 1 = -(4/3) G C
    t = tau + 1
    G2 = G * G
    tau3 = 3 * (G * (Qv * Qv)) - 3 * Qv - G2 * (Qv * Qv * Qv)
    T = 1 + G * tau3
    s2 = s * s
    dl2 = dl * dl
    Fn_re = (2 * (s2 * s) + (3 * (s * dl2)).shr(1)) * (tau3 * (T + 1))
    Fn_im = 2 * (T * (Pv * (3 * s2 + dl2.shr(2))))
    t2 = t * t
    kTn = T + (t2 + 1) * (t2 + 1) * (t2 + 1)
    return dict(m1=m1, m2=m2, m3=m3, t=t, T=T, tau3=tau3, Fn_re=Fn_re, Fn_im=Fn_im, kTn=kTn, s=s, dl=dl)


def base_models(R, box):
    P = R.P
    (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = box_specs(box)
    one = 1 << P

    def dy(num, k):
        need(k <= P and (num << P) % (1 << k) == 0, 'box constant not dyadic at this precision')
        return (num << P) >> k

    def lin(c0, c1, var):
        re = [0] * R.n
        re[0] = c0
        key = [0, 0, 0]
        key[var] = 1
        re[R.idx[tuple(key)]] = c1
        return PM(R, re, [0] * R.n, 0)
    e = lin(dy(ea + eb, ek + 1), dy(eb - ea, ek + 1), 0)
    sa, sb, sk = s_ends(qa, qb, qk)
    s = lin(dy(sa + sb, sk + 1), dy(sb - sa, sk + 1), 1)     # s = q^4
    v = lin(dy(vc, vk), dy(vh, vk), 2)
    S, C, Pv, Qv = angle_polys(v, pm_div)
    e2 = e * e
    e3 = e2 * e
    s2 = s * s
    G = e3 * (s2 * s)
    m1 = e * G
    f = base_formulas(m1, G, Pv, Qv)
    f['Tp'] = f['T'] + R.const(0, one)
    f['Tm'] = f['T'] - R.const(0, one)
    f['Fn'] = f['Fn_re'] + f['Fn_im'].mulI()
    f.update(e=e, s=s, v=v, S=S, C=C, Pv=Pv, Qv=Qv, e2=e2, e3=e3, s2=s2, G=G, iu=R.const(0, one))
    return f


# ============================================================================================ u-rows and charts
def _ucache(B):
    if 'k0' not in B:
        Tp, Tm, m2, G = B['Tp'], B['Tm'], B['m2'], B['G']
        B['k0'] = (m2 * G) * (Tp * Tp)
        B['k1'] = 2 * ((m2 * m2) * (Tm * Tp))
        B['k3'] = m2 * Tm
        B['k4'] = G * Tp


def qrow(B, U2):
    """Q' = Tp^2 Q = Fn U2^2 + 2 m2^2 Tm Tp U2 + m2 G Tp^2 + e^3 U2^2 (m2 Tm U2 + G Tp)^2 (U2 a PM or Jet)."""
    _ucache(B)
    U2s = U2 * U2
    inner = U2 * B['k3'] + B['k4']
    return U2s * B['Fn'] + U2 * B['k1'] + B['k0'] + (U2s * (inner * inner)) * B['e3']


def u3_of(B, U2):
    """U3 = -(G Tp + m2 Tm U2)/(m3 Tp) (the A row)."""
    _ucache(B)
    if 'im3Tp' not in B:
        B['im3Tp'] = B['m3'].R.recip(B['m3'] * B['Tp'])
    return -((B['k4'] + U2 * B['k3']) * B['im3Tp'])


def hr_v3(B, U2):
    """V3 = (U3 - i U2)/G = -(Tp + U2 (tau3 (m2 + i m3) - (1 - i) Pv))/(m3 Tp) (identity in part A9)."""
    if 'im3Tp' not in B:
        B['im3Tp'] = B['m3'].R.recip(B['m3'] * B['Tp'])
    iu = B['iu']
    return -((B['Tp'] + U2 * (B['tau3'] * (B['m2'] + iu * B['m3']) - (1 - iu) * B['Pv'])) * B['im3Tp'])


def hr_vars(B, U2, Z, V3=None):
    X, Yp, C12, C13, C23 = Z
    return dict(e=B['e'], G=B['G'], m3=B['m3'], P=B['Pv'], U2=U2, V3=hr_v3(B, U2) if V3 is None else V3, X=X, Yp=Yp,
                C12=C12, C13=C13, C23=C23, iu=B['iu'])


OAN_X0 = {'OaNp': 1, 'OaNm': -1}


def oan_vars(B, U2, Z, X0, V3=None):
    Xp, Yp, C12, C13, C23 = Z
    return dict(e=B['e'], G=B['G'], m3=B['m3'], P=B['Pv'], U2=U2, V3=hr_v3(B, U2) if V3 is None else V3, Xp=Xp, Yp=Yp,
                C12=C12, C13=C13, C23=C23, iu=B['iu'], X0=X0)


def hx_vars(B, U2, Z, V3=None):
    """chart HX objects for fam_hx_v1.rows_HX (Z = Xi, Yh, C12, C13, Ch; V3 as the HR chart; masses m2v = m2)."""
    Xi, Yh, C12, C13, Ch = Z
    return dict(U2=U2, V3=hr_v3(B, U2) if V3 is None else V3, Xi=Xi, Yh=Yh, C12=C12, C13=C13, Ch=Ch, G=B['G'], e=B['e'],
                m2v=B['m2'], m3v=B['m3'], Pv=B['Pv'], iu=B['iu'])


def chart_rows_fn(ch):
    if ch == 'HX':
        return lambda B, U2, U3, Z: FH.rows_HX(hx_vars(B, U2, Z))
    if ch == 'HR':
        return lambda B, U2, U3, Z: FL.rows_HR(hr_vars(B, U2, Z))
    if ch in OAN_X0:
        x0 = OAN_X0[ch]
        return lambda B, U2, U3, Z: FO.rows_OaN(oan_vars(B, U2, Z, x0))
    if ch == 'O':
        return lambda B, U2, U3, Z: FL.rows_O(dict(e=B['e'], G=B['G'], m2=B['m2'], m3=B['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1],
                                                   C12=Z[2], C13=Z[3], C23=Z[4], Wi=Z[5]))
    if ch == 'Oa':
        return lambda B, U2, U3, Z: FL.rows_Oa(dict(e=B['e'], G=B['G'], m2=B['m2'], m3=B['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1],
                                                    C12=Z[2], C13=Z[3], C23=Z[4], Wi=Z[5]))
    if ch == 'S':
        return lambda B, U2, U3, Z: FL.rows_S(dict(e=B['e'], s=B['s'], m2=B['m2'], m3=B['m3'], U2=U2, U3=U3, X=Z[0], Y=Z[1],
                                                   C12=Z[2], C13=Z[3], C23=Z[4], Wi=Z[5]))
    raise VerifyError('unknown chart %s' % ch)


def scale_unknowns(Z, R, zs):
    out = []
    for z, s in zip(Z, zs):
        if s == 0:
            out.append(z)
        elif s > 0:
            out.append(z * (1 << s))
        else:
            out.append(z * R.const(1 << (R.P + s)))
    return out


def scale_rows(G, R, rs):
    """row i times 2^-rs_i (exact dyadic factors; products rounded with the error accounted)."""
    out = []
    for g, s in zip(G, rs):
        if s == 0:
            out.append(g)
        elif s < 0:
            out.append(g * (1 << (-s)))
        else:
            out.append(g * R.const(1 << (R.P - s)))
    return out


def scaled_rows_fn(rows_fn, R, zs, rs=None):
    """chart rows in the scaled unknowns Z' (Z = 2^zs Z') and scaled rows 2^-rs G (data fields zscale, rscale)."""
    rs = rs or [0] * len(zs)
    if not any(zs) and not any(rs):
        return rows_fn
    return lambda B, U2, U3, Z: scale_rows(rows_fn(B, U2, U3, scale_unknowns(Z, R, zs)), R, rs)


# ============================================================================================ kills
def kill_quantities(ch, B, U2, U3, Z, inv=None, V3=None):
    """O: M5, L0 = L0x, num unscaled (1/w = Wi); S: M5 = delta^3 M5, L0x = delta L0, num = delta num (delta = e s > 0,
    1/w = delta^3 Wi), so the
    returned M5, L0, num have the zero sets and the sign of Im of the raw quantities; K3 = t^3 (kapT L0 - num),
    K3f = t^3 (-kapT L0 - num); HR: M5 = -B1/A1 + Nk/Dk (L1 = (A1 + w B1)/G^3, B1 != 0 and A1 != 0 on the tube)."""
    if inv is None:
        inv = U2.R.recip
    if ch == 'Oa':
        A = B['e2'] * (U2 * U2)
        A3 = A * A * A
        X, Y, C12, C13, C23, Wi = Z
        return kill_quantities('O', B, U2, U3, [A * X, A * Y, A * C12, A * C13, A * C23, A3 * Wi], inv)
    if ch == 'HR':
        A1, B1, Nk, Dk = FL.kill_HR(hr_vars(B, U2, Z))
        return dict(M5=-(B1 * inv(A1)) + Nk * inv(Dk), A1=A1, B1=B1)
    if ch in OAN_X0:
        # K3 = G K3res, K3f = G K3fres: the returned K3, K3f are K3res, K3fres (L0x = G L0h/XYb, num = G numh)
        L0h, numh, XYb, A1, B1, Nk, Dk = FO.kill_OaN(oan_vars(B, U2, Z, OAN_X0[ch], V3))
        L0 = L0h * inv(XYb)
        K3 = B['kTn'] * L0 - B['T'] * numh
        K3f = -(B['kTn'] * L0) - B['T'] * numh
        return dict(M5=-(B1 * inv(A1)) + Nk * inv(Dk), L0=L0, num=numh, K3=K3, K3f=K3f, A1=A1, B1=B1, XYb=XYb)
    X, Y, C12, C13, C23, Wi = Z
    m2, m3, e2 = B['m2'], B['m3'], B['e2']
    a = e2 * (U2 * U2)
    b = e2 * (U3 * U3)
    ia, ib = inv(a), inv(b)
    t2 = m2 * (C12 * C12 * C12)
    t3 = m3 * (C13 * C13 * C13)
    M5 = Wi - t2 - t3 + t2 * ia + t3 * ib
    if ch == 'O':
        L0 = t2 * (a * inv(X * X) - ia) + t3 * (b * inv(Y * Y) - ib)
        num = B['e'] * B['G'] + m2 * (a * X) + m3 * (b * Y)
    elif ch == 'S':
        L0 = e2 * (t2 * ((U2 * U2) * inv(X * X)) + t3 * ((U3 * U3) * inv(Y * Y))) - B['s2'] * (t2 * inv(U2 * U2) + t3 * inv(U3 * U3))
        num = B['e3'] * B['s2'] + e2 * (m2 * ((U2 * U2) * X) + m3 * ((U3 * U3) * Y))
    else:
        raise VerifyError('no kill for chart %s' % ch)
    K3 = B['kTn'] * L0 - B['T'] * num
    K3f = -(B['kTn'] * L0) - B['T'] * num
    return dict(M5=M5, L0=L0, num=num, K3=K3, K3f=K3f)


def absmin(x):
    """lower bound of |x| on the polydisc (units 2^-P)."""
    return isqrt(x.re[0] ** 2 + x.im[0] ** 2) - x._tail_abs() - x.e


# ============================================================================================ Krawczyk
def kraw_u2(R, B, Zc, r, y):
    one = R.const(1 << R.P)
    b = (y * qrow(B, Zc)).sup()
    J = qrow(B, Jet(Zc.widen(r), {0: one}))
    M = (one - y * J.d[0]).sup()
    return b, M


def kraw_fibre(R, B, U2, U3, Zc, rad, Y, rows_fn):
    one = R.const(1 << R.P)
    n = len(Zc)
    Gc = rows_fn(B, U2, U3, Zc)
    Zt = [Jet(Zc[j].widen(rad[j]), {j: one}) for j in range(n)]
    Gj = rows_fn(B, U2, U3, Zt)
    need(len(Gc) == n and len(Gj) == n, 'row count differs from the number of fibre unknowns')
    bvec, Mb = [], []
    for i in range(n):
        acc = None
        for k in range(n):
            t = Y[i][k] * Gc[k]
            acc = t if acc is None else acc + t
        bvec.append(acc.sup())
        rowb = []
        for j in range(n):
            acc = None
            for k in range(n):
                if j in Gj[k].d:
                    t = Y[i][k] * Gj[k].d[j]
                    acc = t if acc is None else acc + t
            ent = (-acc).addc(1) if i == j else -acc
            rowb.append(ent.sup())
        Mb.append(rowb)
    return bvec, Mb


def check_class(R, B, name, cd, log):
    P = R.P
    t0 = time.time()
    n0 = R.nmul
    ch = cd['chart']
    need(ch in ('O', 'S', 'HR', 'Oa', 'OaNp', 'OaNm'), 'unknown chart')
    Zu = load_pm(R, cd['U2'])
    yu = load_pm(R, cd['yU2'])
    ru = int(cd['rU2'])
    need(ru > 0, 'U2 radius not positive')
    b, M = kraw_u2(R, B, Zu, ru, yu)
    lhs = (b << P) + M * ru
    need(lhs < (ru << P), '%s: U2 Krawczyk fails' % name)
    rfl = int(cd.get('rfat_log2', RFAT_LOG2))
    need(6 <= rfl <= 20, 'fat radius exponent out of range')
    rfat = 1 << (P - rfl)
    need(rfat > ru, 'fat radius not larger')
    bf, Mf = kraw_u2(R, B, Zu, rfat, yu)
    need((bf << P) + Mf * rfat < (rfat << P), '%s: U2 fat-tube Krawczyk fails' % name)
    log('%s B U2: radius %s, |y Q| %s, |1 - y Q_U| %s (fat 2^-%d: %s), ratio %.3f'
        % (name, fmt(ru, P, 3), fmt(b, P, 3), fmt(M, P, 3), rfl, fmt(Mf, P, 3), lhs / (ru << P)))
    U2t = Zu.widen(ru)
    U3t = u3_of(B, U2t)
    n = 5 if ch in ('HR', 'OaNp', 'OaNm') else 6
    Zc = [load_pm(R, c) for c in cd['Zc']]
    need(len(Zc) == n, 'number of fibre centres')
    rad = [int(v) for v in cd['r']]
    need(len(rad) == n and all(v > 0 for v in rad), 'radius not positive')
    Yp = [[load_pm(R, cd['Y'][i][j]) for j in range(n)] for i in range(n)]
    zs = [int(v) for v in cd.get('zscale', [0] * n)]
    need(len(zs) == n and all(abs(v) <= 24 for v in zs), 'bad zscale')
    rs = [int(v) for v in cd.get('rscale', [0] * n)]
    need(len(rs) == n and all(abs(v) <= 100 and v < R.P for v in rs), 'bad rscale')
    rows_fn = scaled_rows_fn(chart_rows_fn(ch), R, zs, rs)
    bvec, Mb = kraw_fibre(R, B, U2t, U3t, Zc, rad, Yp, rows_fn)
    worst = 0
    for i in range(n):
        lhs = (bvec[i] << P) + sum(Mb[i][j] * rad[j] for j in range(n))
        need(lhs < (rad[i] << P), '%s: fibre Krawczyk row %d fails' % (name, i))
        worst = max(worst, lhs / (rad[i] << P))
    log('%s B fibre Krawczyk: PASS, max ratio %.3f, radii %s, max |Y G| %s, max |I - Y J| row sum %s'
        % (name, worst, ' '.join(fmt(v, P, 3) for v in rad), fmt(max(bvec), P, 3), fmt(max(sum(r_) for r_ in Mb), P, 3)))
    rf = [rfat] * n
    need(all(rf[j] > rad[j] for j in range(n)), 'fat tube not larger')
    bvec, Mb = kraw_fibre(R, B, U2t, U3t, Zc, rf, Yp, rows_fn)
    worstf = 0
    for i in range(n):
        lhs = (bvec[i] << P) + sum(Mb[i][j] * rf[j] for j in range(n))
        need(lhs < (rf[i] << P), '%s: fat-tube fibre Krawczyk row %d fails' % (name, i))
        worstf = max(worstf, lhs / (rf[i] << P))
    log('%s B fat tube (U2 and fibre radius 2^-%d): unique zero, max ratio %.3f' % (name, rfl, worstf))
    Zt = scale_unknowns([Zc[j].widen(rad[j]) for j in range(n)], R, zs)
    if ch == 'Oa':
        alo = absmin(B['e2'] * (U2t * U2t))
        need(alo > 0, '%s: A = e^2 U2^2 not bounded away from 0' % name)
    if ch in ('O', 'S', 'Oa'):
        wlo = absmin(Zt[5])
        need(wlo > 0, '%s: Wi not bounded away from 0 on the tube' % name)
        log('%s B |Wi| >= %s on the tube, so w = 1/Wi is finite (zeros of the Wi rows with Wi != 0 are the zeros of the raw rows)'
            % (name, fmt(wlo, P, 3)))
    q = kill_quantities(ch, B, U2t, U3t, Zt)
    if ch in OAN_X0:
        a1, b1, xyb = absmin(q['A1']), absmin(q['B1']), absmin(q['XYb'])
        need(a1 > 0 and b1 > 0 and xyb > 0, '%s: A1, B1 or XYb not bounded away from 0' % name)
        log('%s B |A1| >= %s, |B1| >= %s, |XYb| >= %s on the tube, so w = -A1/B1 is finite and nonzero and L0x = G L0h/XYb'
            % (name, fmt(a1, P, 3), fmt(b1, P, 3), fmt(xyb, P, 3)))
    kind = cd['kind']
    M5 = q['M5']
    absM5lo = absmin(M5)
    if kind == 'NONE':
        log('%s C kill OPEN: tube only, no kill certified (M5 in [%s, %s] + i [%s, %s]; data note: %s)'
            % (name, fmt(M5.re_lo(), P), fmt(M5.re_hi(), P), fmt(M5.im_lo(), P), fmt(M5.im_hi(), P),
               str(cd.get('open_reason', '-'))[:200]))
        log('%s: %d model products, %.1f s' % (name, R.nmul - n0, time.time() - t0))
        return 'OPEN'
    if kind == 'T1':
        if 'M_kill' in MUT:
            absM5lo = -abs(absM5lo)
        need(9000 * absM5lo > (1 << P), '%s: |M5| not above delta/9 = 1/9000' % name)
        extra = ''
        if ch == 'HR':
            a1, b1 = absmin(q['A1']), absmin(q['B1'])
            need(a1 > 0 and b1 > 0, '%s: A1 or B1 not bounded away from 0' % name)
            extra = ' (|A1| >= %s, |B1| >= %s, so w = -A1/B1 is finite and nonzero)' % (fmt(a1, P, 3), fmt(b1, P, 3))
        log('%s C kill T1 (not light): |M5| >= %s > 1/9000%s' % (name, fmt(absM5lo, P), extra))
        log('%s: %d model products, %.1f s' % (name, R.nmul - n0, time.time() - t0))
        return True
    c3 = cd.get('c3', [-(1 << 20), 0])
    c3f = cd.get('c3f', [1 << 20, 0])
    need(all(isinstance(v, int) and abs(v) <= (1 << 24) for v in c3 + c3f), 'bad kill directions')
    kp = int(cd.get('kpow', 0))
    need(-8 <= kp <= 8, 'bad kpow')
    K3, K3f = q['K3'], q['K3f']
    if kp:
        # A = e^2 U2^2 != 0 on the tube (R.recip certifies |1 - A h| < 1/2), so K3 A^-kp != 0 iff K3 != 0
        A = B['e2'] * (U2t * U2t)
        Ap = R.recip(A) if kp > 0 else A
        mult = Ap
        for _ in range(abs(kp) - 1):
            mult = mult * Ap
        K3, K3f = K3 * mult, K3f * mult
    klo = R.mul(K3, R.const(c3[0] << (P - 20), -(c3[1] << (P - 20)))).re_lo_real()
    kflo = R.mul(K3f, R.const(c3f[0] << (P - 20), -(c3f[1] << (P - 20)))).re_lo_real()
    if 'M_kill' in MUT:
        klo, kflo = -abs(klo), -abs(kflo)
    kpass = klo > 0 and kflo > 0
    im = M5.im_absmin_real()
    t2pass = im > 0 and 'M_kill' not in MUT
    log('%s C kills (real base points): K form %s (Re(conj(c) t^3 K3 A^-%d) >= %s with c = %s, Re(conj(cf) t^3 K3f A^-%d) >= %s '
        'with cf = %s); T2 %s (|Im M5| >= %s); M5 in [%s, %s] + i [%s, %s], |M5| >= %s'
        % (name, 'PASS' if kpass else 'fails', kp, fmt(klo, P), '%.4f%+.4fi' % (c3[0] / 2.0**20, c3[1] / 2.0**20), kp,
           fmt(kflo, P),
           '%.4f%+.4fi' % (c3f[0] / 2.0**20, c3f[1] / 2.0**20), 'PASS' if t2pass else 'fails', fmt(im, P),
           fmt(M5.re_lo(), P), fmt(M5.re_hi(), P), fmt(M5.im_lo(), P), fmt(M5.im_hi(), P), fmt(absM5lo, P)))
    if kind == 'K':
        need(kpass, '%s: K form fails' % name)
    elif kind == 'T2':
        need(t2pass, '%s: T2 fails' % name)
    else:
        need(kind == 'KT' and (kpass or t2pass), '%s: no kill holds on the tube' % name)
    log('%s: %d model products, %.1f s' % (name, R.nmul - n0, time.time() - t0))
    return True


# ============================================================================================ part A: exact identities
def raw_rows_sym(m1, m2, m3, zz2, u2, u3, x, y, c12, c13, c23, w):
    """eqA, eqB, r12, r13, r23, G u2^2 u3^2, L1,
    L2 u2^2 u3^2 y^2 and Kp u2^2 y^2."""
    u2s, u3s, xs, ys = u2 * u2, u3 * u3, x * x, y * y
    c12c, c13c, c23c = c12 * c12 * c12, c13 * c13 * c13, c23 * c23 * c23
    eqA = m1 + m2 * zz2 * u2 + m3 * u3
    eqB = m1 * u2s * u3s + m2 * u3s + m3 * u2s
    r12 = c12 * c12 * (u2s - 1) * (xs - u2s) - u2s * xs
    r13 = c13 * c13 * (u3s - 1) * (ys - u3s) - u3s * ys
    r23 = c23 * c23 * (u3s - u2s) * (u2s * ys - u3s * xs) - u2s * u3s * xs * ys
    Gc = m1 * u2s * u3s + m2 * xs * x * u3s + m3 * ys * y * u2s
    L1 = u2s * u3s * (1 - xs * x) + w * (m1 * c12c * u2s * u3s * (u2s - 1) + m2 * c12c * u3s * xs * x * (u2s - 1)
                                         + m3 * c13c * u2s * xs * x * (u3s - 1) + m3 * c23c * u2s * (u2s - u3s))
    u2q, u3q, xc = u2s * u2s, u3s * u3s, xs * x
    B2 = -(-c12c * m1 * u2q * u3s * ys + c12c * m1 * u2s * u3s * xs * ys + c12c * m2 * u2q * u3s * xc * ys
           - c12c * m2 * u2q * u3s * ys - c12c * m2 * u2s * u3s * xc * ys + c12c * m2 * u3s * xs * ys
           + c13c * m3 * u2q * u3s * xc * ys - c13c * m3 * u2q * xc * ys - c13c * m3 * u2s * u3q * xs
           + c13c * m3 * u2s * xs * ys - c23c * m3 * u2q * u3s * ys + c23c * m3 * u2s * u3q * xs)
    L2c = -u2s * (1 - xc) * (u2s * u3s * ys) + w * B2
    Kpc = (c12c * u3s * ys * (m1 * u2s + m2) * (u2q - xs) + m3 * c13c * u2s * xs * (u3q - ys)
           + m3 * c23c * u2s * (u2q * ys - u3q * xs))
    return dict(eqA=eqA, eqB=eqB, r12=r12, r13=r13, r23=r23, Gc=Gc, L1=L1, L2c=L2c, Kpc=Kpc)


def lmono(name, k):
    return Sy.sym(name, k) if k >= 0 else mono_inv(Sy.sym(name, -k))


def symbolic_checks(log):
    S = Sy.sym
    e, s = S('e'), S('s')
    G = e ** 3 * s ** 3
    m2, m3, zz2, F, kT = S('m2'), S('m3'), S('zz2'), S('F'), S('kT')
    U2, U3, X, Y, C12, C13, C23, W = [S(nm) for nm in ('U2', 'U3', 'X', 'Y', 'C12', 'C13', 'C23', 'W')]
    Wi = S('Wi')
    m1 = e * G
    dl = e * s
    iG = mono_inv(G)
    names = ('r12', 'r13', 'r23', 'Gc', 'L1', 'L2c')
    Am = e * e * U2 * U2
    WTS = {'O': (Sy.of(1),) * 5 + (mono_inv(Wi),), 'S': (dl, dl, dl, dl, dl, mono_inv(dl ** 3 * Wi)),
           'Oa': (Am,) * 5 + (mono_inv(Am ** 3 * Wi),)}
    for ch in ('O', 'S', 'Oa'):
        wx, wy, w12, w13, w23, w = WTS[ch]
        raw = raw_rows_sym(m1, m2, m3, zz2, e * U2, e * U3, wx * X, wy * Y, w12 * C12, w13 * C13, w23 * C23, w)
        V = dict(e=e, G=G, s=s, m2=m2, m3=m3, U2=U2, U3=U3, X=X, Y=Y, C12=C12, C13=C13, C23=C23, Wi=Wi)
        rows = getattr(FL, 'rows_' + ch)(V)
        for k, nm in enumerate(names):
            ld = getattr(FL, 'LEADS_' + ch)[k]
            i, j = ld[0], ld[1]
            mono = lmono('e', i) * (lmono('s', j) if ch == 'S' else G ** j)
            if ch == 'Oa':
                mono = mono * lmono('U2', ld[2])
            mult = Wi if nm in ('L1', 'L2c') else Sy.of(1)
            need((raw[nm] * mult - mono * rows[k]).is_zero(), 'A1 chart %s row %s' % (ch, nm))
    log('A1 raw rows r12, r13, r23, G u2^2 u3^2, Wi L1, Wi L2 u2^2 u3^2 y^2 = e^i G^j (chart O) or e^i s^j (chart S, s = q^4) x '
        'emitted rows (1/w = Wi in O, delta^3 Wi in S; chart Oa: x.. = A (.), 1/w = A^3 Wi, A = e^2 U2^2, monomial e^i G^j U2^k), '
        'leads O %s, S %s, Oa %s: exact' % (FL.LEADS_O, FL.LEADS_S, FL.LEADS_Oa))
    # A2 u-row identity
    raw = raw_rows_sym(m1, m2, m3, zz2, e * U2, e * U3, X, Y, C12, C13, C23, W)
    need((raw['eqA'] - e * (G + m2 * zz2 * U2 + m3 * U3)).is_zero(), 'A2 eqA')
    A_s = G + m2 * zz2 * U2 + m3 * U3
    eB_s = raw['eqB'] * mono_inv(e * e)
    cof = (e ** 3 * G * U2 * U2 + m2) * (m3 * U3 - m2 * zz2 * U2 - G)
    Qs = (m2 ** 3 * zz2 * zz2 + m3 ** 3) * iG * U2 * U2 + 2 * m2 * m2 * zz2 * U2 + m2 * G + e ** 3 * U2 * U2 * (m2 * zz2 * U2 + G) ** 2
    need((m3 * m3 * eB_s - G * Qs - cof * A_s).is_zero(), 'A2 u-row identity')
    log('A2 eqA = e (G + m2 zz2 U2 + m3 U3), m3^2 eqB/e^2 = G Q + (e^3 G U2^2 + m2)(m3 U3 - m2 zz2 U2 - G) A_s with '
        'G F = m2^3 zz2^2 + m3^3: exact')
    # A3 kill identities: raw M5, L0x, num versus the chart forms (O unscaled, S scaled by delta^3, delta, delta)
    code_checks(log)
    # A4 base map code on exact rationals
    base_identity_check()
    log('A4 base_formulas and angle_polys (the model code of the base map) on exact rationals: m1 + m2 + m3 = 1, '
        'm2 - m3 = (4/3) G S(v), t - 1 = -(4/3) G C(v), m2^3 (T - i)^2 + m3^3 (T + i)^2 = G Fn, T - 1 = G tau3, kTn = t^3 kapT: exact')
    # A5 homogeneity
    sS = S('sS')
    raw0 = raw_rows_sym(m1, m2, m3, zz2, e * U2, e * U3, X, Y, C12, C13, C23, W)
    raw_s = raw_rows_sym(sS * m1, sS * m2, sS * m3, zz2, e * U2, e * U3, X, Y, C12, C13, C23, W * mono_inv(sS))
    for nm, k in (('eqA', 1), ('eqB', 1), ('Gc', 1), ('r12', 0), ('r13', 0), ('r23', 0), ('L1', 0), ('L2c', 0)):
        need((raw_s[nm] - (sS ** k) * raw0[nm]).is_zero(), 'A5 homogeneity %s' % nm)
    log('A5 raw rows homogeneous under (m1, m2, m3, w) -> (s m1, s m2, s m3, w/s): exact')
    hr_checks(log)
    oan_checks(log)


def code_checks(log):
    """A3 and A6: model code (qrow, u3_of, kill_quantities) on exact Laurent polynomials."""
    S = Sy.sym
    e, s = S('e'), S('s')
    G = e ** 3 * s ** 3
    m2, m3, Tp, Tm, Fn, T, kT = S('m2'), S('m3'), S('Tp'), S('Tm'), S('Fn'), S('T'), S('kT')
    U2, U3, X, Y, C12, C13, C23, Wi = [S(nm) for nm in ('U2', 'U3', 'X', 'Y', 'C12', 'C13', 'C23', 'Wi')]
    zz2 = Tm * mono_inv(Tp)
    Bs = dict(e=e, s=s, G=G, e2=e * e, e3=e ** 3, s2=s * s, m2=m2, m3=m3, Tp=Tp, Tm=Tm, Fn=Fn, T=T, kTn=T * kT,
              im3Tp=mono_inv(m3 * Tp))
    F = Fn * mono_inv(Tp * Tp)
    Qref = F * U2 * U2 + 2 * m2 * m2 * zz2 * U2 + m2 * G + e ** 3 * U2 * U2 * (m2 * zz2 * U2 + G) ** 2
    need((qrow(Bs, U2) - Tp * Tp * Qref).is_zero(), 'A6 qrow')
    U3c = u3_of(Bs, U2)
    need((G + m2 * zz2 * U2 + m3 * U3c).is_zero(), 'A6 u3_of solves A')
    m1 = e * G
    dl = e * s
    for ch, (wc, ww, sM, sL) in (('O', (Sy.of(1), Sy.of(1), Sy.of(1), Sy.of(1))),
                                 ('S', (dl, mono_inv(dl ** 3), dl ** 3, dl))):
        x, y, c12, c13, w = wc * X, wc * Y, wc * C12, wc * C13, ww * mono_inv(Wi)
        u2, u3 = e * U2, e * U3
        u2s, u3s = u2 * u2, u3 * u3
        M5raw = mono_inv(w) - m2 * c12 ** 3 * (u2s - 1) * mono_inv(u2s) - m3 * c13 ** 3 * (u3s - 1) * mono_inv(u3s)
        L0raw = m2 * c12 ** 3 * (u2s * mono_inv(x * x) - mono_inv(u2s)) + m3 * c13 ** 3 * (u3s * mono_inv(y * y) - mono_inv(u3s))
        numraw = m1 + m2 * u2s * x + m3 * u3s * y
        L0u0 = mono_inv(w) - M5raw - m2 * c12 ** 3 - m3 * c13 ** 3 + m2 * c12 ** 3 * u2s * mono_inv(x * x) + m3 * c13 ** 3 * u3s * mono_inv(y * y)
        need((L0u0 - L0raw).is_zero(), 'A3 L0 of U0V1 at m5 = M5 equals L0x (%s)' % ch)
        kq = kill_quantities(ch, Bs, U2, U3, [X, Y, C12, C13, C23, Wi], inv=mono_inv)
        need((M5raw - sM * kq['M5']).is_zero(), 'A3 M5 %s' % ch)
        need((L0raw - sL * kq['L0']).is_zero(), 'A3 L0x %s' % ch)
        need((numraw - sL * kq['num']).is_zero(), 'A3 num %s' % ch)
        need((kq['K3'] - T * (kT * kq['L0'] - kq['num'])).is_zero() and (kq['K3f'] - T * (-(kT * kq['L0']) - kq['num'])).is_zero(),
             'A6 K3 %s' % ch)
    Am = e * e * U2 * U2
    x, y, c12, c13, w = Am * X, Am * Y, Am * C12, Am * C13, mono_inv(Am ** 3 * Wi)
    u2s, u3s = (e * U2) ** 2, (e * U3) ** 2
    M5raw = mono_inv(w) - m2 * c12 ** 3 * (u2s - 1) * mono_inv(u2s) - m3 * c13 ** 3 * (u3s - 1) * mono_inv(u3s)
    L0raw = m2 * c12 ** 3 * (u2s * mono_inv(x * x) - mono_inv(u2s)) + m3 * c13 ** 3 * (u3s * mono_inv(y * y) - mono_inv(u3s))
    numraw = m1 + m2 * u2s * x + m3 * u3s * y
    kq = kill_quantities('Oa', Bs, U2, U3, [X, Y, C12, C13, C23, Wi], inv=mono_inv)
    need((M5raw - kq['M5']).is_zero() and (L0raw - kq['L0']).is_zero() and (numraw - kq['num']).is_zero(), 'A3 Oa kill forms')
    log('A3 U0V1 L0 at m5 = M5 equals L0x; chart O: M5, L0x, num = the coded M5, L0, num; chart Oa: the same raw forms '
        'from the mapped unknowns (A X, .., A^3 Wi); chart S: M5 = delta^3 M5, '
        'L0x = delta L0, num = delta num (delta = e s); K3 = t^3 (kapT L0 - num), K3f = t^3 (-kapT L0 - num): exact')
    log('A6 the model code (qrow, u3_of, kill_quantities) on exact Laurent polynomials equals the chart forms of A2, A3: exact')


def base_identity_check():
    """A4 on base_formulas and angle_polys with exact rational polynomials in (e3q12 = G, m1, v) (QP variables)."""
    Gv, v, ev = QP.var(0), QP.var(1), QP.var(2)
    S, C, Pv, Qv = angle_polys(v, lambda y, k: y * Fraction(1, k))
    v2 = v * v
    Sref = v * (QP.of(Fraction(201, 128)) - v2 * Fraction(165, 256) + (v2 * v2) * Fraction(19, 256))
    Cref = (1 - v2) * (1 - v2 * Fraction(55, 256))
    need((S - Sref).is_zero() and (C - Cref).is_zero(), 'A4 S, C')
    need((Pv + S * Fraction(4, 3)).is_zero() and (Qv - C * Fraction(4, 3)).is_zero(), 'A4 Pv, Qv')
    m1 = ev * Gv
    f = base_formulas(m1, Gv, Pv, Qv)
    m2, m3, t, T = f['m2'], f['m3'], f['t'], f['T']
    need((m1 + m2 + m3 - 1).is_zero(), 'A4 mass sum')
    need((m2 - m3 - Gv * S * Fraction(4, 3)).is_zero() and (t - 1 + Gv * C * Fraction(4, 3)).is_zero(), 'A4 base map')
    need((T - t * t * t).is_zero() and (T - 1 - Gv * f['tau3']).is_zero(), 'A4 T and tau3')
    m2c, m3c = m2 * m2 * m2, m3 * m3 * m3
    need(((m2c + m3c) * (T * T - 1) - Gv * f['Fn_re']).is_zero(), 'A4 Re Fn')
    need((2 * T * (m3c - m2c) - Gv * f['Fn_im']).is_zero(), 'A4 Im Fn')
    tt = Sy.sym('kT')
    ti = Sy.sym('kT', -1)
    need((tt ** 3 * (1 + (tt + ti) ** 3) - (tt ** 3 + (tt * tt + 1) ** 3)).is_zero(), 'A4 kapT')
    need((f['kTn'] - (T + (t * t + 1) * (t * t + 1) * (t * t + 1))).is_zero(), 'A4 kTn')


def hr_checks(log):
    """A9: HR rows = raw rows in the H weights (Y = X + G Yp, m2 = m3 - G P, U3 = i U2 + G V3) times G powers, the base
    identity G V3 = U3 - i U2, the kill identities and the Kp / L2c relation (Gaussian integer Laurent polynomials)."""
    L = GSy.lift
    S = Sy.sym
    e, m3, P, U2, V3, X, Yp, C12, C13, C23, tau, W, zz2 = [
        L(S(nm)) for nm in ('e', 'm3', 'P', 'U2', 'V3', 'X', 'Yp', 'C12', 'C13', 'C23', 'tau', 'W', 'zz2')]
    iu = GSy(Sy.of(0), Sy.of(1))
    Gs = Sy.sym('e', 3) * Sy.sym('s', 3)
    G = L(Gs)
    iG = L(mono_inv(Gs))
    m1 = e * G
    m2 = m3 - G * P
    U3 = iu * U2 + G * V3
    Y = X + G * Yp
    u2, u3 = e * U2, e * U3
    x, y, c23 = X * iG, Y * iG, C23 * iG
    raw = raw_rows_sym(m1, m2, m3, zz2, u2, u3, x, y, C12, C13, c23, W)
    rawrows = [raw['r12'], raw['r13'], raw['r23'], raw['Gc'], raw['Kpc']]
    V = dict(e=e, G=G, m3=m3, P=P, U2=U2, V3=V3, X=X, Yp=Yp, C12=C12, C13=C13, C23=C23, iu=iu)
    rows = FL.rows_HR(V)
    for k, nm in enumerate(('R12', 'R13', 'R23', 'Gc', 'Kp')):
        mult, ex = FL.LEADS_HR[k]
        need((rawrows[k] * (G ** mult) - (G ** ex) * rows[k]).is_zero(), 'A9 HR row %s' % nm)
    T = 1 + G * tau
    Tp, Tm = T + iu, T - iu
    v3num = -(Tp + U2 * (tau * (m2 + iu * m3) - (1 - iu) * P))
    need((G * v3num - (-(Tp * G + m2 * Tm * U2) - iu * m3 * Tp * U2)).is_zero(), 'A9 V3 identity')
    A1, B1, Nk, Dk = FL.kill_HR(V)
    need((raw['L1'] * (G ** 3) - (A1 + W * B1)).is_zero(), 'A9 G^3 L1 = A1 + w B1')
    u2s, u3s = u2 * u2, u3 * u3
    need((Nk + m2 * C12 * C12 * C12 * (u2s - 1) * u3s + m3 * C13 * C13 * C13 * (u3s - 1) * u2s).is_zero(), 'A9 M5 = 1/w + Nk/Dk')
    need((Dk - u2s * u3s).is_zero(), 'A9 Dk')
    need((raw['L2c'] + u2s * y * y * raw['L1'] - W * raw['Kpc']).is_zero(), 'A9 L2c + a y^2 L1 = w Kp')
    log('A9 chart HR: raw R12 G^2, R13 G^2, R23 G^4, Gc G^3, Kp G^5 = G^(0,0,0,1,1) x emitted rows (Y = X + G Yp, '
        'm2 = m3 - G P, U3 = i U2 + G V3), G V3 = U3 - i U2 for the coded V3, G^3 L1 = A1 + w B1, M5 = 1/w + Nk/Dk, '
        'L2c + u2^2 y^2 L1 = w Kp: exact')


def oan_checks(log):
    """part A for charts OaNp, OaNm (LNA's oan_checks on the verifier's Gaussian Laurent polynomials, X0 = 1 and -1)."""
    L = GSy.lift
    S = Sy.sym
    e, m3, P, U2, V3, Xp, Yp, C12, C13, C23, W, zz2, tau, kT = [
        L(S(nm)) for nm in ('e', 'm3', 'P', 'U2', 'V3', 'X', 'Yp', 'C12', 'C13', 'C23', 'W', 'zz2', 'tau', 'kT')]
    iu = GSy(Sy.of(0), Sy.of(1))
    G = L(Sy.sym('e', 3) * Sy.sym('s', 3))
    m1 = e * G
    m2 = m3 - G * P
    U3 = iu * U2 + G * V3
    A = e * e * U2 * U2
    A5 = A * A * A * A * A
    n = 0
    for X0 in (1, -1):
        X = X0 + G * Xp
        Y = X0 + G * Yp
        u2, u3 = e * U2, e * U3
        x, y, c12, c13, c23 = A * X, A * Y, A * C12, A * C13, A * C23
        raw = raw_rows_sym(m1, m2, m3, zz2, u2, u3, x, y, c12, c13, c23, W)
        Vd = dict(e=e, G=G, m3=m3, P=P, U2=U2, V3=V3, Xp=Xp, Yp=Yp, C12=C12, C13=C13, C23=C23, iu=iu, X0=X0)
        rows = FO.rows_OaN(Vd)
        for k, nm in enumerate(('r12', 'r13', 'r23', 'Gc', 'Kpc')):
            i, kk, j = FO.LEADS_OaN[k]
            need((raw[nm] - (e ** i) * (U2 ** kk) * (G ** j) * rows[k]).is_zero(), 'OaN row %s X0 %d' % (nm, X0))
            n += 1
        L0h, numh, XYb, A1, B1, Nk, Dk = FO.kill_OaN(Vd)
        u2s, u3s = u2 * u2, u3 * u3
        L0num = m2 * c12 * c12 * c12 * (u2s * u2s - x * x) * y * y * u3s + m3 * c13 * c13 * c13 * (u3s * u3s - y * y) * x * x * u2s
        need((L0num - A5 * G * L0h).is_zero(), 'OaN L0x x^2 y^2 u2^2 u3^2 = A^5 G L0h, X0 %d' % X0)
        need((x * x * y * y * u2s * u3s - A5 * XYb).is_zero(), 'OaN x^2 y^2 u2^2 u3^2 = A^5 XYb, X0 %d' % X0)
        need((m1 + m2 * u2s * x + m3 * u3s * y - G * numh).is_zero(), 'OaN num = G numh, X0 %d' % X0)
        need((raw['L1'] - (A1 + W * B1)).is_zero(), 'OaN L1 = A1 + w B1, X0 %d' % X0)
        need((Nk - (m2 * c12 * c12 * c12 * (1 - u2s) * u3s + m3 * c13 * c13 * c13 * (1 - u3s) * u2s)).is_zero(), 'OaN Nk, X0 %d' % X0)
        need((Dk - u2s * u3s).is_zero(), 'OaN Dk, X0 %d' % X0)
        need((raw['L2c'] + u2s * y * y * raw['L1'] - W * raw['Kpc']).is_zero(), 'OaN L2c + u2^2 y^2 L1 = w Kp, X0 %d' % X0)
        n += 7
        hs = [L(S('Fn')), L(S('Tm')), L(S('Tp'))]     # stand-ins for 1/XYb, 1/A1, 1/Dk in call order
        calls = []

        def inv(_v):
            calls.append(1)
            return hs[len(calls) - 1]
        T = 1 + G * tau
        Bs = dict(e=e, G=G, m3=m3, Pv=P, iu=iu, kTn=T * kT, T=T)
        kq = kill_quantities('OaNp' if X0 == 1 else 'OaNm', Bs, U2, None, [Xp, Yp, C12, C13, C23], inv=inv, V3=V3)
        need((kq['K3'] - T * (kT * L0h * hs[0] - numh)).is_zero() and (kq['K3f'] - T * (-(kT * L0h * hs[0]) - numh)).is_zero()
             and (kq['M5'] - (-(B1 * hs[1]) + Nk * hs[2])).is_zero(), 'OaN K3 code, X0 %d' % X0)
        n += 1
    T = 1 + G * tau
    Tp, Tm = T + iu, T - iu
    v3num = -(Tp + U2 * (tau * (m2 + iu * m3) - (1 - iu) * P))
    need((G * v3num - (-(Tp * G + m2 * Tm * U2) - iu * m3 * Tp * U2)).is_zero(), 'OaN V3 identity')
    n += 1
    log('A10 charts OaNp, OaNm (X0 = 1 and -1): raw r12, r13, r23, Gc, Kp u2^2 y^2 = e^i U2^k G^j x emitted rows, leads '
        '%s, L0x x^2 y^2 u2^2 u3^2 = A^5 G L0h, x^2 y^2 u2^2 u3^2 = A^5 XYb, num = G numh, L1 = A1 + w B1, Nk, Dk, '
        'L2c + u2^2 y^2 L1 = w Kp, the K3, K3f, M5 code, G V3 = U3 - i U2: exact (%d checks)' % (FO.LEADS_OaN, n))
    return n


# ============================================================================================ driver
def make_ring_base(data):
    wts = tuple(int(v) for v in data['wts'])
    N, P = int(data['N']), int(data['P'])
    need(wts == (1, 1, 1) and 2 <= N <= 64 and 40 <= P <= 400 and data.get('basis') == 'mono', 'bad ring parameters')
    R = Ring(wts, N, P, 'mono')
    B = base_models(R, data['box'])
    return R, B


def run_one(args):
    data, name = args
    R, B = make_ring_base(data)
    lines = []
    try:
        res = check_class(R, B, name, data['classes'][name], lines.append)
        return name, True, lines, res == 'OPEN'
    except VerifyError as ex:
        lines.append('LOWNECK_FAIL %s: %s' % (name, ex))
        return name, False, lines, False


def main(argv):
    args = [a for a in argv[1:] if not a.startswith('--')]
    opts = dict(a[2:].split('=', 1) for a in argv[1:] if a.startswith('--') and '=' in a)
    path = args[0]
    raw = open(path, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    pinned = DATA_SHA256.get(os.path.basename(path))
    t0 = time.time()
    log = lambda s: (print(s), sys.stdout.flush())
    try:
        if '--nohash' not in argv:
            need(pinned is not None and sha == pinned, 'data file is not pinned (sha256 %s)' % sha)
        data = json.loads(raw.decode())
        need(data.get('format') == 'lowneck_v1', 'bad format')
        (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = box_specs(data['box'])
        log('base box: e in [%d, %d]/2^%d, q in [%d, %d]/2^%d, v = (%d + %d t2)/2^%d; N %s, P %s, basis %s'
            % (ea, eb, ek, qa, qb, qk, vc, vh, vk, data['N'], data['P'], data.get('basis')))
        if '--noA' not in argv:
            symbolic_checks(log)
        names = sorted(data['classes'])
        if 'class' in opts:
            names = [n for n in names if n in opts['class'].split(',')]
        jobs = min(int(opts.get('jobs', '1')), 6)
        if jobs > 1:
            import multiprocessing as mpr
            with mpr.Pool(jobs) as pool:
                res = pool.map(run_one, [(data, n) for n in names])
        else:
            res = [run_one((data, n)) for n in names]
        ok = True
        opened = []
        for name, good, lines, op in res:
            for s in lines:
                log(s)
            ok = ok and good
            if op:
                opened.append(name)
        need(ok, 'some class failed')
        log('%d classes checked' % len(res))
    except VerifyError as ex:
        print('LOWNECK_FAIL: %s' % ex)
        return 1
    print('data %s sha256 %s (%s)' % (os.path.basename(path), sha, 'pinned' if sha == pinned else 'NOT pinned, --nohash'))
    if opened:
        print('KILLS_OPEN %d: %s (kind NONE: tube certified, no kill certified on these tubes)' % (len(opened), ' '.join(opened)))
        print('LOWNECK_TUBES_PASS (%.1f s), KILLS_OPEN %d' % (time.time() - t0, len(opened)))
        return 3
    print('LOWNECK_ALL_PASS (%.1f s)' % (time.time() - t0))
    return 0


