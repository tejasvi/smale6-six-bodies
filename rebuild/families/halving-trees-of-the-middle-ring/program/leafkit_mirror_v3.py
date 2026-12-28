"""Exact twin of the bounds HE1.LeafKitSV3."""
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leafkit_mirror_v1 as M  # noqa: E402
import leafkit_mirror_v2 as M2  # noqa: E402


def make3(NS, sqrt_hi):
    def ybest(B, m):
        r = NS.fmin(NS.fmin(NS.fmin(NS.fmin(NS.fmin(NS.fmin(NS.yq1(B), NS.yq1m(B, m)), NS.yq11(B)), NS.yq12(B)),
                                    NS.yq5(B, m)), NS.yq7(B, m)), NS.yq8(B, m))
        return (bool(r[0]), r[1])

    def kPoleY(B, yh):
        d0h, d1h, d0l, d1l = B['d0S'][1], B['d1S'][1], B['d0S'][0], B['d1S'][0]
        a, b, c, d = B['a'], B['b'], B['c'], B['d']
        s = yh * (d0h + d1h)
        if B['df'] and s + d[1] * d0h < c[0] * d1l:
            return True
        if B['cf'] and s + c[1] * d1h < d[0] * d0l:
            return True
        if B['bf'] and s + b[1] * d0h < a[0] * d1l:
            return True
        if B['af'] and s + a[1] * d1h < b[0] * d0l:
            return True
        return False

    def collY(yh, el, ph, qh):
        return yh < 1 and yh <= el and (ph + yh) * (qh + yh) < (1 - yh) * (el - yh)

    def kCollY(B, yh):
        if B['af'] and B['df'] and collY(yh, B['e'][0], B['a'][1], B['d'][1]):
            return True
        if B['bf'] and B['cf'] and collY(yh, B['e'][0], B['b'][1], B['c'][1]):
            return True
        return False

    def killTag3(B, m, k):
        if k < 12:
            return NS.killTag(B, m, k)
        if k in (12, 13):
            yb = ybest(B, m)
            if not yb[0]:
                return False
            yh = sqrt_hi(yb[1])
            return kPoleY(B, yh) if k == 12 else kCollY(B, yh)
        return False

    return dict(ybest=ybest, kPoleY=kPoleY, kCollY=kCollY, killTag3=killTag3)


EX3 = make3(M2.EX, M.sqrtHi)
FLT3 = make3(M2.FLT, lambda q: math.sqrt(q) * (1 + 1e-9) if q > 0 else 0.0)

TAG_ORDER3 = (0, 1, 2, 3, 4, 12, 13, 7, 8, 5, 6, 9, 10, 11)


def which_tag3(bx, chart='S'):
    B = M2.EX.b3_of(bx, chart)
    m = M2.EX.mbox(B)
    for k in TAG_ORDER3:
        if EX3['killTag3'](B, m, k):
            return k
    return None


def float_bad3(bx, chart='S'):
    """float_bad of v2 plus the SV3 kill ratios (pole: lhs/rhs; collision: (p + Y)(q + Y) / ((1 - Y)(e - Y)))."""
    best, tag = M2.float_bad(bx, chart)
    fb = tuple((float(lo), float(hi)) for lo, hi in bx)
    B = M2.FLT.b3_of(fb, chart)
    m = M2.FLT.mbox(B)
    yb = FLT3['ybest'](B, m)
    if not yb[0]:
        return best, tag
    yh = math.sqrt(max(yb[1], 0.0))
    d0h, d1h, d0l, d1l = B['d0S'][1], B['d1S'][1], B['d0S'][0], B['d1S'][0]
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']
    s = yh * (d0h + d1h)
    for ok, num, den in ((B['df'], s + d[1] * d0h, c[0] * d1l), (B['cf'], s + c[1] * d1h, d[0] * d0l),
                         (B['bf'], s + b[1] * d0h, a[0] * d1l), (B['af'], s + a[1] * d1h, b[0] * d0l)):
        if ok and den > 0 and num / den < best:
            best, tag = num / den, 12
    if yh < 1:
        for ok, ph, qh in ((B['af'] and B['df'], a[1], d[1]), (B['bf'] and B['cf'], b[1], c[1])):
            den = (1 - yh) * (e[0] - yh)
            if ok and den > 0:
                r = (ph + yh) * (qh + yh) / den
                if r < best:
                    best, tag = r, 13
    return best, tag


# ---------------- t-chart entry point (Lean: mk3 (ext (bndsT X2 X3 T U2 V2 U3 V3)) X2 X3 T U2 V2 U3 V3 with X3 = X2 + T) ----------------
def _bndsT(K, one, X2, X3, T, U2, V2, U3, V3):
    """Mirror of HE1.LeafKitV2.bndsT (t given by its own interval T)."""
    c1 = (one, one)
    K2 = K.addI(c1, K.sqI(X2)); K3 = K.addI(c1, K.sqI(X3))
    P2 = K.addI(K.sqI(U2), K.sqI(K.subI(V2, c1))); Q2 = K.addI(K.sqI(U2), K.sqI(K.addI(V2, c1)))
    P3 = K.addI(K.sqI(U3), K.sqI(K.subI(V3, c1))); Q3 = K.addI(K.sqI(U3), K.sqI(K.addI(V3, c1)))
    G = K.addI(K.sqI(K.subI(U2, U3)), K.sqI(K.subI(V2, V3)))
    PA = K.mulI(K2, P2); PB = K.mulI(K2, Q2); PC = K.mulI(K3, P3); PD = K.mulI(K3, Q3); PE = K.mulI(K.sqI(T), G)
    ReB = K.subI(K.mulI(X3, U2), K.mulI(X2, U3)); ImB = K.subI(K.mulI(X3, V2), K.mulI(X2, V3))
    ReA = K.addI(K.subI(U2, U3), T); ImA = K.subI(V2, V3)
    D1s = K.addI(K.sqI(K.subI(ReA, ImB)), K.sqI(K.addI(ImA, ReB)))
    D0s = K.addI(K.sqI(K.addI(ReA, ImB)), K.sqI(K.subI(ImA, ReB)))
    Bs = K.addI(K.sqI(ReB), K.sqI(ImB))
    D3s = K.addI(K.sqI(K.subI(X2, U2)), K.sqI(V2))
    m1 = K.modI(D1s); m0 = K.modI(D0s); m3 = K.modI(D3s)
    return dict(
        tS=T[0], d3X=(m3[0] / X2[1]) if X2[1] > 0 else 0 * one,
        d0S=(m0[0] / 2, m0[1] / 2), d1S=(m1[0] / 2, m1[1] / 2), BS=K.modI(Bs),
        a=(K.strLo(PA[1]), K.strHi(PA[0])), b=(K.strLo(PB[1]), K.strHi(PB[0])), c=(K.strLo(PC[1]), K.strHi(PC[0])),
        d=(K.strLo(PD[1]), K.strHi(PD[0])), e=(K.strLo(PE[1]), K.strHi(PE[0])),
        af=K.strFin(PA[0]), bf=K.strFin(PB[0]), cf=K.strFin(PC[0]), df=K.strFin(PD[0]), ef=K.strFin(PE[0]))


def b3_of_T(X2, T, U2, V2, U3, V3, exact=True):
    """Bnds3 (+ mass box) for a t-chart box: X3 = X2 + T (addI), as a Lean t-chart leaf would build it."""
    if exact:
        K, NS, one = M, M2.EX, F(1)
    else:
        K, NS, one = M2.FL, M2.FLT, 1.0
    X3 = K.addI(X2, T)
    B = _bndsT(K, one, X2, X3, T, U2, V2, U3, V3)
    B3 = NS.mk3(B, X2, X3, T, U2, V2, U3, V3)
    return B3, NS.mbox(B3)


def which_tag3_T(X2, T, U2, V2, U3, V3):
    """ENTRY POINT for t-chart boxes (x2, t = x3 - x2, Re W2, Im W2, Re W3, Im W3), each a (lo, hi) pair of Fractions
    (ints / strings accepted).  Returns the first SV3 tag (cheap-first order TAG_ORDER3) whose EXACT kill passes, else None.
    Lean: HE1.LeafKitSV3.killTag3 (mk3 (ext (bndsT X2 X3 T U2 V2 U3 V3)) X2 X3 T U2 V2 U3 V3) (mbox _) tag, X3 = addI X2 T."""
    cv = lambda I: (F(I[0]), F(I[1]))
    X2, T, U2, V2, U3, V3 = map(cv, (X2, T, U2, V2, U3, V3))
    B3, m = b3_of_T(X2, T, U2, V2, U3, V3, exact=True)
    for k in TAG_ORDER3:
        if EX3['killTag3'](B3, m, k):
            return k
    return None
