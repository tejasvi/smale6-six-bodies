"""Exact twin of the bounds HE1.LeafKitSV1."""
from fractions import Fraction as F
import math

SQK = 40

# ---------------- QIvlV1 ----------------
def sqLo(l, h):
    if 0 <= l:
        return l * l
    if h <= 0:
        return h * h
    return F(0)

def sqHi(l, h):
    return max(l * l, h * h)

def mulLo(a, b, c, d):
    return min(min(a * c, a * d), min(b * c, b * d))

def mulHi(a, b, c, d):
    return max(max(a * c, a * d), max(b * c, b * d))

def nat_log2(n):
    return n.bit_length() - 1 if n > 0 else 0

def isqrtIter(fuel, n, x):
    while True:
        if fuel == 0:
            return x
        if x == 0:
            return 0
        y = (x + n // x) // 2
        if y < x:
            fuel -= 1
            x = y
        else:
            return x

def isqrtCand(n):
    return isqrtIter(80, n, 2 ** (nat_log2(n) // 2 + 1))

def _floor_toNat(q):
    z = math.floor(q)
    return z if z > 0 else 0

def _ceil_toNat(q):
    z = math.ceil(q)
    return z if z > 0 else 0

def sqrtCandLo(q):
    if q <= 0:
        return F(0)
    n = _floor_toNat(q * F(4) ** SQK)
    return F(isqrtCand(n)) / F(2) ** SQK

def sqrtCandHi(q):
    if q <= 0:
        return F(0)
    n = _ceil_toNat(q * F(4) ** SQK)
    return F(isqrtCand(n) + 1) / F(2) ** SQK

def sqrtLo(q):
    r = sqrtCandLo(q)
    return r if (0 <= r and r * r <= q) else F(0)

def sqrtHi(q):
    r = sqrtCandHi(q)
    return r if (0 <= r and q <= r * r) else q + 1

def root4Lo(q):
    return sqrtLo(sqrtLo(q))

def root4Hi(q):
    return sqrtHi(sqrtHi(q))

# ---------------- LeafKitV1 interval helpers ----------------
def addI(I, J): return (I[0] + J[0], I[1] + J[1])
def subI(I, J): return (I[0] - J[1], I[1] - J[0])
def mulI(I, J): return (mulLo(I[0], I[1], J[0], J[1]), mulHi(I[0], I[1], J[0], J[1]))
def sqI(I): return (sqLo(I[0], I[1]), sqHi(I[0], I[1]))
def cstI(q): return (q, q)
def modI(S): return (sqrtLo(S[0]), sqrtHi(S[1]))

def strLo(ph): return root4Lo(F(4096) / ph ** 3) if 0 < ph else F(0)
def strHi(pl): return root4Hi(F(4096) / pl ** 3) if 0 < pl else F(0)
def strFin(pl): return 0 < pl

def bnds(bx):
    X2, X3, U2, V2, U3, V3 = bx
    T = subI(X3, X2)
    one = cstI(F(1))
    K2 = addI(one, sqI(X2))
    K3 = addI(one, sqI(X3))
    P2 = addI(sqI(U2), sqI(subI(V2, one)))
    Q2 = addI(sqI(U2), sqI(addI(V2, one)))
    P3 = addI(sqI(U3), sqI(subI(V3, one)))
    Q3 = addI(sqI(U3), sqI(addI(V3, one)))
    G = addI(sqI(subI(U2, U3)), sqI(subI(V2, V3)))
    PA = mulI(K2, P2); PB = mulI(K2, Q2); PC = mulI(K3, P3); PD = mulI(K3, Q3); PE = mulI(sqI(T), G)
    ReB = subI(mulI(X3, U2), mulI(X2, U3))
    ImB = subI(mulI(X3, V2), mulI(X2, V3))
    ReA = addI(subI(U2, U3), T)
    ImA = subI(V2, V3)
    D1s = addI(sqI(subI(ReA, ImB)), sqI(addI(ImA, ReB)))
    D0s = addI(sqI(addI(ReA, ImB)), sqI(subI(ImA, ReB)))
    Bs = addI(sqI(ReB), sqI(ImB))
    D3s = addI(sqI(subI(X2, U2)), sqI(V2))
    m1 = modI(D1s); m0 = modI(D0s); m3 = modI(D3s)
    return dict(
        tS=T[0],
        d3X=(m3[0] / X2[1]) if 0 < X2[1] else F(0),
        d0S=(m0[0] / 2, m0[1] / 2), d1S=(m1[0] / 2, m1[1] / 2), BS=modI(Bs),
        a=(strLo(PA[1]), strHi(PA[0])), b=(strLo(PB[1]), strHi(PB[0])), c=(strLo(PC[1]), strHi(PC[0])),
        d=(strLo(PD[1]), strHi(PD[0])), e=(strLo(PE[1]), strHi(PE[0])),
        af=strFin(PA[0]), bf=strFin(PB[0]), cf=strFin(PC[0]), df=strFin(PD[0]), ef=strFin(PE[0]))


def negI(I): return (-I[1], -I[0])

def bndsD(bx):
    """Mirror of HE1.LeafKitDV1.bndsD (delta chart: coords x2, x3, Re W2, Im W2, Re(W3-W2), Im(W3-W2))."""
    X2, X3, U2, V2, DU, DV = bx
    T = subI(X3, X2)
    one = cstI(F(1))
    U3 = addI(U2, DU); V3 = addI(V2, DV)
    K2 = addI(one, sqI(X2)); K3 = addI(one, sqI(X3))
    P2 = addI(sqI(U2), sqI(subI(V2, one))); Q2 = addI(sqI(U2), sqI(addI(V2, one)))
    P3 = addI(sqI(U3), sqI(subI(V3, one))); Q3 = addI(sqI(U3), sqI(addI(V3, one)))
    G = addI(sqI(DU), sqI(DV))
    PA = mulI(K2, P2); PB = mulI(K2, Q2); PC = mulI(K3, P3); PD = mulI(K3, Q3); PE = mulI(sqI(T), G)
    ReB = subI(mulI(T, U2), mulI(X2, DU))
    ImB = subI(mulI(T, V2), mulI(X2, DV))
    ReA = subI(T, DU)
    ImA = negI(DV)
    D1s = addI(sqI(subI(ReA, ImB)), sqI(addI(ImA, ReB)))
    D0s = addI(sqI(addI(ReA, ImB)), sqI(subI(ImA, ReB)))
    Bs = addI(sqI(ReB), sqI(ImB))
    D3s = addI(sqI(subI(X2, U2)), sqI(V2))
    m1 = modI(D1s); m0 = modI(D0s); m3 = modI(D3s)
    return dict(
        tS=T[0],
        d3X=(m3[0] / X2[1]) if 0 < X2[1] else F(0),
        d0S=(m0[0] / 2, m0[1] / 2), d1S=(m1[0] / 2, m1[1] / 2), BS=modI(Bs),
        a=(strLo(PA[1]), strHi(PA[0])), b=(strLo(PB[1]), strHi(PB[0])), c=(strLo(PC[1]), strHi(PC[0])),
        d=(strLo(PD[1]), strHi(PD[0])), e=(strLo(PE[1]), strHi(PE[0])),
        af=strFin(PA[0]), bf=strFin(PB[0]), cf=strFin(PC[0]), df=strFin(PD[0]), ef=strFin(PE[0]))

def oml(I, fin):
    if fin and I[1] < 1:
        return 1 - I[1]
    if 1 < I[0]:
        return I[0] - 1
    return F(0)

def kScope(B):
    if B['ef'] and B['cf'] and (2 * (B['e'][1] + B['c'][1]) * B['d1S'][1] < oml(B['b'], B['bf']) * B['d3X'] * B['tS']):
        return True
    if B['ef'] and B['df'] and (2 * (B['e'][1] + B['d'][1]) * B['d0S'][1] < oml(B['a'], B['af']) * B['d3X'] * B['tS']):
        return True
    return False

def kI(B):
    if not (B['af'] and B['bf'] and B['cf'] and B['df']):
        return False
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']
    d0, d1 = B['d0S'], B['d1S']
    g = oml(a, B['af']) * d1[0] - (1 + b[1]) * d0[1]
    if 0 < g and ((1 + a[1]) * c[1] * d1[1] + (1 + b[1]) * d[1] * d0[1] < e[0] * g):
        return True
    g = oml(b, B['bf']) * d0[0] - (1 + a[1]) * d1[1]
    if 0 < g and ((1 + b[1]) * d[1] * d0[1] + (1 + a[1]) * c[1] * d1[1] < e[0] * g):
        return True
    g = oml(c, B['cf']) * d1[0] - (1 + d[1]) * d0[1]
    if 0 < g and ((1 + c[1]) * a[1] * d1[1] + (1 + d[1]) * b[1] * d0[1] < e[0] * g):
        return True
    g = oml(d, B['df']) * d0[0] - (1 + c[1]) * d1[1]
    if 0 < g and ((1 + d[1]) * b[1] * d0[1] + (1 + c[1]) * a[1] * d1[1] < e[0] * g):
        return True
    return False

def kPole(B):
    a, b, c, d = B['a'], B['b'], B['c'], B['d']
    d0, d1, Bm = B['d0S'], B['d1S'], B['BS']
    if B['af'] and B['bf'] and B['df'] and ((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + d[1] * d0[1] * Bm[1] < c[0] * d1[0] * Bm[0]):
        return True
    if B['af'] and B['bf'] and B['cf'] and ((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + c[1] * d1[1] * Bm[1] < d[0] * d0[0] * Bm[0]):
        return True
    if B['bf'] and B['cf'] and B['df'] and ((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + b[1] * d0[1] * Bm[1] < a[0] * d1[0] * Bm[0]):
        return True
    if B['af'] and B['cf'] and B['df'] and ((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + a[1] * d1[1] * Bm[1] < b[0] * d0[0] * Bm[0]):
        return True
    return False

def collOK(yh, el, ah, dh):
    return yh < 1 and yh <= el and ((ah + yh) * (dh + yh) < (1 - yh) * (el - yh))

def kColl(B):
    if not (0 < B['BS'][0] and B['af'] and B['df']):
        return False
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']
    d0, d1, Bm = B['d0S'], B['d1S'], B['BS']
    if B['bf'] and collOK((b[1] * d0[1] + a[1] * d1[1]) / Bm[0], e[0], a[1], d[1]):
        return True
    if B['cf'] and collOK((d[1] * d0[1] + c[1] * d1[1]) / Bm[0], e[0], a[1], d[1]):
        return True
    return False

def killAny(B):
    return kScope(B) or kI(B) or kPole(B) or kColl(B)

def leafAny(bx):
    return killAny(bnds(bx))

def which_kill(bx, chart='S'):
    B = bnds(bx) if chart == 'S' else bndsD(bx)
    for name, k in (('scope', kScope), ('ident', kI), ('pole', kPole), ('coll', kColl)):
        if k(B):
            return name
    return None

# ---------------- splitting (mirror of BoxCheckV1) ----------------
def mid(I):
    return (I[0] + I[1]) / 2

def splitL(bx, d):
    k = d % 6
    b = list(bx); b[k] = (bx[k][0], mid(bx[k])); return tuple(b)

def splitR(bx, d):
    k = d % 6
    b = list(bx); b[k] = (mid(bx[k]), bx[k][1]); return tuple(b)
