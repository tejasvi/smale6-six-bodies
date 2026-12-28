"""Float twin of leafkit_mirror_v1.py, used only to decide where to cut."""
import math
FS = 1e-9

def sqLo(l, h): return l * l if 0 <= l else (h * h if h <= 0 else 0.0)
def sqHi(l, h): return max(l * l, h * h)
def mulLo(a, b, c, d): return min(a * c, a * d, b * c, b * d)
def mulHi(a, b, c, d): return max(a * c, a * d, b * c, b * d)
def addI(I, J): return (I[0] + J[0], I[1] + J[1])
def subI(I, J): return (I[0] - J[1], I[1] - J[0])
def mulI(I, J): return (mulLo(I[0], I[1], J[0], J[1]), mulHi(I[0], I[1], J[0], J[1]))
def sqI(I): return (sqLo(I[0], I[1]), sqHi(I[0], I[1]))
def negI(I): return (-I[1], -I[0])
def sqrtLo(q): return math.sqrt(q) * (1 - FS) if q > 0 else 0.0
def sqrtHi(q): return math.sqrt(q) * (1 + FS) if q > 0 else 0.0
def modI(S): return (sqrtLo(S[0]), sqrtHi(S[1]))
def strLo(ph): return (4096.0 / ph ** 3) ** 0.25 * (1 - FS) if ph > 0 else 0.0
def strHi(pl): return (4096.0 / pl ** 3) ** 0.25 * (1 + FS) if pl > 0 else 0.0
def strFin(pl): return pl > 0

def _rec(T, X2, D1s, D0s, Bs, D3s, PA, PB, PC, PD, PE):
    m1 = modI(D1s); m0 = modI(D0s); m3 = modI(D3s)
    return dict(tS=T[0], d3X=(m3[0] / X2[1]) if X2[1] > 0 else 0.0,
                d0S=(m0[0] / 2, m0[1] / 2), d1S=(m1[0] / 2, m1[1] / 2), BS=modI(Bs),
                a=(strLo(PA[1]), strHi(PA[0])), b=(strLo(PB[1]), strHi(PB[0])), c=(strLo(PC[1]), strHi(PC[0])),
                d=(strLo(PD[1]), strHi(PD[0])), e=(strLo(PE[1]), strHi(PE[0])),
                af=strFin(PA[0]), bf=strFin(PB[0]), cf=strFin(PC[0]), df=strFin(PD[0]), ef=strFin(PE[0]))

def bnds(bx):
    X2, X3, U2, V2, U3, V3 = bx
    T = subI(X3, X2); one = (1.0, 1.0)
    K2 = addI(one, sqI(X2)); K3 = addI(one, sqI(X3))
    P2 = addI(sqI(U2), sqI(subI(V2, one))); Q2 = addI(sqI(U2), sqI(addI(V2, one)))
    P3 = addI(sqI(U3), sqI(subI(V3, one))); Q3 = addI(sqI(U3), sqI(addI(V3, one)))
    G = addI(sqI(subI(U2, U3)), sqI(subI(V2, V3)))
    PA = mulI(K2, P2); PB = mulI(K2, Q2); PC = mulI(K3, P3); PD = mulI(K3, Q3); PE = mulI(sqI(T), G)
    ReB = subI(mulI(X3, U2), mulI(X2, U3)); ImB = subI(mulI(X3, V2), mulI(X2, V3))
    ReA = addI(subI(U2, U3), T); ImA = subI(V2, V3)
    D1s = addI(sqI(subI(ReA, ImB)), sqI(addI(ImA, ReB))); D0s = addI(sqI(addI(ReA, ImB)), sqI(subI(ImA, ReB)))
    Bs = addI(sqI(ReB), sqI(ImB)); D3s = addI(sqI(subI(X2, U2)), sqI(V2))
    return _rec(T, X2, D1s, D0s, Bs, D3s, PA, PB, PC, PD, PE)

def bndsD(bx):
    X2, X3, U2, V2, DU, DV = bx
    T = subI(X3, X2); one = (1.0, 1.0)
    U3 = addI(U2, DU); V3 = addI(V2, DV)
    K2 = addI(one, sqI(X2)); K3 = addI(one, sqI(X3))
    P2 = addI(sqI(U2), sqI(subI(V2, one))); Q2 = addI(sqI(U2), sqI(addI(V2, one)))
    P3 = addI(sqI(U3), sqI(subI(V3, one))); Q3 = addI(sqI(U3), sqI(addI(V3, one)))
    G = addI(sqI(DU), sqI(DV))
    PA = mulI(K2, P2); PB = mulI(K2, Q2); PC = mulI(K3, P3); PD = mulI(K3, Q3); PE = mulI(sqI(T), G)
    ReB = subI(mulI(T, U2), mulI(X2, DU)); ImB = subI(mulI(T, V2), mulI(X2, DV))
    ReA = subI(T, DU); ImA = negI(DV)
    D1s = addI(sqI(subI(ReA, ImB)), sqI(addI(ImA, ReB))); D0s = addI(sqI(addI(ReA, ImB)), sqI(subI(ImA, ReB)))
    Bs = addI(sqI(ReB), sqI(ImB)); D3s = addI(sqI(subI(X2, U2)), sqI(V2))
    return _rec(T, X2, D1s, D0s, Bs, D3s, PA, PB, PC, PD, PE)

def oml(I, fin):
    if fin and I[1] < 1: return 1 - I[1]
    if 1 < I[0]: return I[0] - 1
    return 0.0

def lt(a, b): return a < b * (1 - 1e-7) if b > 0 else a < b - 1e-12 * abs(b)

def kScope(B):
    if B['ef'] and B['cf'] and lt(2 * (B['e'][1] + B['c'][1]) * B['d1S'][1], oml(B['b'], B['bf']) * B['d3X'] * B['tS']): return True
    if B['ef'] and B['df'] and lt(2 * (B['e'][1] + B['d'][1]) * B['d0S'][1], oml(B['a'], B['af']) * B['d3X'] * B['tS']): return True
    return False

def kI(B):
    if not (B['af'] and B['bf'] and B['cf'] and B['df']): return False
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']; d0, d1 = B['d0S'], B['d1S']
    for (gA, rhs) in (
        (oml(a, True) * d1[0] - (1 + b[1]) * d0[1], (1 + a[1]) * c[1] * d1[1] + (1 + b[1]) * d[1] * d0[1]),
        (oml(b, True) * d0[0] - (1 + a[1]) * d1[1], (1 + b[1]) * d[1] * d0[1] + (1 + a[1]) * c[1] * d1[1]),
        (oml(c, True) * d1[0] - (1 + d[1]) * d0[1], (1 + c[1]) * a[1] * d1[1] + (1 + d[1]) * b[1] * d0[1]),
        (oml(d, True) * d0[0] - (1 + c[1]) * d1[1], (1 + d[1]) * b[1] * d0[1] + (1 + c[1]) * a[1] * d1[1])):
        if gA > 0 and lt(rhs, e[0] * gA): return True
    return False

def kPole(B):
    a, b, c, d = B['a'], B['b'], B['c'], B['d']; d0, d1, Bm = B['d0S'], B['d1S'], B['BS']
    if B['af'] and B['bf'] and B['df'] and lt((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + d[1] * d0[1] * Bm[1], c[0] * d1[0] * Bm[0]): return True
    if B['af'] and B['bf'] and B['cf'] and lt((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + c[1] * d1[1] * Bm[1], d[0] * d0[0] * Bm[0]): return True
    if B['bf'] and B['cf'] and B['df'] and lt((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + b[1] * d0[1] * Bm[1], a[0] * d1[0] * Bm[0]): return True
    if B['af'] and B['cf'] and B['df'] and lt((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + a[1] * d1[1] * Bm[1], b[0] * d0[0] * Bm[0]): return True
    return False

def collOK(yh, el, ah, dh): return yh < 1 and yh <= el and lt((ah + yh) * (dh + yh), (1 - yh) * (el - yh))

def kColl(B):
    if not (B['BS'][0] > 0 and B['af'] and B['df']): return False
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']; d0, d1, Bm = B['d0S'], B['d1S'], B['BS']
    if B['bf'] and collOK((b[1] * d0[1] + a[1] * d1[1]) / Bm[0], e[0], a[1], d[1]): return True
    if B['cf'] and collOK((d[1] * d0[1] + c[1] * d1[1]) / Bm[0], e[0], a[1], d[1]): return True
    return False

def killAny(B): return kScope(B) or kI(B) or kPole(B) or kColl(B)

def leaf(bx, chart='S'):
    fb = tuple((float(lo), float(hi)) for lo, hi in bx)
    return killAny(bnds(fb) if chart == 'S' else bndsD(fb))

# ---------------- badness = min over kill inequalities of lhs/rhs (want < 1) ----------------
def _r(a, b):
    return a / b if b > 0 else float('inf')

def badness(B):
    out = []
    a, b, c, d, e = B['a'], B['b'], B['c'], B['d'], B['e']; d0, d1, Bm = B['d0S'], B['d1S'], B['BS']
    if B['ef'] and B['cf']: out.append(_r(2 * (e[1] + c[1]) * d1[1], oml(b, B['bf']) * B['d3X'] * B['tS']))
    if B['ef'] and B['df']: out.append(_r(2 * (e[1] + d[1]) * d0[1], oml(a, B['af']) * B['d3X'] * B['tS']))
    if B['af'] and B['bf'] and B['cf'] and B['df']:
        for (gA, rhs) in (
            (oml(a, True) * d1[0] - (1 + b[1]) * d0[1], (1 + a[1]) * c[1] * d1[1] + (1 + b[1]) * d[1] * d0[1]),
            (oml(b, True) * d0[0] - (1 + a[1]) * d1[1], (1 + b[1]) * d[1] * d0[1] + (1 + a[1]) * c[1] * d1[1]),
            (oml(c, True) * d1[0] - (1 + d[1]) * d0[1], (1 + c[1]) * a[1] * d1[1] + (1 + d[1]) * b[1] * d0[1]),
            (oml(d, True) * d0[0] - (1 + c[1]) * d1[1], (1 + d[1]) * b[1] * d0[1] + (1 + c[1]) * a[1] * d1[1])):
            if gA > 0: out.append(_r(rhs, e[0] * gA))
    if B['af'] and B['bf'] and B['df']: out.append(_r((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + d[1] * d0[1] * Bm[1], c[0] * d1[0] * Bm[0]))
    if B['af'] and B['bf'] and B['cf']: out.append(_r((b[1] * d0[1] + a[1] * d1[1]) * (d0[1] + d1[1]) + c[1] * d1[1] * Bm[1], d[0] * d0[0] * Bm[0]))
    if B['bf'] and B['cf'] and B['df']: out.append(_r((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + b[1] * d0[1] * Bm[1], a[0] * d1[0] * Bm[0]))
    if B['af'] and B['cf'] and B['df']: out.append(_r((d[1] * d0[1] + c[1] * d1[1]) * (d0[1] + d1[1]) + a[1] * d1[1] * Bm[1], b[0] * d0[0] * Bm[0]))
    if Bm[0] > 0 and B['af'] and B['df']:
        for ok, yh in ((B['bf'], (b[1] * d0[1] + a[1] * d1[1]) / Bm[0] if B['bf'] else 0), (B['cf'], (d[1] * d0[1] + c[1] * d1[1]) / Bm[0] if B['cf'] else 0)):
            if ok and yh < 1 and yh <= e[0]:
                out.append(_r((a[1] + yh) * (d[1] + yh), (1 - yh) * (e[0] - yh)))
    return min(out) if out else float('inf')

def bad_box(bx, chart='S'):
    fb = tuple((float(lo), float(hi)) for lo, hi in bx)
    return badness(bnds(fb) if chart == 'S' else bndsD(fb))
