from fractions import Fraction as F
from math import isqrt

K0 = F(17320508, 10000000)
K1 = F(17320509, 10000000)
S40 = 2 ** 40
S80 = 2 ** 80

_KT = """0,1/10,129/200,1/50,27;1/10,3/25,167/250,1/40,2767/100;3/25,7/50,169/250,3/100,2797/100;7/50,4/25,343/500,7/200,708/25;
4/25,9/50,697/1000,1/25,1437/50;9/50,1/5,353/500,1/20,2921/100;1/5,11/50,18/25,11/200,1487/50;11/50,6/25,92/125,3/50,1517/50;
6/25,13/50,377/500,13/200,3099/100;13/50,7/25,773/1000,7/100,3171/100;7/25,3/10,393/500,2/25,65/2;3/10,8/25,101/125,17/200,834/25;
8/25,17/50,104/125,9/100,3429/100;17/50,9/25,17/20,19/200,3529/100;9/25,19/50,873/1000,21/200,3637/100;19/50,2/5,451/500,11/100,3753/100;
2/5,21/50,233/250,23/200,969/25;21/50,11/25,19/20,3/25,1002/25;11/25,23/50,981/1000,13/100,4149/100;23/50,12/25,127/125,27/200,4299/100;
12/25,1/2,263/250,7/50,2229/50;1/2,13/25,109/100,29/200,2313/50;13/25,27/50,277/250,3/20,1201/25;27/50,14/25,573/500,4/25,1248/25;
14/25,29/50,297/250,33/200,5191/100;29/50,3/5,1231/1000,17/100,5401/100;3/5,31/50,51/40,7/40,5621/100;31/50,16/25,1321/1000,9/50,5853/100;
16/25,33/50,171/125,37/200,6097/100;33/50,17/25,177/125,19/100,1588/25;17/25,7/10,293/200,39/200,331/5;7/10,18/25,303/200,1/5,69;
18/25,37/50,783/500,41/200,7193/100;37/50,19/25,1617/1000,21/100,7499/100;19/25,39/50,417/250,43/200,7819/100;39/50,4/5,43/25,11/50,2038/25;
4/5,41/50,1771/1000,9/40,8499/100;41/50,21/25,921/500,9/40,443/5;21/25,43/50,241/125,23/100,2309/25;43/50,22/25,1993/1000,47/200,4813/50;
22/25,9/10,1023/500,6/25,2508/25;9/10,23/25,2099/1000,6/25,10453/100;23/25,47/50,441/200,49/200,10889/100;47/50,24/25,1141/500,1/4,5671/50;
24/25,49/50,2333/1000,51/200,11811/100;49/50,10001/10000,2389/1000,51/200,120"""
KTAB = [tuple(F(x) for x in row.split(',')) for row in _KT.replace('\n', '').split(';')]
assert len(KTAB) == 46


def q40(n):
    return F(n, S40)


def q80(z):
    return F(z, S80)


def comp_ok(aL, aH, bL, bH, l):
    if not (0 <= l):
        return False
    return ((l <= aL + K0 * bL and l <= aL + K1 * bL) or (aH + K0 * bH <= -l and aH + K1 * bH <= -l) or l == 0)


def uv_ok(uRl, uRh, uIl, uIh, vRl, vRh, vIl, vIh, lre1, lim1, lre2, lim2, L):
    return (comp_ok(uRl, uRh, -vIh, -vIl, lre1) and comp_ok(uIl, uIh, vRl, vRh, lim1) and
            comp_ok(uRl, uRh, vIl, vIh, lre2) and comp_ok(uIl, uIh, -vRh, -vRl, lim2) and
            0 <= L and L * L <= lre1 * lre1 + lim1 * lim1 and L * L <= lre2 * lre2 + lim2 * lim2)


def comp_best(aL, aH, bL, bH):
    lo = min(aL + K0 * bL, aL + K1 * bL)
    hi = max(aH + K0 * bH, aH + K1 * bH)
    if lo > 0:
        return lo
    if hi < 0:
        return -hi
    return F(0)


def sqrt_floor(x, scale=S40):
    if x <= 0:
        return F(0)
    n = x.numerator * scale * scale
    d = x.denominator
    k = isqrt(n // d)
    while F(k + 1, scale) ** 2 <= x:
        k += 1
    while k > 0 and F(k, scale) ** 2 > x:
        k -= 1
    return F(k, scale)


def sqrt_ceil(x, scale=S40):
    if x <= 0:
        return F(0)
    k = sqrt_floor(x, scale).numerator * scale // sqrt_floor(x, scale).denominator if sqrt_floor(x, scale) > 0 else 0
    k = int(k)
    while F(k, scale) ** 2 < x:
        k += 1
    return F(k, scale)


def fg_lo(S1, qa, n1h, xh, Bb, L):
    return L / (2 * S1 ** 2 * (xh + S1 ** 2 * Bb) * ((1 + S1 ** 2) * n1h * ((1 + S1 ** 6) * (1 + qa) ** 2)))


def wlo_q(klo, mB, S1, qa, n1h, xh, Bb, L):
    return (klo * fg_lo(S1, qa, n1h, xh, Bb, L)) ** 3 / mB ** 4


def k5ok_lab(S0, W0, X0, Kr, e):
    if not (0 < S0 and 0 < X0 and 0 <= e and X0 ** 3 * (1 + X0) * (1 + S0 ** 2) ** 3 <= W0 * (S0 ** 2) ** 6 and
            e ** 3 * 8 * (1 + X0) < Kr * X0 ** 3):
        return False
    return any(R[0] <= S0 and Kr <= R[2] for R in KTAB)


def klo_ok10(lw, lk, ub):
    return (0 < lk['tN'] and
            lw['klo'] ** 2 * (lk['wNr'] ** 2 + lk['wNi'] ** 2) * (ub['XD'] ** 2 + ub['YD'] ** 2) <= lk['tN'] ** 2 * 2 ** 200)


def lab_ok10(lw, lk, ub, d):
    S0, S1 = q40(lw['sl']), q40(lw['sh'])
    Ab, Bb = q40(lw['ab']), q40(lw['bb'])
    if not klo_ok10(lw, lk, ub):
        return False
    if not (0 < lw['sl'] and 0 < lw['om']):
        return False
    if not (ub['XA'] ** 2 + ub['YA'] ** 2 <= lw['ab'] ** 2 * 2 ** 80):
        return False
    if not uv_ok(q80(ub['uRl']), q80(ub['uRh']), q80(ub['uIl']), q80(ub['uIh']), q80(ub['vRl']), q80(ub['vRh']),
                 q80(ub['vIl']), q80(ub['vIh']), d['lre1'], d['lim1'], d['lre2'], d['lim2'], d['L']):
        return False
    n1h, xh = d['n1h'], d['xh']
    if not (1 - S0 ** 2 + S1 ** 4 <= n1h ** 2 and 0 <= n1h and (1 + S1 ** 2) ** 3 * n1h ** 3 * Ab ** 2 <= xh ** 2 * S0 ** 2 and
            0 <= xh and 0 < xh + S1 ** 2 * Bb):
        return False
    W0 = wlo_q(q40(lw['klo']), q40(lw['mB']), S1, q40(lw['qa']), n1h, xh, Bb, d['L'])
    return k5ok_lab(S0, W0, d['X0'], d['Kr'], d['e'])


def build_lab(lw, lk, ub, e):
    S0, S1 = q40(lw['sl']), q40(lw['sh'])
    Ab, Bb = q40(lw['ab']), q40(lw['bb'])
    uRl, uRh, uIl, uIh = q80(ub['uRl']), q80(ub['uRh']), q80(ub['uIl']), q80(ub['uIh'])
    vRl, vRh, vIl, vIh = q80(ub['vRl']), q80(ub['vRh']), q80(ub['vIl']), q80(ub['vIh'])
    def dn(x):
        return F((x.numerator * S40) // x.denominator, S40) if x > 0 else F(0)
    lre1 = dn(comp_best(uRl, uRh, -vIh, -vIl))
    lim1 = dn(comp_best(uIl, uIh, vRl, vRh))
    lre2 = dn(comp_best(uRl, uRh, vIl, vIh))
    lim2 = dn(comp_best(uIl, uIh, -vRh, -vRl))
    L = sqrt_floor(min(lre1 ** 2 + lim1 ** 2, lre2 ** 2 + lim2 ** 2))
    n1h = sqrt_ceil(1 - S0 ** 2 + S1 ** 4)
    xh = sqrt_ceil((1 + S1 ** 2) ** 3 * n1h ** 3 * Ab ** 2 / S0 ** 2) if S0 > 0 else F(0)
    W0 = wlo_q(q40(lw['klo']), q40(lw['mB']), S1, q40(lw['qa']), n1h, xh, Bb, L) if L > 0 else F(0)
    rows = [R for R in KTAB if R[0] <= S0]
    Kr = max(R[2] for R in rows) if rows else F(0)
    rhs = W0 * (S0 ** 2) ** 6 / (1 + S0 ** 2) ** 3
    lo, hi = 0, 1
    while F(hi, 2 ** 20) ** 3 * (1 + F(hi, 2 ** 20)) <= rhs and hi < 2 ** 120:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        x = F(mid, 2 ** 20)
        if x ** 3 * (1 + x) <= rhs:
            lo = mid
        else:
            hi = mid
    X0 = F(lo, 2 ** 20)
    d = dict(n1h=n1h, xh=xh, L=L, lre1=lre1, lim1=lim1, lre2=lre2, lim2=lim2, X0=X0, Kr=Kr, e=e)
    ok = lab_ok10(lw, lk, ub, d) if X0 > 0 else False
    slack = (Kr * X0 ** 3) / (e ** 3 * 8 * (1 + X0)) if X0 > 0 and e > 0 else None
    return d, ok, dict(W0=W0, slack=slack, rows=len(rows))


if __name__ == '__main__':
    U = (F(5), F(0)); V = (F(1, 10), F(2, 10))
    eps = F(1, 10 ** 6)
    box = [U[0] - eps, U[0] + eps, U[1] - eps, U[1] + eps, V[0] - eps, V[0] + eps, V[1] - eps, V[1] + eps]
    lre1 = comp_best(box[0], box[1], -box[7], -box[6]); lim1 = comp_best(box[2], box[3], box[4], box[5])
    lre2 = comp_best(box[0], box[1], box[6], box[7]); lim2 = comp_best(box[2], box[3], -box[5], -box[4])
    L = sqrt_floor(min(lre1 ** 2 + lim1 ** 2, lre2 ** 2 + lim2 ** 2))
    ok = uv_ok(*box, lre1, lim1, lre2, lim2, L)
    import cmath
    k = 3 ** 0.5
    true1 = abs(complex(5, 0) + 1j * k * complex(0.1, 0.2)); true2 = abs(complex(5, 0) - 1j * k * complex(0.1, 0.2))
    print('selftest uvOK', ok, 'L', float(L), 'true min', min(true1, true2), 'L <= true', float(L) <= min(true1, true2))
    print('KTab rows', len(KTAB), 'last K', KTAB[-1][2])
