"""Exact rational helpers for the last test of a cell: square roots from both sides, quotient discs, lower bounds."""
import math
from fractions import Fraction as F
up = lambda x, b=30: F(math.ceil(F(x) * 2**b), 2**b)
dn = lambda x, b=30: F(math.floor(F(x) * 2**b), 2**b)
def usq(x): x = F(x); return F(math.isqrt(math.ceil(x * 2**80)) + 1, 2**40)
U = lambda d: up(usq(d[0]**2 + d[1]**2) + d[2] + F(1, 2**60), 50)
L = lambda d: dn(usq(d[0]**2 + d[1]**2) - F(1, 2**39) - d[2], 40)
def quot(dn_, dd):
    """TMH13.quotD / quotChk numbers: exact centre, mc >= |c|, ld <= |centre of D|, r"""
    s = dd[0]**2 + dd[1]**2; c = ((dn_[0] * dd[0] + dn_[1] * dd[1]) / s, (dn_[1] * dd[0] - dn_[0] * dd[1]) / s)
    ld = dn(usq(s) - F(1, 2**39), 40); assert ld > dd[2], 'quotient: denominator disc reaches 0'
    mc = up(usq(c[0]**2 + c[1]**2), 50); r = up((dn_[2] + mc * dd[2]) / (ld - dd[2]), 50); return c, mc, ld, r
def solve2r(D, W0, W1, cl, cw):
    """= solve2 with the six discs given as rationals (a, b, r)"""
    R03, R13, R23, DD, n02, n12 = D; lD = L(DD); assert lD > 0, 'D'
    h02, h12 = U(n02), U(n12); m02, m12 = up(h02 / lD, 50), up(h12 / lD, 50); lA, hA, m03, m13 = L(R23), U(R23), U(R03), U(R13); assert lA > 0, 'R23'
    T0 = max(F(1), up((2 * m03 + hA + m02) / lA)); T1 = max(F(1), up((2 * m13 + hA + m12) / lA)); ep = up(W0 * T0 + W1 * T1, 50)
    c1 = up(cw / (1 + cw), 40); xl = max(F(0), dn(cl / (1 + W0 + W1 + cl), 40)); x3 = up(c1 + ep, 50); assert x3 < 1, 'x3'
    if not xl < c1: xl = dn(c1 - F(1, 2**30), 40)
    def direc(X):
        best = None
        for k in range(720):
            t = k * math.pi / 360; d = (F(math.floor(math.cos(t) * 4095), 4096), F(math.floor(math.sin(t) * 4095), 4096))
            if d[0]**2 + d[1]**2 > 1: continue
            m = min(d[0] * (X[0] - y * R23[0]) - d[1] * (X[1] - y * R23[1]) - X[2] - y * R23[2] for y in (xl, c1))
            if best is None or m > best[0]: best = (m, d)
        return dn(best[0], 40), best[1]
    r = {}
    for j, (X_, m2, m3, T, W_) in enumerate(((R03, m02, m03, T0, W0), (R13, m12, m13, T1, W1))):
        dl, d = direc(X_); assert dl - hA * ep > 0, 'sign condition of body %d: %.3g' % (j, float(dl - hA * ep))
        g = dn(((1 - x3) * (dl - hA * ep) - m2 * x3) / (hA * (x3 + T) + m3 + hA + m2), 40); assert g > 0, 'g%d' % j
        r['d%d' % j], r['δ%d' % j], r['g%d' % j], r['e%d' % j] = d, dl, g, up(usq(W_**2 * x3 / g))
    d = up(cw**2 * ep / ((1 - x3) * (1 - c1)), 50); assert d <= F(1, 4), 'd'; rp = up(usq(d)); rm = up(cw**2 * c1 / (1 - c1), 50); e2 = up(usq(rm + d)); et = r['e0'] + r['e1']; tail = 2 * et * (1 + e2) + et**2
    A = 2 * rp + rm + d + tail; B = max(2 * rp + F(1, 2) + d + tail, 3 * d + rm + tail); assert min(A, B) < 1, 'last test: %.3f' % float(min(A, B))
    r.update(lA=lA, hA=hA, m02=m02, m03=m03, m12=m12, m13=m13, T0=T0, T1=T1, W0=W0, W1=W1, c1=c1, ep=ep, x3=x3, lD=lD, h02=h02, h12=h12, e2=e2, cw=cw, d=d, rp=rp, rm=rm, cl=cl, xl=xl); return r, min(A, B)
# ---- exact copies of the Lean tests ----
def lo(D, m): return 0 <= m + D[2] and (m + D[2])**2 <= D[0]**2 + D[1]**2
def upc(D, m): return 0 <= m - D[2] and D[0]**2 + D[1]**2 <= (m - D[2])**2
def sm(x, y, c): return (x[0] - c * y[0], x[1] - c * y[1], x[2] + c * y[2])
def rec(D, d, dl): return d[0]**2 + d[1]**2 <= 1 and dl + D[2] <= d[0] * D[0] - d[1] * D[1]
def quotChk(dn_, dd, mc, ld, r):
    s = dd[0]**2 + dd[1]**2; c = ((dn_[0] * dd[0] + dn_[1] * dd[1]) / s, (dn_[1] * dd[0] - dn_[0] * dd[1]) / s)
    return 0 <= mc and 0 < ld and dd[2] < ld and ld**2 <= s and c[0]**2 + c[1]**2 <= mc**2 and dn_[2] + mc * dd[2] <= r * (ld - dd[2])
def domChk2(n, m):
    a = (0 < n['lA'] and 1 <= n['T0'] and 1 <= n['T1'] and n['m03'] + n['hA'] + n['m02'] + n['m03'] <= n['T0'] * n['lA'] and n['m13'] + n['hA'] + n['m12'] + n['m13'] <= n['T1'] * n['lA'] and
         0 < n['c1'] and n['W0'] * n['T0'] + n['W1'] * n['T1'] <= n['ep'] and n['c1'] + n['ep'] <= n['x3'] and n['x3'] < 1 and
         0 <= n['δ0'] - n['hA'] * n['ep'] and 0 <= n['δ1'] - n['hA'] * n['ep'] and 0 <= n['g0'] and 0 <= n['g1'] and
         n['g0'] * (n['hA'] * (n['x3'] + n['T0']) + n['m03'] + n['hA'] + n['m02']) <= (1 - n['x3']) * (n['δ0'] - n['hA'] * n['ep']) - n['m02'] * n['x3'] and
         n['g1'] * (n['hA'] * (n['x3'] + n['T1']) + n['m13'] + n['hA'] + n['m12']) <= (1 - n['x3']) * (n['δ1'] - n['hA'] * n['ep']) - n['m12'] * n['x3'] and
         0 <= n['e0'] and 0 <= n['e1'] and 0 <= n['e2'] and n['W0']**2 * n['x3'] <= n['e0']**2 * n['g0'] and n['W1']**2 * n['x3'] <= n['e1']**2 * n['g1'])
    et = n['e0'] + n['e1']; tl = 2 * et * (1 + n['e2']) + et**2
    b = (0 <= m['cl'] and m['xl'] < n['c1'] and m['xl'] * (1 + n['W0'] + n['W1'] + m['cl']) <= m['cl'] and 0 <= m['xl'] and 0 <= m['cw'] and m['cw'] <= n['c1'] * (1 + m['cw']) and
         m['cw']**2 * n['ep'] <= m['d'] * ((1 - n['x3']) * (1 - n['c1'])) and 0 <= m['rp'] and m['d'] <= m['rp']**2 and m['d'] <= F(1, 4) and
         m['cw']**2 * n['c1'] <= m['rm'] * (1 - n['c1']) and m['rm'] + m['d'] <= n['e2']**2 and
         (2 * m['rp'] + m['rm'] + m['d'] + tl < 1 or (2 * m['rp'] + F(1, 2) + m['d'] + tl < 1 and 2 * m['d'] + m['rm'] + m['d'] + tl < 1)))
    return a and b
def cellChk2(D6, r, m):
    R03, R13, R23, DD, n02, n12 = D6; n = r
    return (domChk2(n, m) and 0 < r['lD'] and lo(DD, r['lD']) and upc(n02, r['h02']) and upc(n12, r['h12']) and r['h02'] <= n['m02'] * r['lD'] and r['h12'] <= n['m12'] * r['lD'] and
            lo(R23, n['lA']) and upc(R23, n['hA']) and upc(R03, n['m03']) and upc(R13, n['m13']) and 0 <= n['c1'] and 0 <= m['xl'] and
            rec(sm(R03, R23, m['xl']), r['d0'], n['δ0']) and rec(sm(R03, R23, n['c1']), r['d0'], n['δ0']) and rec(sm(R13, R23, m['xl']), r['d1'], n['δ1']) and rec(sm(R13, R23, n['c1']), r['d1'], n['δ1']))
qs = lambda x: '%d/%d' % (F(x).numerator, F(x).denominator)
def attempt(D, kap):
    """the numbers for one kappa (None: whole tube, cl from the disc of ka; else the part ka >= kappa, cl = kappa); AssertionError when they fail"""
    lDq, lz, lk = L(D[2]), L(D[6]), L(D[7]); assert lDq > 0 and lz > 0 and lk > 0, 'Dq / z / k disc reaches 0'
    c0, mc0, ld0, r0 = quot(D[0], D[2]); c1, mc1, ld1, r1 = quot(D[1], D[2])
    eL = dn(D[8][0] - D[8][2], 40); assert eL > 0, 'e disc reaches 0'; muH = up(D[9][0] + D[9][2], 40); kaL = dn(D[10][0] - D[10][2], 40); kaH = up(D[10][0] + D[10][2], 40)
    W0 = up(muH**2, 50); W1 = up(muH**2 / eL**2, 50); cw = kaH
    if kap is None: cl = kaL if kaL > 0 else F(0)
    else: assert 0 < kap < kaH, 'kappa outside the ka range'; cl = kap
    if False: print('bounds: e >= %.6g, mu <= %.6g, ka in [%.6g, %.6g], cl %.6g; W0 %.4g W1 %.4g; R03 |c| %.4g r %.3g; R13 |c| %.4g r %.3g' % (eL, muH, kaL, kaH, cl, W0, W1, mc0, r0, mc1, r1))
    D6 = [(c0[0], c0[1], r0), (c1[0], c1[1], r1), D[3], (F(1), F(0), F(0)), D[4], D[5]]
    r, se = solve2r(D6, W0, W1, cl, cw)
    m = {k: r[k] for k in ('cw', 'd', 'rp', 'rm', 'cl', 'xl')}
    assert lo(D[2], lDq) and lo(D[6], lz) and lo(D[7], lk), 'python copy: lo'
    assert quotChk(D[0], D[2], mc0, ld0, r0) and quotChk(D[1], D[2], mc1, ld1, r1), 'python copy: quotChk'
    assert cellChk2(D6, r, m), 'python copy: cellChk2'
    assert 0 < eL <= D[8][0] - D[8][2] and D[9][0] + D[9][2] <= muH and kaL <= D[10][0] - D[10][2] and D[10][0] + D[10][2] <= kaH, 'python copy: mass bounds'
    assert muH**2 <= r['W0'] and muH**2 / eL**2 <= r['W1'] and kaH <= m['cw'], 'python copy: weights'
    assert (m['cl'] == 0 or m['cl'] <= kaL) if kap is None else m['cl'] <= kap, 'python copy: cl'
    o = dict(lDq=qs(lDq), lz=qs(lz), lk=qs(lk), mc0=qs(mc0), ld0=qs(ld0), r0=qs(r0), mc1=qs(mc1), ld1=qs(ld1), r1=qs(r1), eL=qs(eL), muH=qs(muH), kaL=qs(kaL), kaH=qs(kaH), last=qs(se))
    o['r'] = {k: ([qs(v[0]), qs(v[1])] if isinstance(v, tuple) else qs(v)) for k, v in r.items()}
    if kap is not None: o['kappa'] = qs(kap)
    return o, se
