#!/usr/bin/env python3
"""chart_ln_v1 (lower-neck pilot, EXACT sympy): charts O, S, H and the resolved chart HR of the crossover u-root in
dc007714's lower-neck base map with box variables (e, q, v); the polynomial models use s = q^4 (affine in the box
coordinate t1 over [qa^4, qb^4]), because every row depends on q through q^4 only.
Base map: m1 = e^4 s^3 = e G with G = e^3 s^3, m2 - m3 = (4/3) G S(v), t - 1 = -(4/3) G C(v), masses normalized
m1 + m2 + m3 = 1; D = m2^3 zz2^2 + m3^3 = G F.  Raw rows:
Weights (u2, u3 = e (U2, U3) in every chart, delta = e s = e q^4, G = delta^3):
  O: x, y, c12, c13, c23 unscaled, 1/w = Wi;  S: x, y, c12, c13, c23 = delta (.), 1/w = delta^3 Wi
  (the inverse unknown Wi: w = -A/B from the L rows has nearby poles where B is small, 1/w is analytic there);
  rows L1, L2c of O and S are multiplied by Wi before the division (polynomial in Wi);
  Oa (the x ~ a classes of O): x, y, c12, c13, c23 = A (.), 1/w = A^3 Wi with A = a = e^2 U2^2 (the unknowns are then
      nearly constant over a box: X^4 = 1 exactly at q = 0 for the class-N x ~ a roots); rows also divided by U2^k;
  H: x, y, c23 = (.)/G, c12, c13, w unscaled (corner rows homogeneous in (X, Y, C23): degenerate, see HR);
  HR: H weights with Y = X + G Yp, m2 = m3 - G P (P = -(4/3) S(v)), U3 = i U2 + G V3, rows R12 G^2, R13 G^2, R23 G^4,
      Gc G^3/G, Kp G^5/G in (X, Yp, C12, C13, C23), w from L1.
Every divided row: raw row = e^i v2^j x divided row, v2 = G for O, H, HR and v2 = s for S.
usage: chart_ln_v1.py   (prints lowest monomials, exponent sets, corner rows, the u-row identity)"""
import sys
import os

import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import raw_rows_v1 as CF  # noqa: E402

e, s, G = sp.symbols('e s G', positive=True)
q = s
U2, U3, X, Y, C12, C13, C23, W = CF.U2, CF.U3, CF.X, CF.Y, CF.C12, CF.C13, CF.C23, CF.W
m2, m3, zz2, F = CF.m2, CF.m3, CF.zz2, CF.F
m1s, u2s, u3s, xs, ys, c12s, c13s, c23s, ws = CF.m1s, CF.u2s, CF.u3s, CF.xs, CF.ys, CF.c12s, CF.c13s, CF.c23s, CF.ws
P, V3, Yp, iu, Wi = sp.symbols('P V3 Yp iu Wi')
ROWNAMES = ('r12', 'r13', 'r23', 'Gc', 'L1', 'L2c')
delta = e * s


def weights(chart):
    """substitution dict raw unknown -> weight x chart unknown; O and H use (e, G), S uses (e, s)."""
    if chart == 'O':
        return {m1s: e * G, u2s: e * U2, u3s: e * U3, xs: X, ys: Y, c12s: C12, c13s: C13, c23s: C23, ws: 1 / Wi}
    if chart == 'S':
        return {m1s: e**4 * s**3, u2s: e * U2, u3s: e * U3, xs: delta * X, ys: delta * Y, c12s: delta * C12,
                c13s: delta * C13, c23s: delta * C23, ws: 1 / (delta**3 * Wi)}
    if chart == 'H':
        return {m1s: e * G, u2s: e * U2, u3s: e * U3, xs: X / G, ys: Y / G, c12s: C12, c13s: C13, c23s: C23 / G, ws: W}
    if chart == 'Oa':
        A = e**2 * U2**2
        return {m1s: e * G, u2s: e * U2, u3s: e * U3, xs: A * X, ys: A * Y, c12s: A * C12, c13s: A * C13, c23s: A * C23,
                ws: 1 / (A**3 * Wi)}
    raise ValueError(chart)


VARS = {'O': (e, G), 'S': (e, s), 'H': (e, G), 'Oa': (e, G)}


def divide_lead(expr, name, v1, v2, show=True):
    """expr: Laurent in (v1, v2) with polynomial numerator in the other symbols; returns (i0, j0, divided row, corner row,
    exponent set) with i0, j0 the lowest exponents of v1 = e and of the small variable v2 over all terms (so the divided
    row is a polynomial) and the corner row = the v2^j0 coefficient divided by e^i0."""
    num, den = sp.fraction(sp.together(sp.expand(expr)))
    num = sp.expand(num)
    den = sp.expand(den)
    Pn = sp.Poly(num, v1, v2)
    Pd = sp.Poly(den, v1, v2)
    assert len(Pd.terms()) == 1, (name, den)
    (ed, cd), = Pd.terms()
    assert cd == 1, (name, cd)
    exps = [ex for ex, _ in Pn.terms()]
    i0 = min(ex[0] for ex in exps)
    j0 = min(ex[1] for ex in exps)
    # v2 is the small box variable (G or q), v1 = e stays in [1/4, 1/3]: the corner row is the v2^j0 coefficient, a
    # polynomial in e (unique lowest corner in v2; the e-lowest term of the corner row is reported, not required at i0)
    corner = sp.expand(sum(c * v1**(ex[0] - i0) for ex, c in Pn.terms() if ex[1] == j0))
    assert corner != 0, '%s: zero corner row' % name
    ic = min(ex[0] for ex, _ in Pn.terms() if ex[1] == j0) - i0
    div = sp.expand(sum(c * v1**(ex[0] - i0) * v2**(ex[1] - j0) for ex, c in Pn.terms()))
    rel = sorted(set((ex[0] - i0, ex[1] - j0) for ex in exps))
    if show:
        print('%-5s lowest monomial %s^%d %s^%d (corner row starts at %s^%d) ; exponents of the divided row: %s' % (
            name, v1, i0 - ed[0], v2, j0 - ed[1], v1, ic, rel[:14] + (['...'] if len(rel) > 14 else [])))
    return i0 - ed[0], j0 - ed[1], div, corner, rel


def chart_rows(chart, show=False):
    """the 6 divided fibre rows of chart O, S, Oa (or H, degenerate) and their lowest monomials (i, j) in VARS[chart]
    (Oa: (i, j, k) with the extra U2^k division)."""
    WT = weights(chart)
    v1, v2 = VARS[chart]
    rows, leads = [], []
    for nm in ROWNAMES:
        mult = Wi if (chart in ('O', 'S', 'Oa') and nm in ('L1', 'L2c')) else 1
        ex = sp.expand(CF.RAW[nm].subs(WT) * mult)
        k = 0
        if chart == 'Oa':
            num, den = sp.fraction(sp.together(ex))
            assert sp.Poly(den, U2).is_monomial
            pn = sp.Poly(sp.expand(num), U2)
            k = min(mm[0] for mm in pn.monoms()) - sp.Poly(den, U2).degree()
            ex = sp.expand(ex / U2**k)
        i, j, div, corner, rel = divide_lead(ex, nm, v1, v2, show=show)
        rows.append(div)
        leads.append((i, j, k) if chart == 'Oa' else (i, j))
    return rows, leads


def corner_rows(chart, rows):
    """rows at the corner (G = 0 for O and H, s = 0 for S)."""
    v2 = VARS[chart][1]
    return [sp.expand(r.subs(v2, 0)) for r in rows]


def urow():
    """u-rows: A_s = eqA/e = G + m2 zz2 U2 + m3 U3 and Q with m3^2 eqB/e^2 = G Q + cof A_s (EXACT, asserted)."""
    WT = {m1s: e * G, u2s: e * U2, u3s: e * U3}
    A_s = sp.expand(CF.RAW['eqA'].subs(WT) / e)
    assert sp.expand(A_s - (G + m2 * zz2 * U2 + m3 * U3)) == 0
    eB = sp.expand(CF.RAW['eqB'].subs(WT) / e**2)
    Q = F * U2**2 + 2 * m2**2 * zz2 * U2 + m2 * G + e**3 * U2**2 * (m2 * zz2 * U2 + G)**2
    cof = (e**3 * G * U2**2 + m2) * (m3 * U3 - m2 * zz2 * U2 - G)
    lhs = sp.expand(m3**2 * eB - G * Q.subs(F, (m2**3 * zz2**2 + m3**3) / G) - cof * A_s)
    assert lhs == 0, 'u-row identity'
    return A_s, Q, cof


def kill_forms(chart):
    """kill quantities per chart: O (M5, L0x, num unscaled), S (M5 = delta^3 M5h, L0x = delta L0d, num = delta numd);
    1/w = Wi (O) or delta^3 Wi (S)."""
    WT = weights(chart)
    M5 = CF.M5raw.subs(WT)
    L0 = CF.L0xraw.subs(WT)
    nm = CF.numraw.subs(WT)
    if chart == 'O':
        return sp.expand(M5), sp.expand(L0), sp.expand(nm)
    if chart == 'S':
        return sp.expand(M5 / delta**3), sp.expand(L0 / delta), sp.expand(nm / delta)
    raise ValueError(chart)


def hr_rows():
    """resolved H chart: returns (rows, extra G divisions, kill polys).
    Rows are polynomials in (e, G, m3, P, U2, V3, X, Yp, C12, C13, C23, iu)."""
    I = sp.I
    m1 = e * G
    m2r = m3 - G * P
    U3r = I * U2 + G * V3
    Yr = X + G * Yp
    u2, u3 = e * U2, e * U3r
    x, y, c23 = X / G, Yr / G, C23 / G
    c12, c13 = C12, C13
    R12 = c12**2 * (u2**2 - 1) * (x**2 - u2**2) - u2**2 * x**2
    R13 = c13**2 * (u3**2 - 1) * (y**2 - u3**2) - u3**2 * y**2
    R23 = c23**2 * (u3**2 - u2**2) * (u2**2 * y**2 - u3**2 * x**2) - u2**2 * u3**2 * x**2 * y**2
    Gc = u3**2 * (m1 * u2**2 + m2r * x**3) + m3 * y**3 * u2**2
    Kp = (c12**3 * u3**2 * y**2 * (m1 * u2**2 + m2r) * (u2**4 - x**2)
          + m3 * u2**2 * (c13**3 * x**2 * (u3**4 - y**2) + c23**3 * (u2**4 * y**2 - u3**4 * x**2)))
    raw = [R12 * G**2, R13 * G**2, R23 * G**4, Gc * G**3, Kp * G**5]
    extra = [0, 0, 0, 1, 1]
    out = []
    for k, r in enumerate(raw):
        num, den = sp.fraction(sp.together(sp.expand(r)))
        assert den == 1, 'HR row %d not polynomial (%s)' % (k, den)
        Pn = sp.Poly(sp.expand(num), G)
        low = min(mm[0] for mm in Pn.monoms())
        assert low >= extra[k], 'HR row %d: lowest power of G is %d' % (k, low)
        rr = sp.expand(Pn.as_expr() / G**extra[k])
        out.append(sp.expand(rr.subs(I, iu)))
    # kill: L1 = A1 + w B1 (raw, H weights) times G^3
    L1a = u2**2 * u3**2 * (1 - x**3)
    B1 = (m1 * c12**3 * u2**2 * u3**2 * (u2**2 - 1) + m2r * c12**3 * u3**2 * x**3 * (u2**2 - 1)
          + m3 * c13**3 * u2**2 * x**3 * (u3**2 - 1) + m3 * c23**3 * u2**2 * (u2**2 - u3**2))
    A1s = sp.expand(sp.cancel(L1a * G**3))
    B1s = sp.expand(sp.cancel(B1 * G**3))
    a, b = u2**2, u3**2
    Nk = sp.expand(m2r * C12**3 * (1 - a) * b + m3 * C13**3 * (1 - b) * a)    # M5 = 1/w + Nk/Dk
    Dk = sp.expand(a * b)
    kill = []
    for ex in (A1s, B1s, Nk, Dk):
        num, den = sp.fraction(sp.together(ex))
        assert den == 1, den
        kill.append(sp.expand(ex.subs(I, iu)))
    return out, extra, kill


def main():
    for ch in ('O', 'S', 'H'):
        print('\n== chart %s, weights %s' % (ch, {str(k): v for k, v in weights(ch).items()}))
        rows, leads = chart_rows(ch, show=True)
        cr = corner_rows(ch, rows)
        for nm, r in zip(ROWNAMES, cr):
            print('   corner %-4s %s' % (nm, sp.factor(r)))
        if ch == 'H':
            sl = sp.symbols('sl')
            facs = []
            for r0 in cr:
                r1 = sp.expand(r0.subs({X: sl * X, Y: sl * Y, C23: sl * C23}, simultaneous=True))
                facs.append(sp.factor(sp.cancel(r1 / r0)) if r0 != 0 else None)
            print('   corner rows under (X, Y, C23) -> sl (X, Y, C23) scale by: %s' % facs)
    A_s, Q, cof = urow()
    print('\nu-row: A_s = %s ; Q = %s ; m3^2 eqB/e^2 = G Q + cof A_s with D = G F: exact' % (A_s, Q))
    for ch in ('O', 'S'):
        M5, L0, nm = kill_forms(ch)
        tag = '' if ch == 'O' else 'h'
        print('kill forms %s: M5%s = %s ; L0 = %s ; num = %s' % (ch, tag, M5, L0, nm))
    rows, extra, kill = hr_rows()
    for k, r in enumerate(rows):
        print('HR row %d: %d terms, extra G division %d' % (k, len(sp.Add.make_args(r)), extra[k]))


