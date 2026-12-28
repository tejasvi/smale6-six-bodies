#!/usr/bin/env python3
"""chart_famA_v1: EXACT (sympy) family-A upper-neck chart rows.
  Weights (rho = r^(1/3), dn = neck d):
  m1 = rho^3 dn^4, u2 = rho^3 dn U2, u3 = rho^3 dn U3, x = rho^3 dn^2 X, y = rho^3 dn^2 Y, c12 = rho^3 dn^2 C12,
  c13 = rho^3 dn^2 C13, c23 = rho dn^2 C23, w = W/(rho^3 dn^6).
Base data m2, m3, zz2 (MP: zz3 = 1) and F with m2^3 zz2^2 + m3^3 = dn^3 F (D = dn^3 F) are free symbols here.
Prints, per row, the leading monomial, the exponent set of the divided row and its value at rho = dn = 0."""
import sympy as sp

rho, dn = sp.symbols('rho dn', positive=True)
U2, U3, X, Y, C12, C13, C23, W = sp.symbols('U2 U3 X Y C12 C13 C23 W')
m2, m3, zz2, F, kT, sig, kap = sp.symbols('m2 m3 zz2 F kT sigma kappa')
m1s, u2s, u3s, xs, ys, c12s, c13s, c23s, ws = sp.symbols('m1 u2 u3 x y c12 c13 c23 w')

# ---------------------------------------------------------------- raw rows (U0V1 at d = 1, mu = m1), cleared forms
RAW = dict(
    eqA=m1s + m2 * zz2 * u2s + m3 * u3s,
    eqB=m1s * u2s**2 * u3s**2 + m2 * u3s**2 + m3 * u2s**2,
    r12=c12s**2 * (u2s**2 - 1) * (xs**2 - u2s**2) - u2s**2 * xs**2,
    r13=c13s**2 * (u3s**2 - 1) * (ys**2 - u3s**2) - u3s**2 * ys**2,
    r23=c23s**2 * (u3s**2 - u2s**2) * (u2s**2 * ys**2 - u3s**2 * xs**2) - u2s**2 * u3s**2 * xs**2 * ys**2,
    Gc=m1s * u2s**2 * u3s**2 + m2 * xs**3 * u3s**2 + m3 * ys**3 * u2s**2,            # G u2^2 u3^2
    L1=u2s**2 * u3s**2 * (1 - xs**3) + ws * (m1s * c12s**3 * u2s**2 * u3s**2 * (u2s**2 - 1)
                                             + m2 * c12s**3 * u3s**2 * xs**3 * (u2s**2 - 1)
                                             + m3 * c13s**3 * u2s**2 * xs**3 * (u3s**2 - 1)
                                             + m3 * c23s**3 * u2s**2 * (u2s**2 - u3s**2)),
)
_B2 = -(-c12s**3 * m1s * u2s**4 * u3s**2 * ys**2 + c12s**3 * m1s * u2s**2 * u3s**2 * xs**2 * ys**2
        + c12s**3 * m2 * u2s**4 * u3s**2 * xs**3 * ys**2 - c12s**3 * m2 * u2s**4 * u3s**2 * ys**2
        - c12s**3 * m2 * u2s**2 * u3s**2 * xs**3 * ys**2 + c12s**3 * m2 * u3s**2 * xs**2 * ys**2
        + c13s**3 * m3 * u2s**4 * u3s**2 * xs**3 * ys**2 - c13s**3 * m3 * u2s**4 * xs**3 * ys**2
        - c13s**3 * m3 * u2s**2 * u3s**4 * xs**2 + c13s**3 * m3 * u2s**2 * xs**2 * ys**2
        - c23s**3 * m3 * u2s**4 * u3s**2 * ys**2 + c23s**3 * m3 * u2s**2 * u3s**4 * xs**2)
RAW['L2c'] = -u2s**2 * (1 - xs**3) * (u2s**2 * u3s**2 * ys**2) + ws * _B2     # L2 u2^2 u3^2 y^2
RAW['Kpc'] = (c12s**3 * u3s**2 * ys**2 * (m1s * u2s**2 + m2) * (u2s**4 - xs**2) + m3 * c13s**3 * u2s**2 * xs**2 * (u3s**4 - ys**2)
              + m3 * c23s**3 * u2s**2 * (u2s**4 * ys**2 - u3s**4 * xs**2))           # Kp u2^2 y^2
M5raw = 1 / ws - m2 * c12s**3 * (u2s**2 - 1) / u2s**2 - m3 * c13s**3 * (u3s**2 - 1) / u3s**2
L0xraw = m2 * c12s**3 * (u2s**2 / xs**2 - 1 / u2s**2) + m3 * c13s**3 * (u3s**2 / ys**2 - 1 / u3s**2)
numraw = m1s + m2 * u2s**2 * xs + m3 * u3s**2 * ys

WT = {m1s: rho**3 * dn**4, u2s: rho**3 * dn * U2, u3s: rho**3 * dn * U3, xs: rho**3 * dn**2 * X, ys: rho**3 * dn**2 * Y,
      c12s: rho**3 * dn**2 * C12, c13s: rho**3 * dn**2 * C13, c23s: rho * dn**2 * C23, ws: W / (rho**3 * dn**6)}


def divide_lead(expr, name, show=True):
    """expr: rational in rho, dn with polynomial numerator in the other symbols; returns (lead monomial, divided row)."""
    num, den = sp.fraction(sp.together(sp.expand(expr)))
    num = sp.expand(num)
    den = sp.expand(den)
    P = sp.Poly(num, rho, dn)
    Pd = sp.Poly(den, rho, dn)
    assert len(Pd.terms()) == 1, (name, den)
    (ed, cd), = Pd.terms()
    exps = [e for e, _ in P.terms()]
    i0 = min(e[0] for e in exps)
    j0 = min(e[1] for e in exps)
    corner = P.coeff_monomial((i0, j0))
    assert corner != 0, '%s: no unique lowest corner (i0 %d, j0 %d)' % (name, i0, j0)
    lead = rho**(i0 - ed[0]) * dn**(j0 - ed[1]) / cd
    div = sp.expand(sp.Poly(sum(c * rho**(e[0] - i0) * dn**(e[1] - j0) for e, c in P.terms()), rho, dn).as_expr())
    rel = sorted(set((e[0] - i0, e[1] - j0) for e in exps))
    if show:
        print('%-5s lead monomial %s ; exponents (rho, dn) of the divided row: %s' % (name, lead, rel))
        print('      corner value: %s' % sp.factor(corner))
    return lead, div, corner, rel


def main():
    out = {}
    for name in ('eqA', 'r12', 'r13', 'r23', 'Gc', 'L1', 'L2c', 'Kpc'):
        e = RAW[name].subs(WT)
        out[name] = divide_lead(e, name)
    # u2-row Q: m3^2 eqB with m3 u3 = -(m2 zz2 u2 + m1) (eqA), divided by dn^3 after D = m2^3 zz2^2 + m3^3 = dn^3 F
    A_s = out['eqA'][1]                      # dn^3 + m2 zz2 U2 + m3 U3
    print('eqA divided row:', A_s)
    eB = sp.expand(RAW['eqB'].subs(WT) / (rho**6 * dn**2))
    m3U3 = -(m2 * zz2 * U2 + dn**3)          # from A_s = 0
    Qfull = sp.expand(m3**2 * eB)
    Qfull = sp.expand(Qfull.subs(U3, m3U3 / m3))
    Qfull = sp.expand(Qfull.subs(m3**3, dn**3 * F - m2**3 * zz2**2))
    Q = sp.expand(sp.cancel(Qfull / dn**3))
    print('Q (u2-row) =', sp.collect(Q, [rho, dn]))
    Qref = rho**9 * dn**3 * U2**2 * (m2 * zz2 * U2 + dn**3)**2 + F * U2**2 + 2 * m2**2 * zz2 * U2 + m2 * dn**3
    print('Q matches the closed form:', sp.expand(Q - Qref) == 0)
    # identity check: m3^2 eqB_s - Q dn^3 is a multiple of A_s and of the D relation
    lhs = sp.expand(m3**2 * eB - dn**3 * Qref)
    lhs = sp.expand(lhs.subs(F, (m2**3 * zz2**2 + m3**3) / dn**3))
    qq, rr = sp.div(sp.Poly(lhs, U3), sp.Poly(m3 * U3 + m2 * zz2 * U2 + dn**3, U3))
    print('m3^2 eqB_s - dn^3 Q = (A_s) * cofactor + remainder, remainder == 0:', sp.expand(rr.as_expr()) == 0)
    # kill quantities
    for nm, ex in (('M5', M5raw), ('L0x', L0xraw), ('num', numraw)):
        e = ex.subs(WT)
        out[nm] = divide_lead(e, nm)
    T3 = sp.expand(kT * L0xraw.subs(WT) - numraw.subs(WT))
    out['T3'] = divide_lead(T3, 'T3')
    # family-A initial system at the corner: C12 = sig X, C13 = sig Y, Y = kap X
    print('\n== corner values on the family-A slice')
    for nm in ('r12', 'r13', 'r23', 'Gc', 'L1', 'L2c', 'Kpc', 'M5', 'L0x', 'num', 'T3'):
        c = out[nm][2]
        print('%-4s %s' % (nm, sp.factor(c)))


