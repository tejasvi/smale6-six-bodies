"""rows_ntc_v1.py: the NT septic chart on the e-pins (NTep, sig = +1) in COMPACT form, same values as fam_ne_v1.rows_NTep and fam_ne_kills_v1.kills_NTep (exact, checked by
check_ntc_v1.py).  Notation: a = U2^2, b = X^2, G = e^5 S12, U3 = i U2 + G V3, A3 = V3 (2 i U2 + G V3), a3 = U3^2 = -a + G A3, Yc = X + e^2 Yp, b3 = Yc^2 = b + e^2 B3, C12 = X + e^2 P12, C13 = Yc + e^2 P13.
Works on any ring elements with + - * and small integers."""


def common(e, S12, m3, P, U2, V3, X, Yp, P12, P13, iu):
    d = {}
    e2 = e * e
    e3S = (e2 * e) * S12
    G = e2 * e3S
    a = U2 * U2
    b = X * X
    A3 = V3 * (2 * (iu * U2) + G * V3)
    a3 = G * A3 - a
    Yc = X + e2 * Yp
    b3 = Yc * Yc
    C12 = X + e2 * P12
    C13 = Yc + e2 * P13
    D12 = P12 * (C12 + X)            # C12^2 = b + e^2 D12
    D13 = P13 * (C13 + Yc)           # C13^2 = b3 + e^2 D13
    c12q = b + e2 * D12
    c13q = b3 + e2 * D13
    ab = a * b
    ab3 = a3 * b3
    m2 = m3 - G * P
    B3 = Yp * (X + Yc)               # b3 = b + e^2 B3
    XY = X * Yc
    Y3 = Yp * (b + XY + b3)          # Yc^3 = X^3 + e^2 Y3
    K12 = P12 * (c12q + C12 * X + b)     # C12^3 = X^3 + e^2 K12
    K13 = P13 * (c13q + C13 * Yc + b3)   # C13^3 = Yc^3 + e^2 K13
    c12c = c12q * C12
    c13c = c13q * C13
    a2 = a * a
    w0 = a2 - b
    Z3 = e3S * (A3 * (2 * a - G * A3))   # a3^2 = a2 - e^2 Z3
    H3 = B3 + Z3                      # a3^2 - b3 = w0 - e^2 H3
    d.update(e2=e2, e3S=e3S, G=G, a=a, b=b, A3=A3, a3=a3, Yc=Yc, b3=b3, C12=C12, C13=C13, D12=D12, D13=D13, c12q=c12q, c13q=c13q, ab=ab, ab3=ab3, m2=m2, B3=B3, Y3=Y3, K12=K12, K13=K13, c12c=c12c, c13c=c13c,
             a2=a2, w0=w0, Z3=Z3, H3=H3)
    return d


def rows_c(e, S12, m3, P, U2, V3, X, Yp, P12, P13, C23, Wi, iu, d=None):
    d = d or common(e, S12, m3, P, U2, V3, X, Yp, P12, P13, iu)
    e2, e3S, a, b, A3, a3, b3, ab, ab3, m2 = (d[k] for k in ('e2', 'e3S', 'a', 'b', 'A3', 'a3', 'b3', 'ab', 'ab3', 'm2'))
    r12 = d['D12'] * a + d['c12q'] * (e2 * ab - d['a2'] - b)
    a32 = a3 * a3
    r13 = d['D13'] * a3 + d['c13q'] * (e2 * ab3 - a32 - b3)
    c23q = C23 * C23
    aa3 = a * a3
    r23 = c23q * ((a3 - a) * (a * b3 - a3 * b)) - aa3 * (b * b3)
    X3 = b * X
    mA = m2 * A3
    r_G = S12 * aa3 + e3S * (X3 * (mA + P * a)) + m3 * (a * d['Y3'])
    m3c23 = m3 * (c23q * C23)
    e4 = e2 * e2
    x3 = (e4 * e2) * X3              # x^3 = e^6 X^3
    e2a1 = e2 * a - 1
    L1 = aa3 * ((1 - x3) * Wi) + m3c23 * (a * (a - a3)) + (e4 * X3) * (m2 * (d['c12c'] * (a3 * e2a1)) + m3 * (d['c13c'] * (a * (e2 * a3 - 1)))) + ((e4 * e2) * S12) * (d['c12c'] * (aa3 * e2a1))
    J = e3S * a * e2                 # e^3 G a = e^2 m1 a  (M = m2 + e^3 G a)
    J = J * (e2 * e)
    M = m2 + J
    m3ab = m3 * ab
    br = m3ab * (d['Y3'] + d['K13'] - d['K12']) + d['c12c'] * (e3S * (A3 * (b3 * M) - ab * ((e2 * e) * a - P)) - a * (d['B3'] * M))
    Kp = d['w0'] * br - m3ab * (d['c13c'] * d['H3']) + m3c23 * (a * (d['a2'] * d['B3'] + d['Z3'] * b))
    return [r12, r13, r23, r_G, L1, Kp]


def kills_c(e, S12, m3, P, U2, V3, X, Yp, P12, P13, iu, d=None):
    """L0n, L0d (= a a3 b b3, so L0d of fam_ne_kills_v1 up to its sign), numn"""
    d = d or common(e, S12, m3, P, U2, V3, X, Yp, P12, P13, iu)
    a, b, A3, a3, b3, ab, ab3, m2, e3S = (d[k] for k in ('a', 'b', 'A3', 'a3', 'b3', 'ab', 'ab3', 'm2', 'e3S'))
    m3ab = m3 * ab
    br = m3ab * (d['Y3'] + d['K13'] - d['K12']) + d['c12c'] * (e3S * (A3 * (b3 * m2) + ab * P) - a * (d['B3'] * m2))
    L0n = d['w0'] * br - m3ab * (d['c13c'] * d['H3'])
    L0d = ab * ab3
    numn = S12 + e3S * (m3 * (A3 * d['Yc']) - P * (a * X)) - m3 * (a * Yp)
    return L0n, L0d, numn
