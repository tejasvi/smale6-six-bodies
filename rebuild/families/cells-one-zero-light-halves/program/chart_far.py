"""chart_far.py: the far chart, a system of 11 polynomial equations in 11 unknowns with the same parameters (mu, eta, ka) as chart_near.py, for solutions away from the surface eta = 0 at large m3,
where om ~ 100 and u, v, W ~ 1e-7.  e = 1 - eta - mu, m0 = eta + mu.  The unknowns are the products that occur: al = om a, be = om b, S = om mu, w = om^3 W, U = om^3 u, V = om^3 v, and z, R03, G,
R23, k as before; Y = eta / om is eliminated.  The equations are those of chart_near.py (2 to 12) times powers of om, the fourth divided by mu.  All unknowns are of size 1 or smaller there; for
om != 0 and mu != 0 the solutions are the same."""
NX, NP, PARAMS = 11, 3, ('mu', 'eta', 'ka')
XN = ('al', 'be', 'S', 'z', 'R03', 'G', 'R23', 'w', 'k', 'U', 'V')


def rows(x, p):
    al, be, S, z, R03, G, R23, w, k, U, V = x
    mu, eta, ka = p
    m0 = eta + mu; e = 1 - m0; mu2 = mu * mu; e2 = e * e; e3 = e2 * e; e6 = e3 * e3
    A = al * (3 + al * (3 + al)); A2 = al * (2 + al); B = be * (3 + be * (3 + be)); B2 = be * (2 + be)
    A3 = 1 + A; Aq = 1 + A2; B3 = 1 + B; Bq = 1 + B2; b1 = 1 + be
    S2 = S * S; eS3 = e3 * (S2 * S); M = eS3 * (mu2 * mu); mB = mu2 * (mu * B3); zG = z * G; dR = R23 - R03; e1 = 1 + e + A; kz = ka * z; ew = e3 * w
    T7 = m0 * A - eta * e1 - (m0 * (1 + e)) * be - A2 - A2 * be + mu * (e1 * U) + e2 * (b1 * V)
    T8 = A2 - e * A - mu2 * B2 - e * (mu * B) + eta * (2 * m0 - eta + e) - (e * (V * A3) + mu2 * (U * Bq) + e * (mu * (V * B3)))
    return [mu * B - A - eta + mu * (eS3 * kz),
            k * T7 - e * (S * (Aq * (kz * zG))),
            k * T8 + mu * (S * (Aq * (Bq * (kz * dR)))),
            Aq * (mu * (B3 * dR) + e * zG - 2 * (mu * (eS3 * (kz * R03)))) - (e3 * mu) * (S2 * (k * (mu * (1 + U) + e * (b1 * (1 + V))))),
            w * B3 - eS3,
            k * ((k * (1 + w)) * (k * (1 + w))) - 1,
            (U * (3 + U * (3 + U))) * ((A3 - M) * (A3 - M)) - 2 * (A3 * M) + M * M - (A3 * A3) * (w * (2 + w)),
            (V * (3 + V * (3 + V))) * ((A3 - ew) * (A3 - ew)) - 2 * (A3 * ew) + ew * ew - (A3 * A3) * (w * (2 + w)),
            R03 * ((R03 * (e3 - A3 * z)) * (R03 * (e3 - A3 * z))) - e6,
            e6 * (G * (3 * (R03 * R03) + zG * (3 * R03 + zG)) * ((1 + z) * (1 + z))) + (R03 * R03 * R03) * ((e3 + A3) * (2 * e3 + z * (e3 - A3))),
            R23 * ((R23 * (e3 + mB * z)) * (R23 * (e3 + mB * z))) - e6]


def from_e3p(x, p):
    o, Y, a, b, z, R03, G, R23, W, k, u, v = x; mu = p[0]; o3 = o ** 3
    return [o * a, o * b, o * mu, z, R03, G, R23, o3 * W, k, o3 * u, o3 * v]
