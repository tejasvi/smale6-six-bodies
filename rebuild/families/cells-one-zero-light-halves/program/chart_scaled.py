"""chart_scaled.py: the far chart scaled for large m3, regular down to m3 = infinity; used only to follow solutions to the nodes of a cell (scaled_nodes.py).
Parameters mu = sqrt(m1/m3), t = 1 - eta = sqrt(x), sk = 1/sqrt(m3) (ka = sk^2).  Unknowns al be S z1 R03 G1 R1 w k U V D with z = -1 + sk^3 z1, G = G1 / ka, R23 = R1 / ka,
e^3 - mu^3 (1 + be)^3 = sk^3 D.  The equations are those of chart_far.py (the fourth times ka; the last two after division by the powers of sk that cancel) and the one for D.
For sk != 0 the solutions are the same."""
NX, NP, PARAMS = 12, 3, ("mu", "t", "sk")
XN = ('al', 'be', 'S', 'z1', 'R03', 'G1', 'R1', 'w', 'k', 'U', 'V', 'D')


def rows(x, p):
    al, be, S, z1, R03, G1, R1, w, k, U, V, D = x
    mu, t_, sk = p; eta = 1 - t_; ka = sk * sk; s3 = ka * sk; z = s3 * z1 - 1
    m0 = eta + mu; e = 1 - m0; mu2 = mu * mu; e2 = e * e; e3 = e2 * e; e6 = e3 * e3
    A = al * (3 + al * (3 + al)); A2 = al * (2 + al); B = be * (3 + be * (3 + be)); B2 = be * (2 + be)
    A3 = 1 + A; Aq = 1 + A2; B3 = 1 + B; Bq = 1 + B2; b1 = 1 + be
    S2 = S * S; eS3 = e3 * (S2 * S); M = eS3 * (mu2 * mu); mB = mu2 * (mu * B3); zG = z * G1; dR = R1 - ka * R03; e1 = 1 + e + A; kz = ka * z; ew = e3 * w
    T7 = m0 * A - eta * e1 - (m0 * (1 + e)) * be - A2 - A2 * be + mu * (e1 * U) + e2 * (b1 * V)
    T8 = A2 - e * A - mu2 * B2 - e * (mu * B) + eta * (2 * m0 - eta + e) - (e * (V * A3) + mu2 * (U * Bq) + e * (mu * (V * B3)))
    return [mu * B - A - eta + mu * (eS3 * kz),
            k * T7 - e * (S * (Aq * (z * zG))),
            k * T8 + mu * (S * (Aq * (Bq * (z * dR)))),
            Aq * (mu * (B3 * dR) + e * zG - 2 * (ka * (mu * (eS3 * (kz * R03))))) - ka * ((e3 * mu) * (S2 * (k * (mu * (1 + U) + e * (b1 * (1 + V)))))),
            w * B3 - eS3,
            k * ((k * (1 + w)) * (k * (1 + w))) - 1,
            (U * (3 + U * (3 + U))) * ((A3 - M) * (A3 - M)) - 2 * (A3 * M) + M * M - (A3 * A3) * (w * (2 + w)),
            (V * (3 + V * (3 + V))) * ((A3 - ew) * (A3 - ew)) - 2 * (A3 * ew) + ew * ew - (A3 * A3) * (w * (2 + w)),
            R03 * ((R03 * (e3 - A3 * z)) * (R03 * (e3 - A3 * z))) - e6,
            e6 * ((G1 * (3 * ((ka * R03) * (ka * R03)) + zG * (3 * (ka * R03) + zG))) * (z1 * z1)) + (R03 * R03 * R03) * ((e3 + A3) * (e3 + A3 + s3 * (z1 * (e3 - A3)))),
            R1 * ((R1 * (D + mB * z1)) * (R1 * (D + mB * z1))) - e6,
            s3 * D - (e3 - mB)]
