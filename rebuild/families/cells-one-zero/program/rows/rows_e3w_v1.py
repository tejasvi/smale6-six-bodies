"""rows_e3w_v1.py: far chart rows_e3f_v1 made regular at m3 = infinity: parameters (w, eta, ka) with mu = w^3 (w = m3^(-1/6)), unknowns b = w be, s = w S in place of be, S (be and S grow like 1 / w away from the surface).
Unknowns (al, b, s, z, R03, G, R23, W, k, U, V).  Rows = those of rows_e3f_v1 with row 2 (index 1) times w and row 5 (index 4) times mu; polynomial, and regular at w = 0."""
NX, NP, PARAMS = 11, 3, ('w', 'eta', 'ka')
XN = ('al', 'b', 's', 'z', 'R03', 'G', 'R23', 'W', 'k', 'U', 'V')


def rows(x, p):
    al, b, s, z, R03, G, R23, W, k, U, V = x
    w, eta, ka = p
    w2 = w * w; mu = w2 * w; mu2 = mu * mu
    m0 = eta + mu; e = 1 - m0; e2 = e * e; e3 = e2 * e; e6 = e3 * e3
    A = al * (3 + al * (3 + al)); A2 = al * (2 + al); BB = b * (3 * w2 + b * (3 * w + b)); b2 = b * (2 * w + b); w4 = w2 * w2
    A3 = 1 + A; Aq = 1 + A2; m3 = mu + BB; wb = w + b; s2 = s * s; es3 = e3 * (s2 * s); M = es3 * mu2; mB = mu2 * m3
    zG = z * G; dR = R23 - R03; e1 = 1 + e + A; kz = ka * z; ew = e3 * W
    T7 = w * (m0 * A - eta * e1 - A2 + mu * (e1 * U)) - (m0 * (1 + e) + A2) * b + e2 * (wb * V)
    T8 = A2 - e * A - w4 * b2 - e * BB + eta * (2 * m0 - eta + e) - (e * (V * A3) + U * (mu2 + w4 * b2) + e * (V * m3))
    return [BB - A - eta + es3 * kz,
            k * T7 - e * (s * (Aq * (kz * zG))),
            k * T8 + (s * (w2 + b2)) * (Aq * (kz * dR)),
            Aq * (m3 * dR + e * zG - 2 * (es3 * (kz * R03))) - e3 * (s2 * (k * (w * (mu * (1 + U)) + e * (wb * (1 + V))))),
            W * m3 - es3,
            k * ((k * (1 + W)) * (k * (1 + W))) - 1,
            (U * (3 + U * (3 + U))) * ((A3 - M) * (A3 - M)) - 2 * (A3 * M) + M * M - (A3 * A3) * (W * (2 + W)),
            (V * (3 + V * (3 + V))) * ((A3 - ew) * (A3 - ew)) - 2 * (A3 * ew) + ew * ew - (A3 * A3) * (W * (2 + W)),
            R03 * ((R03 * (e3 - A3 * z)) * (R03 * (e3 - A3 * z))) - e6,
            e6 * (G * (3 * (R03 * R03) + zG * (3 * R03 + zG)) * ((1 + z) * (1 + z))) + (R03 * R03 * R03) * ((e3 + A3) * (2 * e3 + z * (e3 - A3))),
            R23 * ((R23 * (e3 + mB * z)) * (R23 * (e3 + mB * z))) - e6]


def from_e3f(x, w):
    y = list(x); y[1] = y[1] * w; y[2] = y[2] * w; return y
