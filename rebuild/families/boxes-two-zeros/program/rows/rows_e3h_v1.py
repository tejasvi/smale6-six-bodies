"""rows_e3h_v1.py: the FAR chart rows_e3f_v1 made regular at infinite m2 (order 132; order 123: infinite m3): nu = m2^(-1/6), mu = nu^3.
Unknowns: al, bb = nu (1 + be), ss = nu S, z, R03, G, rr = (1 - R23) / nu^6, w, k, U, V.  Parameters (nu, eta, ka); e = 1 - eta - nu^3.
Rows = rows of rows_e3f_v1 at be = bb / nu - 1, S = ss / nu, R23 = 1 - nu^6 rr, row 1 times nu, row 4 times nu^3, row 10 divided by nu^6 (checked exactly, check_e3h_v1.py): polynomials in nu, no pole; for nu != 0 the zeros are the same."""
NX, NP, PARAMS = 11, 3, ('nu', 'eta', 'ka')
XN = ('al', 'bb', 'ss', 'z', 'R03', 'G', 'rr', 'w', 'k', 'U', 'V')


def rows(x, p):
    al, bb, ss, z, R03, G, rr, w, k, U, V = x
    nu, eta, ka = p
    n2 = nu * nu; mu = n2 * nu; n4 = n2 * n2; n6 = mu * mu
    m0 = eta + mu; e = 1 - m0; e2 = e * e; e3 = e2 * e; e6 = e3 * e3
    A = al * (3 + al * (3 + al)); A2 = al * (2 + al); A3 = 1 + A; Aq = 1 + A2
    b2 = bb * bb; b3 = b2 * bb; s2 = ss * ss; q = e3 * (s2 * ss)
    zG = z * G; kz = ka * z; R23 = 1 - n6 * rr; dR = R23 - R03; e1 = 1 + e + A; ew = e3 * w; M = n6 * q; nb = n4 * b2; bz = b3 * z
    T7 = nu * (m0 * A - eta * e1 + m0 * (1 + e) + mu * (e1 * U)) - bb * (m0 * (1 + e) + A2 - e2 * V)
    T8 = A2 - e * A - nb + n6 - e * (b3 - mu) + eta * (2 * m0 - eta + e) - (e * (V * A3) + nb * U + e * (V * b3))
    return [b3 - mu - A - eta + q * kz,
            k * T7 - e * (ss * (Aq * (kz * zG))),
            k * T8 + (ss * b2) * (Aq * (kz * dR)),
            Aq * (b3 * dR + e * zG - 2 * (q * (kz * R03))) - (e3 * s2) * (k * (n4 * (1 + U) + (e * bb) * (1 + V))),
            w * b3 - q,
            k * ((k * (1 + w)) * (k * (1 + w))) - 1,
            (U * (3 + U * (3 + U))) * ((A3 - M) * (A3 - M)) - 2 * (A3 * M) + M * M - (A3 * A3) * (w * (2 + w)),
            (V * (3 + V * (3 + V))) * ((A3 - ew) * (A3 - ew)) - 2 * (A3 * ew) + ew * ew - (A3 * A3) * (w * (2 + w)),
            R03 * ((R03 * (e3 - A3 * z)) * (R03 * (e3 - A3 * z))) - e6,
            e6 * (G * (3 * (R03 * R03) + zG * (3 * R03 + zG)) * ((1 + z) * (1 + z))) + (R03 * R03 * R03) * ((e3 + A3) * (2 * e3 + z * (e3 - A3))),
            (R23 * R23 * R23) * (bz * (2 * e3 + n6 * bz)) - e6 * (rr * (3 - (n6 * rr) * (3 - n6 * rr)))]


def nzq(x, p):
    """scaled quantities of the hold kill: 0 N3', 1 N13', 2 Dq' = (1 + al)^2 bb^2, 3 rr, 4 R03, 5 R03 + z G, 6 z, 7 k, 8 e, 9 nu, 10 ka, 11 mu + eta, 12 N01', 13 ss; N3'/Dq' = N3/Dq, N13'/Dq' = N13/Dq, N01'/Dq' = N01/Dq"""
    al, bb, ss, z, R03, G, rr, w, k, U, V = x
    nu, eta, ka = p
    n2 = nu * nu; h = eta + n2 * nu; e = 1 - h; e2 = e * e; a1 = 1 + al; A2 = a1 * a1; B2 = bb * bb; t = (ss * ss) * (e2 * k); o = 0 * al
    return [(t * e2) * (1 + V), t * A2, A2 * B2, rr + o, R03 + o, R03 + z * G, z + o, k + o, e, nu + o, ka + o, h, ((t * (n2 * n2)) * (1 + U)) * B2, ss + o]


def from_f(x, nu): return [x[0], nu * (1 + x[1]), nu * x[2], x[3], x[4], x[5], (1 - x[6]) / nu ** 6, x[7], x[8], x[9], x[10]]
def to_f(x, nu): return [x[0], x[1] / nu - 1, x[2] / nu, x[3], x[4], x[5], 1 - nu ** 6 * x[6], x[7], x[8], x[9], x[10]]
