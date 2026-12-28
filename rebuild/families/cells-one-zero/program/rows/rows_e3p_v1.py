"""rows_e3p_v1.py: chart E3K with the surface distance itself as parameter: p = (mu, eta, ka), mu = m3^(-1/2) (heavy partner), eta = 1 - sqrt(x), x = m0 (m1^(-1/2) + m3^(-1/2))^2,
so e = 1 - eta - mu, m0 := 1 - e = eta + mu, y = eta / m0; unknown yh is replaced by Y = m0 yh (eta = om Y).  Polynomial and regular at e = 1 (m1 = m0), where E3K's y is infinite.  Unknowns (om, Y, a, b, z, R03, G, R23, W, k, u, v)."""
NX, NP, PARAMS = 12, 3, ('mu', 'eta', 'ka')
XN = ('om', 'Y', 'a', 'b', 'z', 'R03', 'G', 'R23', 'W', 'k', 'u', 'v')


def rows(x, p):
    o, Y, a, b, z, R03, G, R23, W, k, u, v = x
    mu, eta, ka = p
    m0 = eta + mu; e = 1 - m0; mu2 = mu * mu; e2 = e * e; e3 = e2 * e; e6 = e3 * e3; o2 = o * o; o3 = o2 * o
    oa = o * a; ob = o * b
    A = a * (3 + oa * (3 + oa)); A2 = a * (2 + oa); B = b * (3 + ob * (3 + ob)); B2 = b * (2 + ob)
    A3 = 1 + o * A; Aq = 1 + o * A2; B3 = 1 + o * B; Bq = 1 + o * B2; b1 = 1 + ob
    e3m3 = e3 * (mu2 * mu); e3m4 = e3m3 * mu; e3m6 = e3m4 * mu2; mB = mu2 * (mu * B3); zG = z * G; dR = R23 - R03; e1A = 1 + e + o * A; kz = ka * z; eW = e3 * W
    T7 = m0 * A - Y * e1A - (m0 * (1 + e)) * b - A2 - o * (A2 * b) + o2 * (u * (mu * e1A) + e2 * (v * b1))
    T8 = A2 - e * A - mu2 * B2 - e * (mu * B) + Y * (2 * m0 - eta + e) - o2 * (e * (v * A3) + mu2 * (u * Bq) + e * (mu * (v * B3)))
    return [o * Y - eta,
            mu * B - A - Y + o2 * (e3m4 * kz),
            k * T7 - (e * mu) * (Aq * (kz * zG)),
            k * T8 + mu2 * (Aq * (Bq * (kz * dR))),
            (Aq * mu) * (mu * (B3 * dR) + e * zG - 2 * (o3 * (e3m4 * (kz * R03)))) - (e3m4 * o2) * (k * (mu * (1 + o3 * u) + e * (b1 * (1 + o3 * v)))),
            W * B3 - e3m3,
            k * ((k * (1 + o3 * W)) * (k * (1 + o3 * W))) - 1,
            (u * (3 + o3 * (u * (3 + o3 * u)))) * ((A3 - o3 * e3m6) * (A3 - o3 * e3m6)) - 2 * (A3 * e3m6) + o3 * (e3m6 * e3m6) - (A3 * A3) * (W * (2 + o3 * W)),
            (v * (3 + o3 * (v * (3 + o3 * v)))) * ((A3 - o3 * eW) * (A3 - o3 * eW)) - 2 * (A3 * eW) + o3 * (eW * eW) - (A3 * A3) * (W * (2 + o3 * W)),
            R03 * ((R03 * (e3 - A3 * z)) * (R03 * (e3 - A3 * z))) - e6,
            e6 * (G * (3 * (R03 * R03) + zG * (3 * R03 + zG)) * ((1 + z) * (1 + z))) + (R03 * R03 * R03) * ((e3 + A3) * (2 * e3 + z * (e3 - A3))),
            R23 * ((R23 * (e3 + mB * z)) * (R23 * (e3 + mB * z))) - e6]
