"""nz_holdw_v2.py (nz_holdw_v1.py with the quantities 14, 15): the sixteen hold quantities of nz_holdf_v1.py in the form REGULAR at w = 0 for
rows_e3w_v1 (unknowns al, b, s, z, R03, G, R23, W, k, U, V; p = (w, eta, ka), mu = w^3, b = w be, s = w S):
0 w^2 N3 = s^2 e^4 k (1 + V); 1 w^2 N13 = s^2 e^2 k (1 + al)^2; 2 w^2 Dq = (1 + al)^2 (w + b)^2; 3 R23; 4 R03; 5 R03 + z G; 6 z; 7 k; 8 e; 9 mu = w^3; 10 ka;
11 mu + eta; 12 w^2 N01 = w^4 s^2 e^2 k (1 + U) (w + b)^2; 13 w S = s.  (Quotients 0/2, 1/2, 12/2 are those of the far chart; e = 1 - eta - mu.)
14 N = c z (2 e^3 + mu^2 c z), 15 D = (e^3 + mu^2 c z)^2 (1 + R23 + R23^2), c = (w + b)^3 = mu (1 + be)^3 (
from the row of R23, R23^3 (e^3 + mu^2 c z)^2 = e^6, at a zero 1 - R23 = mu^2 N / D; both regular at w = 0, D about 3 e^6)."""
NX = 11


def nz(x, p):
    al, b, s, z, R03, G, R23, W, k, U, V = [x[i] for i in range(11)]
    w, eta, ka = p[0], p[1], p[2]
    w2 = w * w
    mu = w2 * w
    h = eta + mu
    e = 1 - h
    e2 = e * e
    a1 = 1 + al
    wb = w + b
    A2 = a1 * a1
    B2 = wb * wb
    t = (s * s) * (e2 * k)
    o = 0 * al
    e3 = e2 * e
    cz = (B2 * wb) * z
    mz = (mu * mu) * cz
    g = e3 + mz
    return [(t * e2) * (1 + V), t * A2, A2 * B2, R23 + o, R03 + o, R03 + z * G, z + o, k + o, e, mu + o, ka + o, h, ((t * (w2 * w2)) * (1 + U)) * B2, s + o,
            cz * (2 * e3 + mz), (g * g) * (1 + (R23 + R23 * R23))]
