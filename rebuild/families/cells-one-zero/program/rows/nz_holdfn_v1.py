"""nz_holdfn_v1.py (nz_holdf_v1.py with the quantities 14, 15): the sixteen quantities of the hold kill for cells of the FAR row P chart (rows_e3f_v1.py: al, be, S, z, R03, G, R23, w, k, U, V; p = (mu, eta, ka)), same numbering as nz_holdp_v1.py, om mu = S:
0 N3 = S^2 e^4 k (1 + V); 1 N13 = S^2 e^2 k (1 + al)^2; 2 Dq = (1 + al)^2 (1 + be)^2; 3 R23; 4 chart R03; 5 R03 + z G; 6 z; 7 k; 8 e; 9 mu; 10 ka; 11 mu + eta; 12 N01 = mu^2 S^2 e^2 k (1 + U) (1 + be)^2; 13 S;
14 N = c z (2 e^3 + mu^2 c z), 15 D = (e^3 + mu^2 c z)^2 (1 + R23 + R23^2), c = mu (1 + be)^3 (at a zero 1 - R23 = mu^2 N / D)."""
NX = 11


def nz(x, p):
    al, be, S, z, R03, G, R23, w, k, U, V = [x[i] for i in range(11)]
    mu, eta, ka = p[0], p[1], p[2]
    h = eta + mu
    e = 1 - h
    e2 = e * e
    a1 = 1 + al
    b1 = 1 + be
    A2 = a1 * a1
    B2 = b1 * b1
    t = (S * S) * (e2 * k)
    o = 0 * al
    e3 = e2 * e
    cz = (mu * (B2 * b1)) * z
    mz = (mu * mu) * cz
    g = e3 + mz
    return [(t * e2) * (1 + V), t * A2, A2 * B2, R23 + o, R03 + o, R03 + z * G, z + o, k + o, e, mu + o, ka + o, h, ((t * (mu * mu)) * (1 + U)) * B2, S + o,
            cz * (2 * e3 + mz), (g * g) * (1 + (R23 + R23 * R23))]
