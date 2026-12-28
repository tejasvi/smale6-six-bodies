"""nz_holdp_v1.py: the expressions of the T1 kill for single-zero cells of the row P chart (rows_e3p_v1.py, p = (mu, eta, ka)); the first eleven are those of
the chart E3K (state in physical order) under the bridge e = 1 - eta - mu: 0 N3 = mu^2 e^4 om^2 k (1 + om^3 v); 1 N13 = mu^2 e^2 om^2 k a1^2; 2 Dq = a1^2 b1^2; 3 R23; 4 chart R03; 5 R03 + z G; 6 z; 7 k; 8 e; 9 mu; 10 ka; 11 mu + eta; 12 N01 = mu^4 e^2 om^2 k (1 + om^3 u) b1^2 (R01 = N01 / Dq)."""
NX = 12


def nz(x, p):
    om, Y, a, b, z, R03, G, R23, W, k, u, v = [x[i] for i in range(12)]
    mu, eta, ka = p[0], p[1], p[2]
    h = eta + mu
    e = 1 - h
    e2 = e * e
    o2 = om * om
    a1 = 1 + om * a
    b1 = 1 + om * b
    A2 = a1 * a1
    t = (mu * mu) * (e2 * (o2 * k))
    return [(t * e2) * (1 + (o2 * om) * v), t * A2, A2 * (b1 * b1), R23 + 0 * a, R03 + 0 * a, R03 + z * G, z + 0 * a, k + 0 * a, e, mu + 0 * a, ka + 0 * a, h, ((t * (mu * mu)) * (1 + (o2 * om) * u)) * (b1 * b1)]
