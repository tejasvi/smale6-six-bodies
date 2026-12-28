"""the equations of the chart for the four classes beside a curve on which two solutions run together"""


def rows_W(z, eps, m2, m3, Tp, Tm):
    e = eps
    e2 = e * e; e3 = e2 * e; e4 = e2 * e2; e6 = e3 * e3
    U2, U3, xi, de, C12, C13, ga = z
    U2s, U3s = U2 * U2, U3 * U3
    rho = 1 + e3 * de
    rs = rho * rho
    xs = xi * xi
    G1 = Tp + m2 * Tm * U2 + m3 * Tm * U3
    G2 = e3 * U2s * U3s + m2 * U3s + m3 * U2s
    w1 = C12 * C12 * (e2 * U2s - 1) * (1 - e4 * U2s * xs) - U2s
    w2 = C13 * C13 * (e2 * U3s - 1) * (rs - e4 * U3s * xs) - U3s * rs
    w3 = ga * ga * (U3s - U2s) * (U2s * rs - U3s) - U2s * U3s * rs
    w4 = m3 * U2s * (3 * de + 3 * e3 * de * de + e6 * de * de * de) - U2s * U3s + e3 * U2s * U3s * xs * xi
    Pw = (U3s * (e3 * U2s + m2) * (e6 * U2s * U2s * xs - 1) * C12 * C12 * C12 * rs
          + m3 * U2s * C13 * C13 * C13 * (e6 * U3s * U3s * xs - rs))
    w5 = xi * Pw + m3 * U2s * ga * ga * ga * (rs * U2s * U2s - U3s * U3s)
    return [G1, G2, w1, w2, w3, w4, w5]
