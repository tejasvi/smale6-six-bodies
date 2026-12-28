"""nz_w0S_v1"""

NX = 8


def base(x, p):
    U2, V3, xi, eta, a, b, h, r = [x[j] for j in range(8)]
    e, s, v = p[0], p[1], p[2]
    v2 = v * v
    Sv = (v * (402 - 165 * v2 + 19 * (v2 * v2))) * (1.0 / 256)
    Pv = -(4 * (r * Sv))
    e2, s2 = e * e, s * s
    e3 = e2 * e
    G = e3 * (s2 * s)
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1) * 0.5
    m2, m3 = sh + dl * 0.5, sh - dl * 0.5
    U3 = 1j * U2 + G * V3
    A, B = U2 * U2, U3 * U3
    x2, y2 = xi * xi, eta * eta
    X, Y = U3 * eta, U2 * xi
    X3 = (X * X) * X
    C23 = (X * Y) * h
    pa, pb = e2 * B, e2 * A
    a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
    D1 = 1 - (e3 * G) * X3
    N2 = (b3 * (X * y2)) * ((pa - 1) * (m1 * pa + m3)) + (m2 * (Y * x2)) * (a3 * (pb - 1) + (e2 * (B - A)) * (X3 * h3))
    n2, n3 = m2 * U2, m3 * U3
    LL = n2 * ((xi * a3) * (A - s2 * x2)) + n3 * ((eta * b3) * (B - s2 * y2))
    nu = s2 + (n2 * (A * xi) + n3 * (B * eta))
    return dict(m1=m1, m2=m2, m3=m3, X=X, Y=Y, X3=X3, C23=C23, pa=pa, b3=b3, a=a, b=b, D1=D1, N2=N2, LL=LL, nu=nu, es2=e2 * s2)


def nz(x, p):
    q = base(x, p)
    return [-(q['N2'] * q['nu']), q['D1'] * q['LL'], q['C23']]
