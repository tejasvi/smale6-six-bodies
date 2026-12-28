"""nz_w0X_v1"""


NX = 8


def base(x, p):
    U2, V3, xi, eta, a, b, h, r = [x[j] for j in range(8)]
    e, s, v = p[0], p[1], p[2]
    v2 = v * v
    Sv = (v * (402 - 165 * v2 + 19 * (v2 * v2))) * (1.0 / 256)
    Cv = ((1 - v2) * (256 - 55 * v2)) * (1.0 / 256)
    Pv, Qv = -(4 * (r * Sv)), 4 * (r * Cv)
    e2, s2 = e * e, s * s
    e3 = e2 * e
    G = e3 * (s2 * s)
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1) * 0.5
    m2, m3 = sh + dl * 0.5, sh - dl * 0.5
    tau3 = 3 * (G * (Qv * Qv)) - 3 * Qv - (G * G) * ((Qv * Qv) * Qv)
    T = 1 + G * tau3
    t = 1 - G * Qv
    q = t * t + 1
    kT = T + (q * q) * q
    U3 = 1j * U2 + G * V3
    A, B = U2 * U2, U3 * U3
    x2, y2 = xi * xi, eta * eta
    E, A6 = e2 * s2, e3 * G
    M2 = m2 + A6 * A
    gx, gy, c = A - s2 * x2, B - s2 * y2, A * y2 - B * x2
    a3, b3, h3 = (a * a) * a, (b * b) * b, (h * h) * h
    return dict(e2=e2, m2=m2, m3=m3, T=T, kT=kT, U2=U2, U3=U3, xi=xi, eta=eta, a=a, b=b, A=A, B=B, x2=x2, y2=y2, E=E, A6=A6, M2=M2, gx=gx, gy=gy, c=c, a3=a3, b3=b3, h3=h3)


def nz(x, p):
    f = base(x, p)
    e2, m2, m3, U2, U3, xi, eta, a, b, A, B, E, A6, M2, gx, gy = (f[k] for k in ('e2', 'm2', 'm3', 'U2', 'U3', 'xi', 'eta', 'a', 'b', 'A', 'B', 'E', 'A6', 'M2', 'gx', 'gy'))
    w = (m3 * U3) * (eta * (f['h3'] * f['c']))
    q = f['a3'] * gx
    L1 = -((U2 * A) * (A6 * q + w))
    k = (1 - e2 * B) * (1 - E * f['y2'])
    N1 = (m2 * U2) * gx - (b * (k * k)) * (U2 * (M2 * q + A * w))
    u, r = f['kT'] * L1, f['T'] * N1
    return [u - r, -(u + r), U2, U3, eta]
