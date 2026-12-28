"""nz_QuPW_v1"""


NX = 8


def nz(x, p):
    U2, r = x[0], x[7]
    e, s, v = p[0], p[1], p[2]
    v2 = v * v
    v4 = v2 * v2
    Sv = (v * (402 - 165 * v2 + 19 * v4)) * (1.0 / 256)
    Cv = ((1 - v2) * (256 - 55 * v2)) * (1.0 / 256)
    Pv = -(4 * (r * Sv))
    Qv = 4 * (r * Cv)
    e2 = e * e
    e3 = e2 * e
    G = e3 * ((s * s) * s)
    m1 = e * G
    dl = -(G * Pv)
    sh = (1 - m1) * 0.5
    m2 = sh + dl * 0.5
    t = 1 - G * Qv
    t2 = t * t
    Tt = t2 * t
    Q2 = Qv * Qv
    tau3 = 3 * (G * Q2) - 3 * Qv - (G * G) * (Q2 * Qv)
    sh2 = sh * sh
    dl2 = dl * dl
    Fn_re = (2 * (sh2 * sh) + (3 * (sh * dl2)) * 0.5) * (tau3 * (Tt + 1))
    Fn_im = 2 * (Tt * (Pv * (3 * sh2 + dl2 * 0.25)))
    Fn = Fn_re + 1j * Fn_im
    Tp = Tt + 1j
    Tm = Tt - 1j
    k1 = 2 * ((m2 * m2) * (Tm * Tp))
    k3 = m2 * Tm
    k4 = G * Tp
    inner = U2 * k3 + k4
    Qd = 2 * (U2 * Fn) + k1 + 2 * (e3 * (U2 * (inner * (inner + U2 * k3))))
    return [Qd]
