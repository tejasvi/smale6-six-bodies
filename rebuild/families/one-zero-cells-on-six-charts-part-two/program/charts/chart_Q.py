"""chart Q: ten polynomial equations in ten complex unknowns and three real parameters, regular where rho2/rho3 = 0.

Parameters k = (rho1/rho2)^(1/3), kap = (rho2/rho3)^(1/6), n = 1/rho1.  Unknowns e0, e1, w2, w3, rho, rho02, R03, rho12, x13, x23: those of the equations `Z10` of the Lean files,
each multiplied by the power of kap that keeps it bounded: R02 = kap^4 rho02, R12 = kap^4 rho12, R13 = R03 + kap^2 x13, R23 = R03 + kap^2 x23.  Only + - *."""


def rows(y, p):
    e0, e1, w2, w3, rho, rho02, R03, rho12, x13, x23 = y
    k, q, n = p[0], p[1], p[2]
    h = q * q
    h3 = h * (h * h)
    k2 = k * k
    k3 = k2 * k
    u = n * (e1 * w3)
    v = e0 * w3
    u2 = n * (k3 * (w2 * w3))
    a = R03
    a2 = a * a
    a3 = a2 * a
    t1 = e0 * e1 + h3 * k3
    t2 = e0 * w2 + h3
    t3 = 1.0 + h * v
    t4 = n * (e1 * w2) + h3
    tu = 1.0 + h * u
    tu2 = 1.0 + h * u2
    return [e0 + e1 + w2 + h * w3,
            rho * (rho * rho) * (t1 * t1) - 1.0,
            rho02 * (rho02 * rho02) * (t2 * t2) - 1.0,
            a3 * (t3 * t3) - 1.0,
            rho12 * (rho12 * rho12) * (t4 * t4) - 1.0,
            a3 * (2.0 * (u - v) + h * (u * u - v * v)) + (3.0 * (a2 * x13) + h * (3.0 * (a * (x13 * x13))) + (h * h) * (x13 * (x13 * x13))) * (tu * tu),
            a3 * (2.0 * (u2 - v) + h * (u2 * u2 - v * v)) + (3.0 * (a2 * x23) + h * (3.0 * (a * (x23 * x23))) + (h * h) * (x23 * (x23 * x23))) * (tu2 * tu2),
            k2 * (rho * (e0 - e1)) + w2 * (rho12 - rho02) + w3 * x13,
            e0 * rho02 + e1 * rho12 - k2 * (e1 * rho) - w2 * rho02 + w3 * x23,
            e1 * x13 + w2 * x23 - 2.0 * (a * w3) - h * (k2 * (e1 * rho) + w2 * rho02)]
