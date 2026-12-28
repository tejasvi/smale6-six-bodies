"""chart QS: chart Q at the corner where rho2/rho3 -> 0 and x = (rho1^(-1/2) + rho2^(-1/2))^2 -> 1 at the same time.

Parameters kp = (rho1/rho2)^(1/6), sg = (x - 1)^(1/2), nu = (rho2/rho3)^(1/3) / sg.  With k = kp^2, kap^2 = sg nu, 1/rho1 = (1 + sg^2) / (1 + kp^3)^2 the unknowns of chart Q are
  e0 = e1 tau, w2 = e1 om with tau = -(1 + kp^3) + sg^2 T and om = kp^3 + sg^2 Om,  k^2 rho = om^2 rho02 + sg^2 P,  rho12 = tau^2 rho02 + sg^2 Q,
  w3 = sg e1 W3h,  x13 = sg e1^2 X13h,  x23 = sg e1^2 X23h.
The equations are those of chart Q, combined and divided by powers of sg and e1 (exactly).  Only + - *."""


def rows(y, p):
    T, e1, Om, W3, P, r02, a, Q, X13, X23 = y
    kp, sg, nu = p[0], p[1], p[2]
    s2 = sg * sg
    sn = s2 * nu
    h = sg * nu
    h3 = h * (h * h)
    snu3 = sg * (nu * (nu * nu))
    s4n6 = (s2 * s2) * ((nu * nu) * ((nu * nu) * (nu * nu)))
    k3 = kp * (kp * kp)
    k6 = k3 * k3
    k9 = k6 * k3
    k12 = k6 * k6
    D = (1.0 + k3) * (1.0 + k3)
    N = 1.0 + s2
    tau = s2 * T - (1.0 + k3)
    om = k3 + s2 * Om
    f2 = e1 * e1
    f4 = f2 * f2
    a2 = a * a
    a3 = a2 * a
    r3 = r02 * (r02 * r02)
    t2 = tau * tau
    t4 = t2 * t2
    o2 = om * om
    o4 = o2 * o2
    M1 = 3.0 * (o4 * ((r02 * r02) * P)) + s2 * (3.0 * (o2 * (r02 * (P * P))) + s2 * (P * (P * P)))
    M4 = 3.0 * (t4 * ((r02 * r02) * Q)) + s2 * (3.0 * (t2 * (r02 * (Q * Q))) + s2 * (Q * (Q * Q)))
    c1 = f2 * tau + h3 * k6
    c4 = N * (f2 * om) + D * h3
    G1 = (r3 * o4 * (2.0 * (f2 * tau * snu3 * (o2 * k6 - om)) + s4n6 * (o2 * k12 - 1.0))
          + M1 * (c1 * c1)
          + Om * (4.0 * k9 + s2 * Om * (6.0 * k6 + s2 * Om * (4.0 * k3 + s2 * Om))))
    G4 = (t4 * t2 * r3 * f4 * o2 * (2.0 + s2)
          + r3 * t4 * (2.0 * (f2 * om * snu3 * (t2 * (N * D) - tau)) + s4n6 * (t2 * (D * D) - 1.0))
          + M4 * (c4 * c4)
          - T * (2.0 * (1.0 + k3) - s2 * T) * (t2 + D))
    c2 = f2 * (tau * om) + h3
    G2 = r3 * (c2 * c2) - 1.0
    v2 = f2 * (tau * W3)
    G3 = a3 * ((1.0 + sn * v2) * (1.0 + sn * v2)) - 1.0
    U = N * (f2 * W3)
    tU = D + sn * U
    G5 = (a3 * (2.0 * (D * W3 * (N - D * tau)) + sn * (f2 * ((W3 * W3) * (N * N - D * D * t2))))
          + (3.0 * (a2 * X13) + sn * f2 * (3.0 * (a * (X13 * X13)) + sn * f2 * (X13 * (X13 * X13)))) * (tU * tU))
    U2 = N * (k6 * (f2 * (om * W3)))
    tU2 = D + sn * U2
    G6 = (a3 * (2.0 * (D * W3 * (N * (k6 * om) - D * tau)) + sn * (f2 * ((W3 * W3) * (N * N * (k6 * k6) * o2 - D * D * t2))))
          + (3.0 * (a2 * X23) + sn * f2 * (3.0 * (a * (X23 * X23)) + sn * f2 * (X23 * (X23 * X23)))) * (tU2 * tU2))
    G7 = om * r02 * (tau - 1.0) * (T + Om) + P * (tau - 1.0) + om * Q + f2 * (W3 * X13)
    G8 = r02 * (tau - om) * (T + Om) + Q - P + f2 * (W3 * X23)
    A1 = o2 * r02 + s2 * P
    G9 = f2 * (X13 + om * X23) - 2.0 * (a * W3) - nu * (A1 + om * r02)
    return [T + Om + nu * W3, G1, G2, G3, G4, G5, G6, G7, G8, G9]
