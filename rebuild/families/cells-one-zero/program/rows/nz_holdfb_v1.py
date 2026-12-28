"""nz_holdfb_v1.py: the fifteen quantities of the BODY-FORM kill for cells of the FAR row P chart (rows_e3f_v1.py: al, be, S, z, R03, G, R23, w, k, U, V;
p = (mu, eta, ka)): 0..13 exactly as nz_holdf_v1.py, and 14 = e^3 d3 V3 = z (-(1 + al)^3 R03 + e (R03 + z G) + mu (1 + be)^3 R23) (body 3 of LO2K.triHoldQ_body3Q; D cancels)."""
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
    R13 = R03 + z * G
    W = z * ((e * R13 - (A2 * a1) * R03) + (mu * (B2 * b1)) * R23)
    return [(t * e2) * (1 + V), t * A2, A2 * B2, R23 + o, R03 + o, R13, z + o, k + o, e, mu + o, ka + o, h, ((t * (mu * mu)) * (1 + U)) * B2, S + o, W]
