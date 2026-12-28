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
    return [(t * e2) * (1 + V), t * A2, A2 * B2, R23 + o, R03 + o, R03 + z * G, z + o, k + o, e, mu + o, ka + o, h, ((t * (mu * mu)) * (1 + U)) * B2, S + o]
