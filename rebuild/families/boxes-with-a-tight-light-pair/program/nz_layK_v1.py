"""twenty polynomials in the unknowns of the chart"""
NX = 12

def nz(x, par):
    da, db, dh, rka, rkb, rkh, rab, rah, rbh, hab, hah, hbh = x[:12]
    A, B, t = par
    t2 = t * t
    mc = t2 * t
    A2 = A * A
    B2 = B * B
    B3 = B2 * B
    ma = t2 * A2
    mb = t2 * B2
    mh = 1 - (mc + (ma + mb))
    D = 0 - ((ma * da + mb * db) + mh * dh)
    KK = (ma * rka + mb * rkb) + mh * rkh
    qk = (mc * B3) * hab
    E2 = (A2 * A) * (qk + hah) - 2
    a2 = da * da
    At4 = A * (t2 * t2)
    G = (ma * (qk * (mb * (rkb + rka)) + mh * (hah * (rkh + rka))) + At4 * (rka * (1 + 2 * a2))) - (qk * rab + mh * (hah * rah))
    N = ((E2 - a2) * G + At4 * (a2 * rka)) + (qk - hah) * ((mh * mh) * rkh - (mb * mb) * rkb)
    s = rah + rbh
    Pc = ((1 - mc) * KK - rab) - mh * s
    Ph = (mc * (rkh - KK) + (1 - mh) * s) - rab
    bP = mb * Ph
    Pb = (1 - mb) * (rab + mh * rbh) + mb * (mc * (rkb - KK) - mh * rah)
    return [N, E2 * ((Pc + Ph) - rkh), E2 * Ph, Pb, (Pb + bP) - rbh, bP, rah - ma * (rka + rkh), mc + D * da, mc + D * db, mc + D * dh,
            (t * B - (A2 * B) * (da * db)) - B3 * (db * db), rka + 0 * t, rkb + 0 * t, rkh + 0 * t, rab + 0 * t, rah + 0 * t, rbh + 0 * t, hab + 0 * t, hah + 0 * t, B3 * hbh]
