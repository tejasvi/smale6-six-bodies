"""the chart: twelve equations in twelve unknowns, three parameters A, B, t in which every equation is a polynomial"""
NX = 12
NP = 3
PARAMS = ('A', 'B', 't')

def rows(x, p):
    da, db, dh, rka, rkb, rkh, rab, rah, rbh, hab, hah, hbh = x
    A, B, t = p
    one = 1
    t2 = t * t
    A3 = A * A * A
    B3 = B * B * B
    mc = t2 * t
    ma = t2 * (A * A)
    mb = t2 * (B * B)
    mh = one - (mc + (ma + mb))
    sab = mc * (A3 * B3)
    D = 0 - ((ma * da + mb * db) + mh * dh)
    tau = (ma * (da * rka) + mb * (db * rkb)) + mh * (dh * rkh)
    ga = mc + D * da
    gb = mc + D * db
    gh = mc + D * dh
    return [da * db + one - sab * hab,
            da * dh + one - A3 * hah,
            db * dh + one - B3 * hbh,
            rab * rab * rab * (hab * hab) - one,
            rah * rah * rah * (hah * hah) - one,
            rbh * rbh * rbh * (hbh * hbh) - one,
            rka * rka * rka * (ga * ga) - one,
            rkb * rkb * rkb * (gb * gb) - one,
            rkh * rkh * rkh * (gh * gh) - one,
            (ma * (D * rka) + db * rab) + (mh * (dh * rah) - ma * tau),
            (mb * (D * rkb) + da * rab) + (mh * (dh * rbh) - mb * tau),
            (D * rkh + da * rah) + (db * rbh - tau)]
