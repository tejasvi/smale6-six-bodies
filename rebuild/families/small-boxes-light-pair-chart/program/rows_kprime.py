"""The twelve equations of the chart, unknowns x = (da, db, dh, rka, rkb, rkh, rab, rah, rbh, hab, hah, hbh), all of size about 1; only + - *.
Four bodies: c = the centre body, a and b = the two light bodies, h = the heavy one.  Parameters p = (A, B, t): the masses divided by their sum are
  c: t^3,  a: t^2 A^2,  b: t^2 B^2,  h: 1 - t^3 - t^2 (A^2 + B^2).
In these three parameters every equation is a polynomial; t = 0 is allowed."""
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
