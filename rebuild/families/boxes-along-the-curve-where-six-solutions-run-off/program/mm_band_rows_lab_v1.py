"""the equations in the chart of the band, as formulas"""
import sympy as sp

mu, th, t, ah, b = sp.symbols('mu th t ah b')
I = sp.I
nu = mu ** 3
eps = th ** 3 * mu ** 12
tau = th * mu ** 4
m2 = mu ** 12
m3 = 1 - eps - m2
tTp = t ** 3 + I
tTm = t ** 3 - I
import os as _os
LAB = _os.environ.get("LAB", "MM")
Z2 = {"MM": tTm, "PM": tTp, "MP": tTm}[LAB]
Z3 = {"MM": tTm, "PM": tTm, "MP": tTp}[LAB]
Atil = tTp + nu ** 6 * Z2 * ah + m3 * Z3 * b
Bh = eps ** 3 * ah ** 2 * b ** 2 + b ** 2 + m3 * ah ** 2
u2t, u3t = nu ** 2 * ah, b


def Lrows(xt, yt, c12, c13, c23):
    e = eps
    u2, u3 = u2t, u3t
    r12 = c12 ** 2 * (e ** 2 * u2 ** 2 - 1) * (xt ** 2 - u2 ** 2) - u2 ** 2 * xt ** 2
    r13 = c13 ** 2 * (e ** 2 * u3 ** 2 - 1) * (yt ** 2 - u3 ** 2) - u3 ** 2 * yt ** 2
    r23 = c23 ** 2 * (u3 ** 2 - u2 ** 2) * (u2 ** 2 * yt ** 2 - u3 ** 2 * xt ** 2) - u2 ** 2 * u3 ** 2 * xt ** 2 * yt ** 2
    Gn = u2 ** 2 * u3 ** 2 + m2 * xt ** 3 * u3 ** 2 + m3 * yt ** 3 * u2 ** 2
    Kpn = (c12 ** 3 * u3 ** 2 * yt ** 2 * (e ** 3 * u2 ** 2 + m2) * (e ** 2 * u2 ** 4 - xt ** 2)
           + m3 * c13 ** 3 * u2 ** 2 * xt ** 2 * (e ** 2 * u3 ** 4 - yt ** 2)
           + e ** 2 * m3 * c23 ** 3 * u2 ** 2 * (u2 ** 4 * yt ** 2 - u3 ** 4 * xt ** 2))
    return r12, r13, r23, Gn, Kpn


def Brows(z2, z3, z4, z5, z6, z7):
    z0, z1 = u2t, u3t
    R12 = z4 ** 2 * (tau ** 6 * z0 ** 2 - 1) * (z2 ** 2 - z0 ** 2) - z0 ** 2 * z2 ** 2
    R13 = z5 ** 2 * (tau ** 6 * z1 ** 2 - 1) * (z3 ** 2 - z1 ** 2) - z1 ** 2 * z3 ** 2
    Bd = z0 ** 2 * z3 ** 2 - z1 ** 2 * z2 ** 2 - tau ** 4 * z7
    R23B = z6 ** 2 * (z1 ** 2 - z0 ** 2) * z7 - z0 ** 2 * z1 ** 2 * z2 ** 2 * z3 ** 2
    G = z0 ** 2 * z1 ** 2 + m2 * z2 ** 3 * z1 ** 2 + m3 * z3 ** 3 * z0 ** 2
    KB = (z4 ** 3 * z1 ** 2 * z3 ** 2 * (tau ** 9 * z0 ** 2 + m2) * (tau ** 6 * z0 ** 4 - z2 ** 2)
          + m3 * z5 ** 3 * z0 ** 2 * z2 ** 2 * (tau ** 6 * z1 ** 4 - z3 ** 2)
          + m3 * z6 ** 3 * z0 ** 2 * (z0 ** 4 * z3 ** 2 - z1 ** 4 * z2 ** 2))
    return R12, R13, Bd, R23B, G, KB


def Xrows(XX, YY, CC12, CC13, CC23):
    U2, U3 = u2t, u3t
    e = eps
    Xc, Yc, K12, K13, K23 = XX / nu ** 6, YY / nu ** 6, nu ** 2 * CC12, CC13, CC23 / nu ** 4
    E1 = K12 ** 2 * (e ** 2 * U2 ** 2 - 1) * (Xc ** 2 - e ** 4 * U2 ** 2) - U2 ** 2 * Xc ** 2
    E2 = K13 ** 2 * (e ** 2 * U3 ** 2 - 1) * (Yc ** 2 - e ** 4 * U3 ** 2) - U3 ** 2 * Yc ** 2
    E3 = K23 ** 2 * (U3 ** 2 - U2 ** 2) * (U2 ** 2 * Yc ** 2 - U3 ** 2 * Xc ** 2) - U2 ** 2 * U3 ** 2 * Xc ** 2 * Yc ** 2
    E4 = e ** 6 * U2 ** 2 * U3 ** 2 + m2 * U3 ** 2 * Xc ** 3 + m3 * U2 ** 2 * Yc ** 3
    E5 = (U3 ** 2 * (e ** 3 * U2 ** 2 + m2) * (e ** 6 * U2 ** 4 - Xc ** 2) * K12 ** 3 * Yc ** 2
          + m3 * U2 ** 2 * K13 ** 3 * Xc ** 2 * (e ** 6 * U3 ** 4 - Yc ** 2) + m3 * U2 ** 2 * K23 ** 3 * (U2 ** 4 * Yc ** 2 - U3 ** 4 * Xc ** 2))
    return E1, E2, E3, E4, E5


X, Y, X1 = sp.symbols('X Y X1')
C12, C13, C23, Cc, Bt = sp.symbols('C12 C13 C23 Cc Bt')
XX, YY, CC12, CC13, CC23 = sp.symbols('XX YY CC12 CC13 CC23')


def type_spec(T, sgn=1):
    if T == 'A':
        Z = [X, Y, C12, C13, C23]
        xt, yt, c12, c13, c23 = X, nu ** 2 * ah * Y, nu ** 2 * C12, nu ** 2 * C13, nu ** 4 * C23
        r12, r13, r23, Gn, Kpn = Lrows(xt, yt, c12, c13, c23)
        rows = [('r12', r12 / nu ** 4), ('r13', r13 / nu ** 4), ('r23', r23 / nu ** 8), ('G', Gn / nu ** 4), ('Kp', Kpn / nu ** 14)]
        tmap = (xt, yt, c12, c13, c23)
    elif T == 'B':
        Z = [X1, Y, C12, C13, C23]
        xt, yt, c12, c13, c23 = nu ** 2 * ah * (sgn + nu ** 4 * X1), Y, C12, C13, nu ** 2 * C23
        r12, r13, r23, Gn, Kpn = Lrows(xt, yt, c12, c13, c23)
        rows = [('r12', r12 / nu ** 8), ('r13', r13), ('r23', r23 / nu ** 8), ('G', Gn / nu ** 4), ('Kp', Kpn / nu ** 8)]
        tmap = (xt, yt, c12, c13, c23)
    elif T == 'C':
        Z = [X, Y, C12, C13, Cc, Bt]
        z2, z3, z4, z5, z6, z7 = nu ** 2 * ah * X, Y, nu ** 2 * C12, C13, Cc, nu ** 8 * Bt
        R12, R13, Bd, R23B, G, KB = Brows(z2, z3, z4, z5, z6, z7)
        rows = [('R12', R12 / nu ** 8), ('R13', R13), ('Bd', Bd / nu ** 4), ('R23B', R23B / nu ** 8), ('G', G / nu ** 4), ('KB', KB / nu ** 8)]
        tmap = (z2, z3, z4, z5, z6 / tau ** 2)
    elif T == 'X':
        Z = [XX, YY, CC12, CC13, CC23]
        E1, E2, E3, E4, E5 = Xrows(XX, YY, CC12, CC13, CC23)
        rows = [('E1', nu ** 8 * E1), ('E2', nu ** 12 * E2), ('E3', nu ** 20 * E3), ('E4', nu ** 14 * E4), ('E5', nu ** 20 * E5)]
        tmap = ((XX / nu ** 6) / eps ** 2, (YY / nu ** 6) / eps ** 2, nu ** 2 * CC12, CC13, (CC23 / nu ** 4) / eps ** 2)
    else:
        raise ValueError(T)
    return Z, rows, tmap


TYPES = [('A', 1), ('B', 1), ('B', -1), ('C', 1), ('X', 1)]


def build(check=True):
    out = {}
    for T, sg in TYPES:
        Z, rows, tmap = type_spec(T, sg)
        prow = []
        for nm, r in rows:
            e = sp.together(sp.expand(r))
            n_, d_ = sp.fraction(e)
            if check:
                dd = sp.expand(d_)
                if dd.free_symbols:
                    raise AssertionError("type %s%s row %s: denominator %s" % (T, sg, nm, dd))
            pe = sp.expand(n_ / d_)
            if check:
                pl = sp.Poly(pe, mu, th, t, ah, b, *Z)
                assert all(min(m) >= 0 for m in pl.monoms()), (T, nm)
            prow.append((nm, pe))
        out[(T, sg)] = (Z, prow, tmap)
    return out


if __name__ == '__main__':
    import time
    t0 = time.time()
    M = build()
    print('u-rows: Atil =', sp.expand(Atil), '| Bh =', sp.expand(Bh), flush=True)
    print('u-rows at mu = 0:', sp.expand(Atil.subs(mu, 0)), '|', sp.expand(Bh.subs(mu, 0)), flush=True)
    for k, (Z, rows, tmap) in M.items():
        lim = [sp.factor(r.subs({mu: 0})) for _, r in rows]
        print(k, [str(z) for z in Z], 'n_rows', len(rows), 'terms', [len(sp.Add.make_args(r)) for _, r in rows], flush=True)
        print('   limit mu=0:', lim, flush=True)
    print('ROWS_OK %.1f s' % (time.time() - t0), flush=True)
