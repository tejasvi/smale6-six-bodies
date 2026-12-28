"""The second way in which tiles were computed (where a double number was not good enough): everything with many digits, so nothing is left over.

    centre    the polynomial of degree 3 in u, v through the zero at ten points of the tile: (0,0) (+-1,0) (0,+-1) (1,1) (-1,1) (1,-1) (1/2,0) (0,1/2)
    inverse   Y0 = the inverse of the Jacobian matrix in the middle; Y1, Y2 = half the difference of its values at u = +1, -1 and at v = +1, -1

Whole numbers only, 160 bits after the point, as in tile_numbers.py."""
import tile_numbers as P
FB, UP, ONEF, N = P.FB, P.UP, P.ONEF, P.N
STOP = 1 << (FB - 116)          # a step of Newton's method below 2^-116 ends it


def rows_at(steps, cs, out, p, z):
    """the seven rows at one point"""
    val = []
    for n, s in enumerate(steps):
        op = s[0]
        if op == 'mul':
            (a, b), (c, d) = val[s[1]], val[s[2]]
            val.append(((a * c - b * d) >> FB, (a * d + b * c) >> FB))
        elif op == 'add':
            (a, b), (c, d) = val[s[1]], val[s[2]]
            val.append((a + c, b + d))
        elif op == 'sub':
            (a, b), (c, d) = val[s[1]], val[s[2]]
            val.append((a - c, b - d))
        elif op == 'var':
            val.append((p[s[1]], 0) if s[1] < 2 else z[s[1] - 2])
        elif op == 'cst':
            val.append(cs[n])
        else:
            val.append((-val[s[1]][0], -val[s[1]][1]))
    return [val[o] for o in out]


def matrix_at(steps, cs, out, p, z):
    """the Jacobian matrix with respect to the unknowns at one point"""
    z8 = [0] * 8
    J = P.jacobian1(steps, cs, out, [([x] + [0] * 9, [0] * 10) for x in p], [([a] + z8, [b] + z8) for a, b in z])
    return [[(e[0], e[1]) for e in row] for row in J]


def zero_at(system, p, z):
    """the zero at the point p near z: Newton's method, one inverse for up to eight steps; None if it does not end"""
    steps, out, cs = system
    for _ in range(6):
        Y = P.inverse(matrix_at(steps, cs, out, p, z))
        for _ in range(8):
            F = rows_at(steps, cs, out, p, z)
            big, w = 0, []
            for j in range(N):
                x = y = 0
                for i in range(N):
                    a, b = Y[j][i]
                    c, d = F[i]
                    x += a * c - b * d
                    y += a * d + b * c
                x >>= FB
                y >>= FB
                big = max(big, abs(x), abs(y))
                w.append((z[j][0] - x, z[j][1] - y))
            z = w
            if big < STOP:
                return z
            if big >> 200:
                return None
    return None


def predict(system, xc, hx, sc, hs, rough):
    """box at scale 2^80, rough zero at its middle as fixed-point numbers -> (the zero, the 420 numbers in the order of tile_numbers.predict), fixed point, or None"""
    steps, out, cs = system
    X, HX, S, HS = xc << UP, hx << UP, sc << UP, hs << UP
    z0 = zero_at(system, (X, S), rough)
    if z0 is None:
        return None
    J0 = P.inverse(matrix_at(steps, cs, out, (X, S), z0))
    # start values from the Taylor polynomial of degree 3
    z9 = [0] * 9
    pv = [([X, HX, 0] + [0] * 7, [0] * 10), ([S, 0, HS] + [0] * 7, [0] * 10)]
    zv = [([a] + z9, [b] + z9) for a, b in z0]
    for d in (1, 2, 3):
        F = P.rows_poly(steps, cs, out, pv, zv, d)
        for j in range(N):
            for k in range(P.FIRST[d], P.FIRST[d + 1]):
                x = y = 0
                for i in range(N):
                    a, b = J0[j][i]
                    x += a * F[i][0][k] - b * F[i][1][k]
                    y += a * F[i][1][k] + b * F[i][0][k]
                zv[j][0][k] = -(x >> FB)
                zv[j][1][k] = -(y >> FB)
    Z = []
    for u, v in ((2, 0), (-2, 0), (0, 2), (0, -2), (2, 2), (-2, 2), (2, -2), (1, 0), (0, 1)):      # in halves
        g = []
        for j in range(N):
            w = []
            for c in zv[j]:
                w.append(c[0] + ((4 * (c[1] * u + c[2] * v) + 2 * (c[3] * u * u + c[4] * u * v + c[5] * v * v) + c[6] * u ** 3 + c[7] * u * u * v + c[8] * u * v * v + c[9] * v ** 3) >> 3))
            g.append(tuple(w))
        z = zero_at(system, (X + ((HX * u) >> 1), S + ((HS * v) >> 1)), g)
        if z is None:
            return None
        Z.append(z)
    r = []
    for j in range(N):
        co = []
        for t in (0, 1):
            f = z0[j][t]
            a, b, c, d, e, g, h, m, n = (Z[k][j][t] for k in range(9))
            c3 = ((a + b) >> 1) - f
            s = (a - b) >> 1
            c1 = (8 * (m - f) - 2 * c3 - s) // 3
            c6 = s - c1
            c5 = ((c + d) >> 1) - f
            s = (c - d) >> 1
            c2 = (8 * (n - f) - 2 * c5 - s) // 3
            c9 = s - c2
            E = e - (f + c1 + c2 + c3 + c5 + c6 + c9)
            G = g - (f - c1 + c2 + c3 + c5 - c6 + c9)
            H = h - (f + c1 - c2 + c3 + c5 + c6 - c9)
            co.append((c1, c2, c3, -((G + H) >> 1), c5, c6, (E + G) >> 1, (E + H) >> 1, c9))
        for k in range(9):
            r += [co[0][k], co[1][k]]
    Y = [P.inverse(matrix_at(steps, cs, out, (X + u, S + v), Z[k])) for k, (u, v) in enumerate(((HX, 0), (-HX, 0), (0, HS), (0, -HS)))]
    for i in range(N):
        for j in range(N):
            r += J0[i][j]
            for a, b in ((0, 1), (2, 3)):
                r += [(Y[a][i][j][0] - Y[b][i][j][0]) >> 1, (Y[a][i][j][1] - Y[b][i][j][1]) >> 1]
    return z0, r
