#!/usr/bin/env python3
"""The numbers of a tile (a small box in two parameters with one certified zero of a system of seven equations), computed from the box
and the zero at its middle with whole numbers only (Python integers, fixed point, 160 bits after the point).

    centre    the zero as a polynomial of degree 3 in u, v (the box is [-1, 1] x [-1, 1] in u, v), 7 x 10 complex numbers
    inverse   Y0 + Y1 u + Y2 v, the inverse of the Jacobian matrix along the centre up to first order, 3 x 49 complex numbers

A system is a list of steps: ('var', i) (0, 1 = the parameters, 2 .. 8 = the unknowns), ('cst', numerators and denominator of a complex
rational number), ('add' | 'sub' | 'mul', i, j), ('neg', i); and the seven steps that are its rows."""

SC = 1 << 80
FB = 160
UP = FB - 80
ONEF = 1 << FB
N = 7
MON = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
IDX = {m: i for i, m in enumerate(MON)}
FIRST = [0, 1, 3, 6, 10]
PROD = [[] for _ in range(4)]
for _i, _a in enumerate(MON):
    for _j, _b in enumerate(MON):
        _s = (_a[0] + _b[0], _a[1] + _b[1])
        if sum(_s) <= 3:
            PROD[sum(_s)].append((IDX[_s], _i, _j))


def constants(steps):
    """the constants as fixed-point numbers"""
    return [((s[1] << FB) // s[3], (s[2] << FB) // s[3]) if s[0] == 'cst' else None for s in steps]


def pmul(a, b, d):
    re, im = [0] * 10, [0] * 10
    ar, ai = a
    br, bi = b
    for e in range(d + 1):
        for k, i, j in PROD[e]:
            x, y, u, v = ar[i], ai[i], br[j], bi[j]
            if (x or y) and (u or v):
                re[k] += x * u - y * v
                im[k] += x * v + y * u
    return [x >> FB for x in re], [x >> FB for x in im]


def rows_poly(steps, cs, out, pv, zv, d):
    val = []
    for n, s in enumerate(steps):
        op = s[0]
        if op == 'mul':
            val.append(pmul(val[s[1]], val[s[2]], d))
        elif op == 'add':
            a, b = val[s[1]], val[s[2]]
            val.append(([x + y for x, y in zip(a[0], b[0])], [x + y for x, y in zip(a[1], b[1])]))
        elif op == 'sub':
            a, b = val[s[1]], val[s[2]]
            val.append(([x - y for x, y in zip(a[0], b[0])], [x - y for x, y in zip(a[1], b[1])]))
        elif op == 'var':
            val.append(pv[s[1]] if s[1] < 2 else zv[s[1] - 2])
        elif op == 'cst':
            val.append(([cs[n][0]] + [0] * 9, [cs[n][1]] + [0] * 9))
        else:
            a = val[s[1]]
            val.append(([-x for x in a[0]], [-x for x in a[1]]))
    return [val[o] for o in out]


def cm3(a, b):
    """product of a0 + a1 u + a2 v and b0 + b1 u + b2 v up to first order; numbers as (re0, im0, re1, im1, re2, im2)"""
    p, q, p1, q1, p2, q2 = a
    r, s, r1, s1, r2, s2 = b
    return ((p * r - q * s) >> FB, (p * s + q * r) >> FB,
            (p * r1 - q * s1 + p1 * r - q1 * s) >> FB, (p * s1 + q * r1 + p1 * s + q1 * r) >> FB,
            (p * r2 - q * s2 + p2 * r - q2 * s) >> FB, (p * s2 + q * r2 + p2 * s + q2 * r) >> FB)


def jacobian1(steps, cs, out, pv, zv):
    """the Jacobian matrix with respect to the unknowns along the centre, up to first order in u and v"""
    val, grd = [], []
    for n, s in enumerate(steps):
        op = s[0]
        if op == 'mul':
            i, j = s[1], s[2]
            a, b = val[i], val[j]
            val.append(cm3(a, b))
            g = {}
            for v, x in grd[i].items():
                g[v] = cm3(x, b)
            for v, x in grd[j].items():
                y = cm3(x, a)
                h = g.get(v)
                g[v] = y if h is None else tuple(p + q for p, q in zip(h, y))
            grd.append(g)
        elif op == 'add' or op == 'sub':
            i, j = s[1], s[2]
            sg = 1 if op == 'add' else -1
            val.append(tuple(p + sg * q for p, q in zip(val[i], val[j])))
            g = dict(grd[i])
            for v, x in grd[j].items():
                h = g.get(v)
                g[v] = tuple(sg * q for q in x) if h is None else tuple(p + sg * q for p, q in zip(h, x))
            grd.append(g)
        elif op == 'var':
            w = pv[s[1]] if s[1] < 2 else zv[s[1] - 2]
            val.append((w[0][0], w[1][0], w[0][1], w[1][1], w[0][2], w[1][2]))
            grd.append({s[1] - 2: (ONEF, 0, 0, 0, 0, 0)} if s[1] >= 2 else {})
        elif op == 'cst':
            val.append((cs[n][0], cs[n][1], 0, 0, 0, 0))
            grd.append({})
        else:
            val.append(tuple(-p for p in val[s[1]]))
            grd.append({v: tuple(-p for p in x) for v, x in grd[s[1]].items()})
    z = (0,) * 6
    return [[grd[o].get(j, z) for j in range(N)] for o in out]


def inverse(A):
    """inverse of a complex matrix, column pivots by the largest |re| + |im|"""
    n = len(A)
    M = [list(row) + [((ONEF, 0) if i == j else (0, 0)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: (abs(M[r][c][0]) + abs(M[r][c][1]), -r))
        if p != c:
            M[c], M[p] = M[p], M[c]
        a, b = M[c][c]
        d = a * a + b * b
        ia, ib = (a << (2 * FB)) // d, (-b << (2 * FB)) // d
        M[c] = row = [((x * ia - y * ib) >> FB, (x * ib + y * ia) >> FB) if (x or y) else (0, 0) for x, y in M[c]]
        nz = [k for k in range(c, 2 * n) if row[k][0] or row[k][1]]
        for r in range(n):
            if r == c:
                continue
            f, g = M[r][c]
            if f == 0 and g == 0:
                continue
            Mr = M[r]
            for k in nz:
                x, y = row[k]
                u = Mr[k]
                Mr[k] = (u[0] - ((f * x - g * y) >> FB), u[1] - ((f * y + g * x) >> FB))
    return [row[n:] for row in M]


def matmul(A, B):
    r = []
    for row in A:
        o = []
        for j in range(N):
            x = y = 0
            for k in range(N):
                a, b = row[k]
                c, d = B[k][j]
                if (a or b) and (c or d):
                    x += a * c - b * d
                    y += a * d + b * c
            o.append((x >> FB, y >> FB))
        r.append(o)
    return r


def predict(system, xc, hx, sc, hs, root):
    """box and root as whole numbers at scale 2^80; -> list of 420 fixed-point numbers: centre without its constant terms (7 x 9 x (re, im)),
    then for every entry of the inverse (row by row) Y0, Y1, Y2 (re, im each)"""
    steps, out, cs = system
    z9 = [0] * 9
    pv = [([xc << UP, hx << UP, 0] + [0] * 7, [0] * 10), ([sc << UP, 0, hs << UP] + [0] * 7, [0] * 10)]
    zv = [([a << UP] + z9, [b << UP] + z9) for a, b in root]
    J = jacobian1(steps, cs, out, pv, [(z[0], z[1]) for z in zv])
    Y0 = inverse([[(e[0], e[1]) for e in row] for row in J])
    for d in (1, 2, 3):
        F = rows_poly(steps, cs, out, pv, zv, d)
        for j in range(N):
            zr, zi = zv[j]
            for k in range(FIRST[d], FIRST[d + 1]):
                x = y = 0
                for i in range(N):
                    a, b = Y0[j][i]
                    u, v = F[i][0][k], F[i][1][k]
                    x += a * u - b * v
                    y += a * v + b * u
                zr[k] = -(x >> FB)
                zi[k] = -(y >> FB)
    J = jacobian1(steps, cs, out, pv, zv)
    Y = [Y0]
    for t in (2, 4):
        P = matmul(matmul(Y0, [[(e[t], e[t + 1]) for e in row] for row in J]), Y0)
        Y.append([[(-x, -y) for x, y in row] for row in P])
    r = []
    for j in range(N):
        for k in range(1, 10):
            r += [zv[j][0][k], zv[j][1][k]]
    for i in range(N):
        for j in range(N):
            for t in range(3):
                r += Y[t][i][j]
    return r


def unit(T):
    """the last place of a double near the fixed-point number T, as a power of two at scale 2^80 (at least 1)"""
    return max(abs(T).bit_length() - UP - 53, 0)


def near(T, u):
    s = UP + u
    return (T + (1 << (s - 1))) >> s
