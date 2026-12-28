#!/usr/bin/env python3
"""Certificates of two zeros that meet ("pair records"): the numbers of a certificate are functions of its box and of one
root.  This module computes them with whole numbers only (Python integers, fixed point, 160 bits after the point), so every
machine gives the same digits; the table keeps, for every number, how many units of its last place the stored number lies
away from the computed one.

Row system: 12 polynomial rows in 3 parameters (var 0 .. 2) and 12 unknowns (var 3 .. 14), as trees
('cst', re, im) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg' | 'conj', a), constants at scale 2^80."""
import math

SC = 1 << 80
FB = 160                       # bits after the point in the fixed-point numbers
UP = FB - 80                   # shift from scale 2^80 to the fixed point
ONEF = 1 << FB
N = 12
MON = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
       (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]
IDX = {m: i for i, m in enumerate(MON)}
NM = len(MON)
DEG = [sum(m) for m in MON]
FIRST = [0, 1, 4, 10, 20]      # MON[FIRST[d]:FIRST[d + 1]] = the monomials of degree d
# products of monomials, by the degree of the product
PROD = [[] for _ in range(4)]
for _i, _a in enumerate(MON):
    for _j, _b in enumerate(MON):
        _s = tuple(x + y for x, y in zip(_a, _b))
        if sum(_s) <= 3:
            PROD[sum(_s)].append((IDX[_s], _i, _j))


# ------------------------------------------------------------------ the rows as one list of steps
def compile_rows(rows):
    """trees -> (steps, outputs); equal parts are computed once"""
    seen, by_id, steps = {}, {}, []

    def conv(e):
        k = id(e)
        if k in by_id:
            return by_id[k][0]
        if e[0] == 'cst':
            key = ('cst', e[1] << UP, e[2] << UP)
        elif e[0] == 'var':
            key = ('var', e[1])
        elif e[0] == 'conj':
            raise ValueError('a row must not contain conj')
        else:
            key = (e[0],) + tuple(conv(x) for x in e[1:])
        n = seen.get(key)
        if n is None:
            n = seen[key] = len(steps)
            steps.append(key)
        by_id[k] = (n, e)
        return n
    out = [conv(r) for r in rows]
    return steps, out


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1]) >> FB, (a[0] * b[1] + a[1] * b[0]) >> FB


def jacobian(prog, p, z):
    """values and derivatives (all 15 variables) of the rows at a point; p, z: fixed-point pairs"""
    steps, out = prog
    val, grd = [], []
    for s in steps:
        op = s[0]
        if op == 'mul':
            i, j = s[1], s[2]
            (a, b), (c, d) = val[i], val[j]
            val.append(((a * c - b * d) >> FB, (a * d + b * c) >> FB))
            gi, gj = grd[i], grd[j]
            g = {}
            for v, (x, y) in gi.items():
                g[v] = [x * c - y * d, x * d + y * c]
            for v, (x, y) in gj.items():
                h = g.get(v)
                if h is None:
                    g[v] = [x * a - y * b, x * b + y * a]
                else:
                    h[0] += x * a - y * b
                    h[1] += x * b + y * a
            grd.append({v: (h[0] >> FB, h[1] >> FB) for v, h in g.items()})
        elif op == 'add' or op == 'sub':
            i, j = s[1], s[2]
            sg = 1 if op == 'add' else -1
            val.append((val[i][0] + sg * val[j][0], val[i][1] + sg * val[j][1]))
            g = dict(grd[i])
            for v, (x, y) in grd[j].items():
                h = g.get(v, (0, 0))
                g[v] = (h[0] + sg * x, h[1] + sg * y)
            grd.append(g)
        elif op == 'var':
            v = s[1]
            val.append(p[v] if v < 3 else z[v - 3])
            grd.append({v: (ONEF, 0)})
        elif op == 'cst':
            val.append((s[1], s[2]))
            grd.append({})
        else:
            val.append((-val[s[1]][0], -val[s[1]][1]))
            grd.append({v: (-x, -y) for v, (x, y) in grd[s[1]].items()})
    F = [val[o] for o in out]
    Jz = [[grd[o].get(3 + j, (0, 0)) for j in range(N)] for o in out]
    Jp = [[grd[o].get(t, (0, 0)) for t in range(3)] for o in out]
    return F, Jz, Jp


def inverse(A):
    """inverse of a complex matrix (fixed point), column pivots by the largest |re| + |im|"""
    n = len(A)
    M = [[x for x in row] + [((ONEF, 0) if i == j else (0, 0)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: (abs(M[r][c][0]) + abs(M[r][c][1]), -r))
        if p != c:
            M[c], M[p] = M[p], M[c]
        a, b = M[c][c]
        d = a * a + b * b
        ia, ib = (a << (2 * FB)) // d, (-b << (2 * FB)) // d
        row = []
        for (x, y) in M[c]:
            row.append(((x * ia - y * ib) >> FB, (x * ib + y * ia) >> FB) if (x or y) else (0, 0))
        M[c] = row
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


def pmul(a, b, d):
    """product of two polynomials, monomials of degree <= d"""
    re, im = [0] * NM, [0] * NM
    ar, ai = a
    br, bi = b
    for e in range(d + 1):
        for k, i, j in PROD[e]:
            x, y, u, v = ar[i], ai[i], br[j], bi[j]
            if (x or y) and (u or v):
                re[k] += x * u - y * v
                im[k] += x * v + y * u
    return [x >> FB for x in re], [x >> FB for x in im]


def rows_poly(prog, pv, zv, d):
    """the rows as polynomials in (parameter - centre) up to degree d"""
    steps, out = prog
    val = []
    for s in steps:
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
            val.append(pv[s[1]] if s[1] < 3 else zv[s[1] - 3])
        elif op == 'cst':
            val.append(([s[1]] + [0] * (NM - 1), [s[2]] + [0] * (NM - 1)))
        else:
            a = val[s[1]]
            val.append(([-x for x in a[0]], [-x for x in a[1]]))
    return [val[o] for o in out]


def path_poly(prog, pc, z0, Yi):
    """the zero as a polynomial of degree 3 in the parameters round the centre (Newton, one more degree every time)"""
    pv = []
    for t in range(3):
        re = [0] * NM
        re[0] = pc[t][0]
        re[1 + t] = ONEF
        pv.append((re, [0] * NM))
    zv = [([z0[j][0]] + [0] * (NM - 1), [z0[j][1]] + [0] * (NM - 1)) for j in range(N)]
    for d in (0, 1, 2, 3):
        F = rows_poly(prog, pv, zv, d)
        lo = FIRST[d]
        hi = FIRST[d + 1]
        for j in range(N):
            zr, zi = zv[j]
            for k in range(lo, hi):
                x = y = 0
                for i in range(N):
                    a, b = Yi[j][i]
                    u, v = F[i][0][k], F[i][1][k]
                    x += a * u - b * v
                    y += a * v + b * u
                zr[k] -= x >> FB
                zi[k] -= y >> FB
    return zv


def csqrt(a, b):
    """square root with real part >= 0 of a + b i (fixed point)"""
    r = math.isqrt(a * a + b * b)
    x = math.isqrt(max((r + a) << (FB - 1), 0))
    y = math.isqrt(max((r - a) << (FB - 1), 0))
    return (x, y if b >= 0 else -y)


def root_poly(zv):
    """sqrt(F1^2 / 4 - F0) along the path, degree 3 (F0 = unknown 6, F1 = unknown 11)"""
    f1 = zv[11]
    sq = pmul(f1, f1, 3)
    D = ([(x >> 2) - y for x, y in zip(sq[0], zv[6][0])], [(x >> 2) - y for x, y in zip(sq[1], zv[6][1])])
    e0 = csqrt(D[0][0], D[1][0])
    if e0 == (0, 0):
        return ([0] * NM, [0] * NM)
    n2 = D[0][0] ** 2 + D[1][0] ** 2
    inv = ((D[0][0] << (2 * FB)) // n2, (-D[1][0] << (2 * FB)) // n2)
    u = ([0] * NM, [0] * NM)
    for k in range(1, NM):
        u[0][k], u[1][k] = cmul((D[0][k], D[1][k]), inv)
    u2 = pmul(u, u, 3)
    u3 = pmul(u2, u, 3)
    re = [(x >> 1) - (y >> 3) + (w >> 4) for x, y, w in zip(u[0], u2[0], u3[0])]
    im = [(x >> 1) - (y >> 3) + (w >> 4) for x, y, w in zip(u[1], u2[1], u3[1])]
    re[0] += ONEF
    out = ([0] * NM, [0] * NM)
    for k in range(NM):
        out[0][k], out[1][k] = cmul((re[k], im[k]), e0)
    return out


def at_offset(poly, t, q):
    """value of a polynomial at the centre + q in direction t"""
    e = [0, 0, 0]
    r = []
    for part in poly:
        v, qq = part[0], ONEF
        for d in (1, 2, 3):
            qq = (qq * q) >> FB
            e[t] = d
            v += (part[IDX[tuple(e)]] * qq) >> FB
        e[t] = 0
        r.append(v)
    return tuple(r)


# ------------------------------------------------------------------ everything a certificate is made of, computed
def dbl(i):
    """the double that a whole number at scale 2^80 stands for (exact for all numbers used here)"""
    return i / SC


def predict(prog, pcI, hI, cR, cI):
    """pcI, hI: centre and half widths, cR, cI: the root, all at scale 2^80.  Returns fixed-point numbers:
    V (12 x 3), Y (12 x 12), DY[t] = Y(centre + d_t) - Y(centre - d_t) (12 x 12), path (12 polynomials), eta (polynomial),
    and scl[t] = the double 1 / (2 d_t)"""
    pc = [(x << UP, 0) for x in pcI[:3]]
    z0 = [(a << UP, b << UP) for a, b in zip(cR, cI)]
    _, Jz, Jp = jacobian(prog, pc, z0)
    Y = inverse(Jz)
    path = path_poly(prog, pc, z0, Y)
    V = [[(path[j][0][1 + t], path[j][1][1 + t]) for t in range(3)] for j in range(N)]
    DY, scl = [], []
    for t in range(3):
        d = 1e-6 * dbl(hI[t])
        c = dbl(pcI[t])
        side = []
        for x in (c + d, c - d):
            num, den = x.as_integer_ratio()
            xf = (num << FB) // den
            pt = list(pc)
            pt[t] = (xf, 0)
            q = xf - pc[t][0]
            _, J1, _ = jacobian(prog, pt, [at_offset(path[j], t, q) for j in range(N)])
            side.append(inverse(J1))
        DY.append([[(side[0][a][b][0] - side[1][a][b][0], side[0][a][b][1] - side[1][a][b][1]) for b in range(N)] for a in range(N)])
        scl.append(1.0 / (2 * d))
    return V, Y, DY, path, root_poly(path), scl


def unit(T):
    """the last place of a double near the fixed-point number T, as a power of two at scale 2^80 (at least 1)"""
    b = abs(T).bit_length() - UP          # bits of |T| at scale 2^80
    return max(b - 53, 0)


def near(T, u):
    """T at scale 2^80 rounded to a multiple of 2^u, divided by 2^u"""
    s = UP + u
    return (T + (1 << (s - 1))) >> s
