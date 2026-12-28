"""All numbers of one small box of a wall cell, out of the box and a rough zero.

The same 455 whole numbers as in leaf_cell.py, but here they were computed with many digits and then rounded to the nearest multiple of 2^-80;
so nothing in them depends on a machine. The polynomial of order 3 is the one that passes through the zero at ten points of the box (the
centre, the middles of the four sides, three corners, and two points half way to the side). The approximate inverse is the inverse of the
derivative at the centre, and its linear parts are half the differences between opposite sides. All of this is done in whole numbers."""
import leaf_cell
import root
from root import ONE, S, Q, exact

HALF = 1 << (S - 81)


def zero(start, x2, x3):
    """the zero near start: Newton steps in floating point, then corrections out of exact values of the equations, to some fifty digits"""
    z, a, b = start, x2.r / ONE, x3.r / ONE
    for _ in range(12):
        F, J = leaf_cell.at_point(z, a, b)
        LU = root.factors(J)
        d = root.solution(LU, F)
        z = [p - q for p, q in zip(z, d)]
        if max(map(abs, d)) < 1e-9:
            break
    w = [exact(v) for v in z]
    for _ in range(12):
        d = root.solution(LU, [complex(f.r / ONE, f.i / ONE) for f in root.plain(w, x2, x3)])
        w = [p - exact(q) for p, q in zip(w, d)]
        if max(map(abs, d)) < 1e-46:
            break
    return w


def inverse(M):
    """the inverse of a matrix of pairs of whole numbers, by elimination"""
    n = len(M)
    A = [[(z.r, z.i) for z in (z if isinstance(z, Q) else exact(z) for z in r)] + [(ONE if i == j else 0, 0) for j in range(n)] for i, r in enumerate(M)]
    for j in range(n):
        p = max(range(j, n), key=lambda t: abs(A[t][j][0]) + abs(A[t][j][1]))
        A[j], A[p] = A[p], A[j]
        a, b = A[j][j]
        m = a * a + b * b
        c, d = (a << 2 * S) // m, (-b << 2 * S) // m
        top = A[j] = [((c * x - d * y) >> S, (c * y + d * x) >> S) for x, y in A[j]]
        for i in range(n):
            a, b = A[i][j]
            if i != j and (a or b):
                A[i] = [(x - ((a * u - b * v) >> S), y - ((a * v + b * u) >> S)) for (x, y), (u, v) in zip(A[i], top)]
    return [r[n:] for r in A]


def leaf(zm, box, rcert, rtube, sc, test):
    """The 455 whole numbers. zm: seven complex numbers near the zero at the centre; box = (centre and half width in x2, in x3), times 2^80."""
    x2, hw2, x3, hw3 = (v << (S - 80) for v in box)
    Z = {}

    def at(u, v, start):
        """the zero at the point (u, v) halves of the box away from the centre"""
        x, y = Q(x2 + hw2 * u // 2), Q(x3 + hw3 * v // 2)
        Z[u, v] = zero(start, x, y)
        return [complex(p.r / ONE, p.i / ONE) for p in Z[u, v]], x, y

    def inverse_at(w, x, y):
        J = leaf_cell.at_point(Z[w], x, y)[1]
        return inverse(J)
    o, x, y = at(0, 0, zm)
    Y0 = inverse_at((0, 0), x, y)
    sides, Y = {}, {}
    for u, v in ((2, 0), (0, 2)):
        p, x, y = at(u, v, o)
        Y[u, v] = inverse_at((u, v), x, y)
        m, x, y = at(-u, -v, [2 * a - b for a, b in zip(o, p)])
        Y[-u, -v] = inverse_at((-u, -v), x, y)
        at(u // 2, v // 2, [(a + b) / 2 for a, b in zip(o, p)])
        sides[u, v], sides[-u, -v] = p, m
    for u, v in ((2, 2), (-2, 2), (2, -2)):
        at(u, v, [a + b - c for a, b, c in zip(sides[u, 0], sides[0, v], o)])
    f = list(box)
    for i in range(7):
        V = {k: (w[i].r, w[i].i) for k, w in Z.items()}
        c = [V[0, 0]] + [None] * 9
        P = {k: (w[0] - c[0][0], w[1] - c[0][1]) for k, w in V.items()}
        for one, two, three, s in ((1, 3, 6, (1, 0)), (2, 5, 9, (0, 1))):              # along u, along v
            a, b, h = P[2 * s[0], 2 * s[1]], P[-2 * s[0], -2 * s[1]], P[s]
            c[two] = tuple((p + q) >> 1 for p, q in zip(a, b))
            half = tuple((p - q) >> 1 for p, q in zip(a, b))
            c[one] = tuple((8 * p - 2 * q - r) // 3 for p, q, r in zip(h, c[two], half))
            c[three] = tuple(p - q for p, q in zip(half, c[one]))
        A, B, C = (tuple(P[u, v][k] - P[u, 0][k] - P[0, v][k] for k in (0, 1)) for u, v in ((2, 2), (-2, 2), (2, -2)))
        c[4] = tuple(-(p + q) >> 1 for p, q in zip(B, C))
        c[7] = tuple((p + q) >> 1 for p, q in zip(A, B))
        c[8] = tuple((p + q) >> 1 for p, q in zip(A, C))
        for p, q in c:
            f += (p + HALF) >> (S - 80), (q + HALF) >> (S - 80)
        f.append(0)
    for i in range(7):
        for j in range(7):
            p, q = Y0[i][j]
            f += (p + HALF) >> (S - 80), (q + HALF) >> (S - 80)
            for u, v in ((2, 0), (0, 2)):
                (p, q), (r, s) = Y[u, v][i][j], Y[-u, -v][i][j]
                f += ((p - r) // 2 + HALF) >> (S - 80), ((q - s) // 2 + HALF) >> (S - 80)
    return f + [rcert, rtube] + list(sc) + [test]
