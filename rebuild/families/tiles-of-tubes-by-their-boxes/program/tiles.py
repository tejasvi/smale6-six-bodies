"""One tile of a tube: from its boxes to its numbers and its text.

A box is (lowest real part, highest real part, lowest imaginary part, highest imaginary part), whole numbers in units of 2^-36, as the Lean type CBall.
Sums are exact, a product is rounded outwards.  All other operations are on whole numbers too; the only decimal fraction (0.01 in `wider`) is an
ordinary double and gives the same whole number on every machine."""
import json
import os

ONE = 2 ** 36
TREES = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'trees.json')))


def point(p):
    return (p[0], p[0], p[1], p[1])


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def neg(a):
    return (-a[1], -a[0], -a[3], -a[2])


def sub(a, b):
    return (a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2])


def low(a, b, c, d):
    p, q, r, s = a * c, a * d, b * c, b * d
    return min(p, q, r, s) // ONE, -(-max(p, q, r, s) // ONE)


def mul(a, b):
    rl, rh = low(a[0], a[1], b[0], b[1])
    il, ih = low(a[2], a[3], b[2], b[3])
    sl, sh = low(a[0], a[1], b[2], b[3])
    tl, th = low(a[2], a[3], b[0], b[1])
    return (rl - ih, rh - il, sl + tl, sh + th)


def run(program, env):
    """the values of the trees of one group (data/trees.json: steps, each with the numbers of earlier steps) over the boxes env"""
    v = []
    for s in program['steps']:
        o = s[0]
        if o == 'mul':
            v.append(mul(v[s[1]], v[s[2]]))
        elif o == 'add':
            v.append(add(v[s[1]], v[s[2]]))
        elif o == 'sub':
            v.append(sub(v[s[1]], v[s[2]]))
        elif o == 'v':
            v.append(env[s[1]])
        elif o == 'z':
            v.append(point((s[1] * ONE, 0)))
        elif o == 'i':
            v.append(point((0, ONE)))
        elif o == 'neg':
            v.append(neg(v[s[1]]))
        elif o == 'half':
            a = v[s[1]]
            v.append((a[0] // 2, -(-a[1] // 2), a[2] // 2, -(-a[3] // 2)))
        else:
            raise ValueError(o)
    return [v[i] for i in program['out']]


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def inverse(A):
    """the inverse of a 7 x 7 matrix of Gaussian integers (unit 2^-37), rounded to the unit 2^-36: elimination without fractions, so every step is exact"""
    n = 7
    M = [list(A[i]) + [(1, 0) if i == j else (0, 0) for j in range(n)] for i in range(n)]
    d = (1, 0)
    for c in range(n):
        r = max(range(c, n), key=lambda i: M[i][c][0] ** 2 + M[i][c][1] ** 2)
        M[c], M[r] = M[r], M[c]
        if r != c:
            M[c] = [(-x, -y) for x, y in M[c]]
        p, m = M[c][c], d[0] ** 2 + d[1] ** 2
        for i in range(n):
            if i == c:
                continue
            f, R = M[i][c], []
            for a, b in zip(M[i], M[c]):
                x, y = cmul(p, a), cmul(f, b)
                x, y = cmul((x[0] - y[0], x[1] - y[1]), (d[0], -d[1]))
                R.append((x // m, y // m))
            M[i] = R
        d = p
    m = d[0] ** 2 + d[1] ** 2
    out = []
    for i in range(n):
        row = []
        for a in M[i][n:]:
            x, y = cmul(a, (d[0], -d[1]))
            row.append((nearest(x << 73, m), nearest(y << 73, m)))
        out.append(row)
    return out


def nearest(a, m):
    q, r = divmod(a, m)
    return q + (2 * r > m or (2 * r == m and q % 2 == 1))


def wider(a, part, more):
    x, y = (a[1] - a[0]) * part + more, (a[3] - a[2]) * part + more
    return (int(a[0] - x), int(a[1] + x), int(a[2] - y), int(a[3] + y))


def total(x):
    s = x[0]
    for y in x[1:]:
        s = add(s, y)
    return s


def image(x2, h, p, ph, z, R, W, F, AX, CN, SA):
    """the image of the tile's boxes under the Newton step, as the Lean function TTile.Kf"""
    dx, dh = sub(x2, p), sub(h, ph)
    pw = [dh]
    for _ in range(5):
        pw.append(mul(pw[-1], dh))
    out = []
    for i in range(7):
        r = [point(q) for q in R[i]]
        rf = total([mul(r[k], F[k]) for k in range(7)])
        ra = total([mul(r[k], AX[k]) for k in range(7)])
        rc = [mul(total([mul(r[k], CN[n * 7 + k]) for k in range(7)]), pw[n]) for n in range(6)]
        rp = add(mul(ra, dx), total(rc))
        ez = total([mul(sub(point((ONE if i == k else 0, 0)), total([mul(r[m], SA[m * 7 + k]) for m in range(7)])), sub(W[k], z[k])) for k in range(7)])
        out.append(add(sub(sub(z[i], rf), rp), ez))
    return out


def tile(name, x2, h, W, other=()):
    """the three lines of a tile.  x2: range of the first parameter; h: box of the second; W: the seven boxes of the root; other: entries of the inverse
    matrix (row, column, part, difference) where the first writer's last digit is not the nearest one"""
    x2, h, W = (x2[0], x2[1], 0, 0), tuple(h), [tuple(w) for w in W]
    p, ph = ((x2[0] + x2[1]) // 2, 0), ((h[0] + h[1]) // 2, (h[2] + h[3]) // 2)
    z = [((w[0] + w[1]) // 2, (w[2] + w[3]) // 2) for w in W]
    P, H, Z = point(p), point(ph), [point(q) for q in z]
    F = run(TREES['F'], [P, Z[0], H] + Z[1:] + Z[1:] + [Z[0], P, H])
    Q = run(TREES['P'], [x2, Z[0], H] + Z[1:] + Z[1:] + [Z[0], P, H])
    SA = run(TREES['S'], [x2, W[0], h] + W[1:] + Z[1:] + [Z[0], x2, h])
    R = inverse([[(SA[7 * m + k][0] + SA[7 * m + k][1], SA[7 * m + k][2] + SA[7 * m + k][3]) for k in range(7)] for m in range(7)])
    for i, k, part, d in other:
        q = list(R[i][k])
        q[part] += d
        R[i][k] = tuple(q)
    if name[0] == 'T':
        V = [wider(b, 0.01, 2 ** 6) for b in image(x2, h, P, H, Z, R, W, F, Q[:7], Q[7:], SA)]
    else:
        V = W
    n = 0
    for k, v in enumerate(v for b in F + Q + SA for v in b):
        n |= (v + 2 ** 63) << (64 * k)
    s = name[1:] if name[0] == 'T' else name
    box = lambda b: 'CBall.mk (%d) (%d) (%d) (%d)' % b  # noqa: E731
    pair = lambda q: '((%d), (%d))' % q  # noqa: E731
    t = '⟨%s, %s, (%d), %s, [%s], [%s], [%s], [%s]⟩' % (box(x2), box(h), p[0], pair(ph), ', '.join(map(pair, z)),
                                                       ', '.join('[' + ', '.join(map(pair, r)) + ']' for r in R), ', '.join(map(box, W)), ', '.join(map(box, V)))
    return ('noncomputable def %s : TTile := %s\nnoncomputable def PV%s : Nat := 0x%x\nnoncomputable def V%s : TVals := decValsOnly PV%s\n' % (name, t, s, n, s, s)), R
