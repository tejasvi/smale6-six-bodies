"""exact.py: the numbers of the files, all in whole numbers (no rounding of the machine enters).

A certificate holds twelve functions of three parameters u1, u2, u3 (each in [-1, 1]) as polynomials with whole coefficients in units of 2^-64, and a radius for each real and imaginary part:
c_0 .. c_6, v_2 .. v_5 and D. The two solutions of a box are c + h v and c - h v with h^2 = D and v_6 = 1. The possible values of h are covered by squares (a, b, s): centre a + i b, half side s.
Over one square both solutions with such an h lie in ONE tube: centre c + (a + i b) v, radius r(c) + s (|Re v| + |Im v|) + rounding. That tube is written as a record: cubic polynomials in the
true parameters (units of 2^-80) with 14 radii, and a rectangle around its values. A record can be moved to a part of its box (part)."""
S = 64
SC = 1 << 80
OFF = 1 << 191
MON = [(), (0,), (1,), (2,), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2),
       (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
PLACE = {m: i for i, m in enumerate(MON)}
FIELD = [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]     # field of a record for the i-th monomial of degree <= 3


def monos(d):
    """exponents of the monomials of degree <= d in the order of the files"""
    return [(t - i, i - j, j) for t in range(d + 1) for i in range(t + 1) for j in range(i + 1)]


def pack(v, wd):
    """whole numbers as one: fields of wd bits, the sign in the lowest bit"""
    r = 0
    for i, a in enumerate(v):
        r |= (2 * -a + 1 if a < 0 else 2 * a) << (wd * i)
    return r


def pack192(v, signed=True):
    r = 0
    for i, x in enumerate(v):
        r |= (x + OFF if signed else x) << (192 * i)
    return r


def up(x, y):
    return -(-x // y)


# ---- a bound of a polynomial over the box: the sum of the moduli of its Chebyshev coefficients. Polynomials as nested lists [i][j][k]
def add(n, a, b):
    if n == 0:
        return a + b
    m = min(len(a), len(b))
    return [add(n - 1, x, y) for x, y in zip(a, b)] + (a[m:] if len(a) > m else b[m:])


def shl(n, k, a):
    return a << k if n == 0 else [shl(n - 1, k, x) for x in a]


def times2x(n, b):
    """2 x (sum of b_k T_k)"""
    return add(n, [0 if n == 1 else [], shl(n - 1, 1, b[0])] + b[1:], b[1:]) if b else []


def cheb(n, p):
    """Chebyshev coefficients of 2^(len p) p"""
    return add(n, [shl(n - 1, len(p), p[0])], times2x(n, cheb(n, p[1:]))) if p else []


def bound(n, p):
    return abs(p) if n == 0 else up(sum(bound(n - 1, q) for q in cheb(n, p)), 1 << len(p))


def nest(ms, v):
    r = []
    for (i, j, k), c in zip(ms, v):
        if c:
            while len(r) <= i:
                r.append([])
            while len(r[i]) <= j:
                r[i].append([])
            while len(r[i][j]) <= k:
                r[i][j].append(0)
            r[i][j][k] += c
    return r


class Certificate:
    """deg = degree of the twelve polynomials, cen[l] = (real parts, imaginary parts) of the coefficients, rin = 24 radii, boxes = (centre, half width) of the three parameters, units 2^-64"""

    def __init__(self, deg, cen, rin, boxes):
        self.deg, self.cen, self.rin, self.boxes, self.ms = deg, cen, rin, boxes, monos(deg)
        of = lambda l, p, less=0: bound(3, add(3, nest(self.ms, cen[l][p]), [[[-less]]])) + rin[l + 12 * p]
        self.D0 = cen[11][0][0], cen[11][1][0]                                       # the middle of D
        self.eD = of(11, 0, self.D0[0]), of(11, 1, self.D0[1])                        # how far D is from it
        self.V = {j: of(5 + j, 0) + of(5 + j, 1) for j in range(2, 6)}                # bound of |Re v_j| + |Im v_j|
        self.V[6] = 1 << S

    def tube(self, a, b, s):
        """tube of the square: seven pairs of coefficient lists and 14 radii"""
        n = len(self.ms)
        one = [1 << S] + [0] * (n - 1), [0] * n
        cen, rin = [], [0] * 14
        for j in range(7):
            cR, cI = self.cen[j]
            if j < 2:
                cen.append((cR, cI))
                rin[j], rin[7 + j] = self.rin[j], self.rin[12 + j]
                continue
            (vR, vI), r0, r1 = (one, 0, 0) if j == 6 else (self.cen[5 + j], self.rin[5 + j], self.rin[17 + j])
            x = [(c << S) + a * p - b * q for c, p, q in zip(cR, vR, vI)]
            y = [(c << S) + a * q + b * p for c, p, q in zip(cI, vR, vI)]
            X, Y = ([(t + (1 << S - 1)) >> S for t in z] for z in (x, y))
            dx, dy = (sum(abs(t - (T << S)) for t, T in zip(z, Z)) for z, Z in ((x, X), (y, Y)))
            rin[j] = self.rin[j] + up(dx + abs(a) * r0 + abs(b) * r1 + s * self.V[j], 1 << S)
            rin[7 + j] = self.rin[12 + j] + up(dy + abs(a) * r1 + abs(b) * r0 + s * self.V[j], 1 << S)
            cen.append((X, Y))
        return cen, rin

    def record(self, cen, rin):
        """the record that contains the tube: centre and half widths of its box, 14 cubic polynomials, 14 radii"""
        c, h = zip(*self.boxes)
        g, rows, radii = self.deg, [], []
        for a in range(14):
            f, z, rest = cen[a % 7][a // 7], [0] * 20, 0
            for i, m in enumerate(self.ms):
                d = sum(m)
                num, den = f[i] << (80 + S * d), h[0] ** m[0] * h[1] ** m[1] * h[2] ** m[2] << S
                q = 0
                if i < 20:
                    q = z[FIELD[i]] = (2 * num + den) // (2 * den)
                rest += abs(num - q * den) << S * (g - d)
            rows.append(z)
            radii.append(max(1, up((rin[a] << (80 + S * g)) + rest, 1 << (S + S * g))))
        return [x << 16 for x in c], [x << 16 for x in h], rows, radii


def rectangle(rec):
    """a rectangle around each of the seven values of the record: 28 numbers in one"""
    _, h, rows, radii = rec
    lo, hi = [], []
    for z, r in zip(rows, radii):
        d = r + 4
        for k, a, b in ((1, 1, 4), (2, 4, 10), (3, 10, 20)):
            t = 0
            for i in range(a, b):
                w = abs(z[i])
                for x in MON[i]:
                    w *= h[x]
                t += w
            d += up(t, SC ** k)
        lo.append(z[0] - d)
        hi.append(z[0] + d)
    return pack192(lo[:7] + hi[:7] + lo[7:] + hi[7:])


def part(rec, lo, hi):
    """the record moved to the part lo .. hi of its box"""
    pc, _, rows, radii = rec
    c = [(a + b) // 2 for a, b in zip(lo, hi)]
    h = [max(b - m, m - a) for a, b, m in zip(lo, hi, c)]
    D = [x - y for x, y in zip(c, pc)]
    out, rad = [], []
    for z, r in zip(rows, radii):
        A = [0] * 20
        for i, m in enumerate(MON):
            if z[i]:
                w = z[i] * SC ** (3 - len(m))
                for mask in range(1 << len(m)):
                    d = 1
                    for j, x in enumerate(m):
                        if not mask >> j & 1:
                            d *= D[x]
                    A[PLACE[tuple(sorted(x for j, x in enumerate(m) if mask >> j & 1))]] += w * d
        y, e = [], r * SC ** 3
        for i, m in enumerate(MON):
            u = SC ** (3 - len(m))
            q = (2 * A[i] + u) // (2 * u)
            w = abs(A[i] - q * u)
            for x in m:
                w *= h[x]
            e += w
            y.append(q)
        out.append(y)
        rad.append(up(e, SC ** 3))
    return c, h, out, rad
