"""Light records above a certificate: the 14 centre polynomials (real and imaginary parts of the seven unknowns) up to degree 3 in the
parameters themselves, numbers in units of 2^-80, everything else in the radius; and the same record moved to a part of the box."""
from certificate import N, monomials_of_lean

ONE, HALF = 1 << 80, 1 << 191
TERMS = [(), (0,), (1,), (2,), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
PLACE = {m: i for i, m in enumerate(TERMS)}
OF_LEAN = [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]     # place of the i-th term of the certificate's order


class Record:
    """box: middle and half widths; polynomials: 14 lists of 20 numbers; radii: 14 numbers"""
    def __init__(self, middle, half, polynomials, radii):
        self.middle, self.half, self.polynomials, self.radii = middle, half, polynomials, radii

    def text(self):
        words = ['nat_lit 0x%x' % (joined(z) | r << 3840) for z, r in zip(self.polynomials, self.radii)]
        return '⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (joined(self.middle), joined(self.half, 0), ',\n  '.join(words))

    def corners(self):
        return [a - b for a, b in zip(self.middle, self.half)], [a + b for a, b in zip(self.middle, self.half)]


def joined(numbers, shift=HALF):
    """fields of 192 binary digits, lowest first"""
    r = 0
    for i, x in enumerate(numbers):
        if not 0 <= x + shift < 1 << 192:
            raise OverflowError(x)
        r |= x + shift << 192 * i
    return r


def fields(x, n):
    """the coefficients out of a packed polynomial"""
    b = x.to_bytes(12 * n, 'little')
    f = [int.from_bytes(b[12 * i:12 * i + 12], 'little') for i in range(n)]
    return [-(v >> 1) if v & 1 else v >> 1 for v in f]


def of_certificate(C):
    degree = C['degrees'][0]
    terms = monomials_of_lean(degree)
    c, h = [q[0][1] for q in C['parameters']], [q[1][1] for q in C['parameters']]
    Z, R = [], []
    for a in range(2 * N):
        f = fields(C['centre'][a % N][a // N], len(terms))
        z, rest = [0] * 20, 0
        for i, m in enumerate(terms):
            g = sum(m)
            top, bottom = f[i] << (80 + 64 * g), h[0] ** m[0] * h[1] ** m[1] * h[2] ** m[2] << 64
            d = 0
            if i < 20:
                d = z[OF_LEAN[i]] = (2 * top + bottom) // (2 * bottom)
            rest += abs(top - d * bottom) << 64 * (degree - g)
        s = 64 + 64 * degree
        Z.append(z)
        R.append(max((C['inner'][a] << (16 + s)) + rest + (1 << s) - 1 >> s, 1))
    return Record([x << 16 for x in c], [x << 16 for x in h], Z, R)


def part(record, low, high):
    """the record on the box low .. high; what is lost by rounding goes into the radii"""
    middle = [(a + b) // 2 for a, b in zip(low, high)]
    half = [max(b - c, c - a) for a, b, c in zip(low, high, middle)]
    D = [a - b for a, b in zip(middle, record.middle)]
    Y, R = [], []
    for z, r in zip(record.polynomials, record.radii):
        A = [0] * 20                                     # the coefficients at the new middle, in units of 2^-320
        for i, m in enumerate(TERMS):
            if not z[i]:
                continue
            w = z[i] * ONE ** (3 - len(m))
            for mask in range(1 << len(m)):
                d = 1
                for j in range(len(m)):
                    if not mask >> j & 1:
                        d *= D[m[j]]
                A[PLACE[tuple(sorted(m[j] for j in range(len(m)) if mask >> j & 1))]] += w * d
        y, e = [], r * ONE ** 3
        for i, m in enumerate(TERMS):
            u = ONE ** (3 - len(m))
            y.append((2 * A[i] + u) // (2 * u))
            w = abs(A[i] - y[i] * u)
            for t in m:
                w *= half[t]
            e += w
        Y.append(y)
        R.append(-(-e // ONE ** 3))
    return Record(middle, half, Y, R)


def parts(record, cuts):
    """cuts: 0 = the whole box, or [axis, place, below, above]: the boxes of the leaves in their order, and the tree as Lean text (name of a part = {name}{number})"""
    boxes = []

    def go(t, low, high):
        if t == 0:
            boxes.append((low, high))
            return '(.leaf 0 {name}%d)' % (len(boxes) - 1)
        axis, x = t[0], int(t[1])
        a = go(t[2], low, [x if s == axis else v for s, v in enumerate(high)])
        b = go(t[3], [x if s == axis else v for s, v in enumerate(low)], high)
        return '(.cut %d (nat_lit %d) %s %s)' % (axis, x + HALF, a, b)
    tree = go(cuts, *record.corners())
    return [part(record, low, high) for low, high in boxes], tree
