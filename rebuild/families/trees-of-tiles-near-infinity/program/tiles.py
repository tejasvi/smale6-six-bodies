"""tiles.py: the numbers and the texts of files of tiles over one chart (called by make_file.py)

A sheet is one zero of seven equations in seven complex unknowns y = (s, k, q02, q12, q03, q13, q23) that is followed over a box of two
real parameters (x2, x3). The box is cut into halves again and again; over each piece there is one TILE: a cubic polynomial for the zero,
an approximate inverse of the matrix of derivatives that depends linearly on (x2, x3), two radii and seven weights.

From the box of a tile and the zero at its centre (fourteen doubles) the 140 numbers of the polynomial and the 294 of the inverse follow
by fixed steps in double precision; the steps are written out here one by one (linear.py holds the matrix ones), so that they give the
same last digits on every computer. The radii, the weights and the remark behind the box are saved in the table.
"""
import math
import struct

from linear import inverse, product, times

SC = 1 << 80   # all integers of the certificates are multiples of 2^-80


class Number(complex):
    """a complex number whose product is formed by two products and one sum, each rounded; only used where Python's own is not"""
    __slots__ = ()

    def __mul__(a, b): b = complex(b); return Number(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real)
    def __add__(a, b): b = complex(b); return Number(a.real + b.real, a.imag + b.imag)
    def __sub__(a, b): b = complex(b); return Number(a.real - b.real, a.imag - b.imag)
    def __rsub__(a, b): b = complex(b); return Number(b.real - a.real, b.imag - a.imag)
    def __neg__(a): return Number(-a.real, -a.imag)
    __rmul__, __radd__ = __mul__, __add__


def plain_products():
    """does Python on this computer round the two products of a complex product one by one? (On some processors the compiler fuses them.)"""
    x, y = 0.1, 0.7
    for _ in range(40):
        x, y = 3.9 * x * (1 - x), 3.8 * y * (1 - y)
        a, b = complex(x, y), complex(y, x * x)
        if a * b != complex(a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real): return False
    return True


number = complex if plain_products() else Number
I = number(0, 1)


# ---------------------------------------------------------------- 1. the seven equations
#   g0 = q02^2 (i - x2) (i s^2 - k) + 4        g1 = q12^2 (-i - x2) (-i s^2 - k) + 4
#   g2 = q03^2 (i - x3) (i s^2 - 1) + 4        g3 = q13^2 (-i - x3) (-i s^2 - 1) + 4        g4 = q23^2 (x2 - x3) (k - 1) + 4
#   g5 = D1 (a - c) - D0 (b - d)               g6 = 2 i K (s^3 a d - e) - S (D1 c - D0 d)
#   a .. e = the cubes of q02 .. q23, K = x3 k - x2, D1, D0 = (k - 1) + s^2 (x3 - x2) +- i K, S = s^3 (a + d - e) - 1
def derivatives(y, x2, x3):
    """the matrix of the derivatives at a point, seven rows of pairs (real part, imaginary part)"""
    s, k, q02, q12, q03, q13, q23 = y
    a, b, c, d, e = (q * (q * q) for q in (q02, q12, q03, q13, q23))
    r02, r12, r03, r13, r23 = (q * q for q in (q02, q12, q03, q13, q23))
    K = x3 * k - x2
    D1 = (k - 1) + I * K + s * s * (x3 - x2)
    D0 = (k - 1) - I * K + s * s * (x3 - x2)
    s3 = s * (s * s)
    S = s3 * (a + d - e) - 1
    E = D1 * c - D0 * d
    J = [[number(0)] * 7 for _ in range(7)]
    J[0][0] = r02 * (I - x2) * 2 * I * s
    J[0][1] = -r02 * (I - x2)
    J[0][2] = 2 * q02 * (I - x2) * (I * s * s - k)
    J[1][0] = r12 * (-I - x2) * (-2 * I * s)
    J[1][1] = -r12 * (-I - x2)
    J[1][3] = 2 * q12 * (-I - x2) * (-I * s * s - k)
    J[2][0] = r03 * (I - x3) * 2 * I * s
    J[2][4] = 2 * q03 * (I - x3) * (I * s * s - 1)
    J[3][0] = r13 * (-I - x3) * (-2 * I * s)
    J[3][5] = 2 * q13 * (-I - x3) * (-I * s * s - 1)
    J[4][1] = r23 * (x2 - x3)
    J[4][6] = 2 * q23 * (x2 - x3) * (k - 1)
    J[5][0] = 2 * s * (x3 - x2) * ((a - c) - (b - d))
    J[5][1] = (1 + I * x3) * (a - c) - (1 - I * x3) * (b - d)
    J[5][2] = D1 * 3 * r02
    J[5][3] = -D0 * 3 * r12
    J[5][4] = -D1 * 3 * r03
    J[5][5] = D0 * 3 * r13
    J[6][0] = 2 * I * K * 3 * s * s * a * d - 3 * s * s * (a + d - e) * E - S * 2 * s * (x3 - x2) * (c - d)
    J[6][1] = 2 * I * x3 * (s3 * a * d - e) - S * ((1 + I * x3) * c - (1 - I * x3) * d)
    J[6][2] = (2 * I * K * s3 * d - s3 * E) * 3 * r02
    J[6][4] = (-S * D1) * 3 * r03
    J[6][5] = (2 * I * K * s3 * a - s3 * E + S * D0) * 3 * r13
    J[6][6] = (-2 * I * K + s3 * E) * 3 * r23
    return [[(v.real, v.imag) for v in row] for row in J]


# polynomials of degree 3 in (u, v), ten coefficients in the order 1, u, v, u^2, u v, v^2, u^3, u^2 v, u v^2, v^3
def mul(p, q):
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9 = p
    b0, b1, b2, b3, b4, b5, b6, b7, b8, b9 = q
    return [
        a0 * b0,
        a0 * b1 + a1 * b0,
        a0 * b2 + a2 * b0,
        a0 * b3 + a1 * b1 + a3 * b0,
        a0 * b4 + a1 * b2 + a2 * b1 + a4 * b0,
        a0 * b5 + a2 * b2 + a5 * b0,
        a0 * b6 + a1 * b3 + a3 * b1 + a6 * b0,
        a0 * b7 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a7 * b0,
        a0 * b8 + a1 * b5 + a2 * b4 + a4 * b2 + a5 * b1 + a8 * b0,
        a0 * b9 + a2 * b5 + a5 * b2 + a9 * b0,
    ]


def add(p, q): return [a + b for a, b in zip(p, q)]
def sub(p, q): return [a - b for a, b in zip(p, q)]
def times_i(p, n=1): return [number(-n * a.imag, n * a.real) for a in p]      # i n p
def plus(p, c): return [p[0] + c] + p[1:]


def equations(z, x2, x3):
    """the seven equations on polynomials"""
    s, k, q02, q12, q03, q13, q23 = z
    s2 = mul(s, s)
    s3 = mul(s2, s)
    r02, r12, r03, r13, r23 = (mul(q, q) for q in (q02, q12, q03, q13, q23))
    a, b, c, d, e = (mul(r, q) for r, q in ((r02, q02), (r12, q12), (r03, q03), (r13, q13), (r23, q23)))
    K = sub(mul(x3, k), x2)
    base = add(plus(k, -1), mul(s2, sub(x3, x2)))
    D1, D0 = add(base, times_i(K)), sub(base, times_i(K))
    S = plus(mul(s3, sub(add(a, d), e)), -1)
    E = sub(mul(D1, c), mul(D0, d))
    is2, minus = times_i(s2), lambda p: [-t for t in p]
    return [
        plus(mul(r02, mul(plus(minus(x2), I), sub(is2, k))), 4),
        plus(mul(r12, mul(plus(minus(x2), -I), sub(minus(is2), k))), 4),
        plus(mul(r03, mul(plus(minus(x3), I), plus(is2, -1))), 4),
        plus(mul(r13, mul(plus(minus(x3), -I), plus(minus(is2), -1))), 4),
        plus(mul(r23, mul(sub(x2, x3), plus(k, -1))), 4),
        sub(mul(D1, sub(a, c)), mul(D0, sub(b, d))),
        sub(mul(times_i(K, 2), sub(mul(s3, mul(a, d)), e)), mul(S, E)),
    ]


# ---------------------------------------------------------------- 2. the numbers of a tile
def to_int(x):
    """x * 2^80, rounded"""
    if x == 0.0: return 0
    m, e = math.frexp(x)
    n, shift = int(m * (1 << 53)), e + 27
    return n << shift if shift >= 0 else (n + (1 << (-shift - 1))) >> (-shift)


def numbers(box, zero, sky):
    """box = (centre x2, half width, centre x3, half width) in units of 2^-80, zero = seven complex numbers; sky = the form of the matrix
    steps (linear.py) -> 434 integers: the polynomials of the seven unknowns, then the inverse"""
    x2, h2, x3, h3 = (b / SC for b in box)
    Y = inverse(derivatives(zero, x2, x3), sky)
    o = number(0)
    p2, p3 = [number(x2), number(h2)] + [o] * 8, [number(x3), o, number(h3)] + [o] * 7
    z = [[w] + [o] * 9 for w in zero]
    for places in ((1, 2), (3, 4, 5), (6, 7, 8, 9)):
        F = equations(z, p2, p3)
        for m in places:
            for i, (r, t) in enumerate(times(Y, [(f[m].real, f[m].imag) for f in F], sky)): z[i][m] = number(-r, -t)

    def at(u, v): return derivatives([p[0] + p[1] * u + p[2] * v for p in z], x2 + h2 * u, x3 + h3 * v)
    h = 1e-6
    r = 1.0 / (2 * h)

    def slope(A, B):
        D = [[((a[0] - b[0]) * r, (a[1] - b[1]) * r) for a, b in zip(p, q)] for p, q in zip(A, B)]
        return product(product(Y, D, sky), Y, sky)
    Y1, Y2 = slope(at(h, 0), at(-h, 0)), slope(at(0, h), at(0, -h))
    out = [to_int(t) for p in z for c in p for t in (c.real, c.imag)]
    for i in range(7):
        for j in range(7):
            out += [to_int(Y[i][j][0]), to_int(Y[i][j][1]), to_int(-Y1[i][j][0]), to_int(-Y1[i][j][1]), to_int(-Y2[i][j][0]), to_int(-Y2[i][j][1])]
    return out


def last_place(n):
    """the unit of the last place of a double with this value (times 2^80)"""
    return 1 << max(0, abs(n).bit_length() - 53)


# ---------------------------------------------------------------- 3. the texts
def c(re, im): return '{ re := %d, im := %d }' % (re, im)


def tile_text(box, n, radii, weights):
    z = ', '.join('z%d := { %s, e := 0 }' % (i, ', '.join('a%d := %s' % (k, c(n[20 * i + 2 * k], n[20 * i + 2 * k + 1])) for k in range(10))) for i in range(7))
    y = ', '.join('Y%d := { %s }' % (i, ', '.join('r%d := { %s }' % (j, ', '.join('a%d := %s' % (k, c(n[140 + 42 * i + 6 * j + 2 * k], n[141 + 42 * i + 6 * j + 2 * k])) for k in range(3))) for j in range(7))) for i in range(7))
    return '{ x2c := %d, hw2 := %d, x3c := %d, hw3 := %d, zCub := { %s }, %s, rCert := %d, rTube := %d, %s, killKind := 9 }' % (
        *box, z, y, *radii, ', '.join('sc%d := %d' % (k, w) for k, w in enumerate(weights)))


def fraction(n):
    """n / 2^80 as a fraction in lowest terms"""
    g = math.gcd(n, SC)
    return '%d' % (n // g) if g == SC else '%d/%d' % (n // g, SC // g)


def cut(shape, box):
    """shape: x = cut into halves by a line x2 = const, y = by a line x3 = const, then the two halves; t = a tile
    -> the tree as Lean writes it, its proof, the boxes of the tiles"""
    at, boxes = 0, []

    def node(a, b, d, e):
        nonlocal at
        k = shape[at]; at += 1
        if k == 't':
            i = len(boxes); boxes.append((a, b, d, e))
            return '(SheetTree.leaf t%d)' % i, '(allB_leaf t%d_ok)' % i
        m = (a + b) // 2 if k == 'x' else (d + e) // 2
        p, q = (node(a, m, d, e), node(m, b, d, e)) if k == 'x' else (node(a, b, d, m), node(a, b, m, e))
        return '(SheetTree.split%s (%d) %s %s)' % (k.upper(), m, p[0], q[0]), '(allB_split%s %s %s)' % (k.upper(), p[1], q[1])
    tree, proof = node(*box)
    if at != len(shape): raise ValueError('shape')
    return tree, proof, boxes


OPEN = 'open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 H1bFold.BChkV1 H1bTiles.SupV1'


def file_text(module, head, box, shape, tiles):
    """tiles = for every tile (434 integers, two radii, seven weights, the remark)"""
    tree, proof, boxes = cut(shape, box)
    out = ['import H1bTiles.SupV1', '', 'set_option Elab.async false', 'set_option maxHeartbeats 0', '', head, '', 'namespace ' + module, '', OPEN, '']
    for k, ((a, b, d, e), (n, radii, weights, remark)) in enumerate(zip(boxes, tiles)):
        out += ['/-- box [%s, %s] x [%s, %s] (%s) -/' % (fraction(a), fraction(b), fraction(d), fraction(e), remark),
                'noncomputable def t%d : TileCert := %s' % (k, tile_text(((a + b) // 2, (b - a) // 2, (d + e) // 2, (e - d) // 2), n, radii, weights)), '',
                'theorem t%d_ok : checkTileB t%d = true := by decide +kernel' % (k, k), '']
    b = '(%d) (%d) (%d) (%d)' % box
    out += ['noncomputable def tree : SheetTree := ' + tree, '', 'theorem box_ok : tree.checkBox %s = true := by decide +kernel' % b, '',
            'theorem seamsF_ok : checkSeamsFuel tree %s = true := by decide +kernel' % b, '', 'theorem allB_ok : AllB tree := ' + proof, '', 'end ' + module, '']
    return '\n'.join(out)
