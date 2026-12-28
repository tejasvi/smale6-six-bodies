"""The arithmetic of the start values: complex numbers as pairs of whole numbers in units of 2^-40, every product rounded down.

A leaf or a branch of a tree starts from an approximate cube root of a number Q3 that belongs to the chart.  Q3 at the middle of a box is computed by a
short program (data/programs.json) in the same steps, with the same roundings, as the test that Lean's kernel evaluates does it for the constant part of
its polynomials.  So every start value is a function of the box alone.  Nothing here depends on the machine: only whole numbers are used."""
import math

ONE = 1 << 40
W3 = (-(1 << 39), 952205001410)                 # third root of unity, i sqrt(3) / 2 rounded


def mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) >> 40, (a[0] * b[1] + a[1] * b[0]) >> 40)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def inverse(a):
    n = a[0] * a[0] + a[1] * a[1]
    y = ((a[0] << 80) // n, ((-a[1]) << 80) // n)
    u = sub(mul(y, a), (ONE, 0))
    return mul(y, add(sub((ONE, 0), u), mul(u, u)))


def two_steps(z, y, f):
    """two Newton steps z - y f(z) with a fixed inverse y"""
    z = sub(z, mul(y, f(z)))
    return sub(z, mul(y, f(z)))


def square_root(a):
    r = math.isqrt(abs(a[0]) << 40)
    return two_steps((r, 0), ((1 << 80) // (2 * r), 0), lambda z: sub(mul(z, mul(z, (ONE, 0))), a))


def cube_root(q, z, y):
    """root of z^3 = q from the start value z, y about 1 / (3 z^2)"""
    return two_steps(z, y, lambda z: sub(mul(z, mul(z, mul(z, (ONE, 0)))), q))


def real_cube_root(a):
    n = abs(a[0]) << 80
    r = 1 << ((n.bit_length() + 2) // 3)
    while True:                                    # whole cube root of n, from above
        t = (2 * r + n // (r * r)) // 3
        if t >= r:
            break
        r = t
    return cube_root(a, (r, 0), ((1 << 120) // (3 * r * r), 0))


def run(program, var0, var1, point, known=None):
    """values of all steps of a program; with point = None only the steps that do not need the point"""
    v = [None] * len(program) if known is None else known[:]
    for i, (op, a) in enumerate(program):
        if v[i] is not None:
            continue
        x = [v[j] for j in a]
        if op == 'varP':
            v[i] = point
        elif None in x:
            continue
        elif op == 'one':
            v[i] = (ONE, 0)
        elif op == 'var0':
            v[i] = (var0, 0)
        elif op == 'var1':
            v[i] = (var1, 0)
        elif op == 'inW':                          # a ball around 0
            v[i] = (0, 0)
        elif op == 'mul':
            v[i] = mul(x[0], x[1])
        elif op == 'sq':
            v[i] = mul(x[0], x[0])
        elif op == 'add':
            v[i] = add(x[0], x[1])
        elif op == 'sub':
            v[i] = sub(x[0], x[1])
        elif op == 'neg':
            v[i] = (-x[0][0], -x[0][1])
        elif op == 'mulI':
            v[i] = (-x[0][1], x[0][0])
        elif op[:5] == 'scale':
            k = int(op[5:])
            v[i] = (k * x[0][0], k * x[0][1])
        elif op == 'pow3':
            v[i] = mul(mul(x[0], x[0]), x[0])
        elif op == 'pow5':
            s = mul(x[0], x[0])
            v[i] = mul(mul(s, s), x[0])
        elif op == 'inv':
            v[i] = inverse(x[0])
        elif op == 'sqrtR':
            v[i] = square_root(x[0])
        elif op == 'cbrtR':
            v[i] = real_cube_root(x[0])
        else:
            raise ValueError(op)
    return v


def principal_root(q):
    """principal cube root of q and 1 / (3 root^2), both to the nearest unit"""
    b = 90
    f = 1 << b
    r = math.hypot(q[0], q[1]) / ONE
    t = math.atan2(q[1], q[0]) / 3
    r = r ** (1.0 / 3.0)
    z = (int(r * math.cos(t) * f), int(r * math.sin(t) * f))        # doubles only as a start; three steps at 90 bits follow
    c = (q[0] << (b - 40), q[1] << (b - 40))

    def m(x, y):
        return ((x[0] * y[0] - x[1] * y[1]) >> b, (x[0] * y[1] + x[1] * y[0]) >> b)
    for _ in range(3):
        s = m(z, z)
        d = sub(m(s, z), c)
        e = (3 * s[0], 3 * s[1])
        n = e[0] * e[0] + e[1] * e[1]
        z = (z[0] - (d[0] * e[0] + d[1] * e[1]) * f // n, z[1] - (d[1] * e[0] - d[0] * e[1]) * f // n)
    h = 1 << (b - 41)
    s = m(z, z)
    e = (3 * s[0], 3 * s[1])
    n = e[0] * e[0] + e[1] * e[1]
    k = 1 << (b + 41)
    return ((z[0] + h) >> (b - 40), (z[1] + h) >> (b - 40)), ((e[0] * k // n + 1) >> 1, (-e[1] * k // n + 1) >> 1)


def inverse_of_square(z):
    """1 / (3 z^2) in units of 2^-40 as the search computed it: seven steps in double precision, each with one rounding"""
    a, b = z[0] / ONE, z[1] / ONE
    x, y = 3.0 * a, 3.0 * b
    p = x * a
    q = y * b
    c = p - q
    p = x * b
    q = y * a
    d = p + q
    if abs(c) >= abs(d):
        r = d / c
        t = d * r
        e = c + t
        u, w = 1.0 / e, (-r) / e
    else:
        r = c / d
        t = c * r
        e = t + d
        u, w = r / e, -1.0 / e
    return round(u * ONE), round(w * ONE)


def rounded(n, d):
    return (2 * n + d) // (2 * d)


def inverse_expected(z):
    """1 / (3 z^2) as the code of a tree expects it (a difference is written only where the search had another value)"""
    n = z[0] * z[0] + z[1] * z[1]
    d = 3 * n * n
    return (0, 0) if d == 0 else (rounded((1 << 120) * (z[0] * z[0] - z[1] * z[1]), d), rounded((1 << 120) * (-2 * z[0] * z[1]), d))
