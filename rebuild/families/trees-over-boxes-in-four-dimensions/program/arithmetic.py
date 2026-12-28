"""Exact arithmetic with quadratic polynomials in four variables, the twin of the checker's type CT2.

A quantity is a tuple of 15 complex coefficients and an error: value = c + sum g_i u_i + sum q_ij u_i u_j + (something of size at most r) for |u_i| <= 1.
Order of the coefficients: 1, u0, u1, u2, u3, u0^2, u0u1, u0u2, u0u3, u1^2, u1u2, u1u3, u2^2, u2u3, u3^2. A complex number is a pair of whole numbers at 2^-52.
u0, u1 belong to the box of (p, y), u2, u3 to the box of w. Products are rounded down and the rounding goes into the error, exactly as the Lean checker does it."""
B = 52; S = 1 << B
Z = (0, 0); ONE = ((S, 0),) + (Z,) * 14 + (0,); ZERO = (Z,) * 15 + (0,)
QUAD = [(i, j) for i in range(4) for j in range(i, 4)]                     # the pairs of the quadratic coefficients 5 .. 14
OFF = (6, 7, 8, 10, 11, 13); DIAG = (5, 9, 12, 14)


def _source(name, lin, slack):
    """program text of the product, written out term by term; lin = the variables that occur"""
    keep = [0] + [1 + i for i in lin] + [5 + k for k, (i, j) in enumerate(QUAD) if i in lin and j in lin]; L = ['def %s(a, b):' % name]
    for v in 'ab': L += ['    ' + ', '.join('(%s%d, %s%d)' % (v, k, v.upper(), k) for k in keep) + ' = ' + ', '.join('%s[%d]' % (v, k) for k in keep)]
    out = ['(0, 0)'] * 15
    for k in keep:
        if k == 0: T = [(0, 0)]
        elif k < 5: T = [(0, k), (k, 0)]
        else: i, j = QUAD[k - 5]; T = [(0, k), (k, 0), (1 + i, 1 + j)] + ([(1 + j, 1 + i)] if i != j else [])
        out[k] = '((%s) >> %d, (%s) >> %d)' % (' + '.join('a%d * b%d - A%d * B%d' % (x, y, x, y) for x, y in T), B, ' + '.join('a%d * B%d + A%d * b%d' % (x, y, x, y) for x, y in T), B)
    norm = lambda v, ks: ' + '.join('abs(%s%d) + abs(%s%d)' % (v, k, v.upper(), k) for k in ks)
    g, q = [k for k in keep if 0 < k < 5], [k for k in keep if k > 4]
    L += ['    ra, rb = a[15], b[15]; ga = %s; gb = %s; qa = %s + ra; qb = %s + rb' % (norm('a', g), norm('b', g), norm('a', q), norm('b', q)), '    t = (abs(a0) + abs(A0)) * rb + (abs(b0) + abs(B0)) * ra + ga * qb + gb * qa + qa * qb', '    return (%s, (t + %d >> %d) + %d)' % (', '.join(out), S - 1, B, slack)]
    return '\n'.join(L)


exec(_source('mul', (0, 1, 2, 3), 30)); exec(_source('mulw', (2, 3), 12))     # mulw: both factors depend on w only
def sqr(a): return mul(a, a)
def cube(a): return mul(mul(a, a), a)
def cubew(a): return mulw(mulw(a, a), a)
def add(a, b): return tuple([(x[0] + y[0], x[1] + y[1]) for x, y in zip(a[:15], b)]) + (a[15] + b[15],)
def sub(a, b): return tuple([(x[0] - y[0], x[1] - y[1]) for x, y in zip(a[:15], b)]) + (a[15] + b[15],)
def neg(a): return tuple([(-x[0], -x[1]) for x in a[:15]]) + (a[15],)
def plus1(a): return ((a[0][0] + S, a[0][1]),) + a[1:]
def minus1(a): return ((a[0][0] - S, a[0][1]),) + a[1:]
def scale(k, a): return tuple([(k * x[0], k * x[1]) for x in a[:15]]) + (abs(k) * a[15],)
def times_i(a): return tuple([(-x[1], x[0]) for x in a[:15]]) + (a[15],)
def real(a): return tuple([(x[0], 0) for x in a[:15]]) + (a[15],)
def imag(a): return tuple([(x[1], 0) for x in a[:15]]) + (a[15],)
def const(c): return (c,) + (Z,) * 14 + (0,)


def up(x, y):
    """upper bound of |x + i y| without a root"""
    x, y = abs(x), abs(y); return x + (5 * y + 11) // 12 if x >= y else y + (5 * x + 11) // 12


def low(x, y):
    x, y = abs(x), abs(y); return (12 * x + 5 * y) // 13 if x >= y else (12 * y + 5 * x) // 13


def _spread(a):
    """twice the middle value, and twice the distance to it"""
    x = 2 * a[0][0] + a[5][0] + a[9][0] + a[12][0] + a[14][0]; y = 2 * a[0][1] + a[5][1] + a[9][1] + a[12][1] + a[14][1]; d = 0
    for k in (1, 2, 3, 4, 6, 7, 8, 10, 11, 13): d += up(*a[k])
    r = 2 * (d + a[15])
    for k in DIAG: r += up(*a[k])
    return x, y, r


def abs_lo(a): x, y, r = _spread(a); c = low(x, y); return (c - r) // 2 if c > r else 0
def abs_hi(a): x, y, r = _spread(a); return (up(x, y) + r + 1) // 2


def _part(a, k, sign):
    """end of the range of the real (k = 0) or imaginary part (k = 1)"""
    t = a[15]
    for i in (1, 2, 3, 4) + OFF: t += abs(a[i][k])
    t *= sign
    for i in DIAG:
        q = a[i][k]
        if q * sign > 0: t += q
    return a[0][k] + t


def re_hi(a): return _part(a, 0, 1)
def re_lo(a): return _part(a, 0, -1)
def im_hi(a): return _part(a, 1, 1)
def im_lo(a): return _part(a, 1, -1)
def im_abs_lo(a): l, h = im_lo(a), im_hi(a); return l if l > 0 else -h if h < 0 else 0
def im_abs_hi(a): return max(abs(im_lo(a)), abs(im_hi(a)))


def interval(lo, hi, i):
    """the real interval [lo, hi] as a linear function of u_i"""
    out = [Z] * 15; out[0] = ((lo + hi) // 2, 0); out[1 + i] = ((hi - lo) // 2, 0); return tuple(out) + ((hi - lo) % 2,)


def rectangle(x0, x1, y0, y1):
    """the complex rectangle as a function of u2 and u3"""
    out = [Z] * 15; out[0] = ((x0 + x1) // 2, (y0 + y1) // 2); out[3] = ((x1 - x0) // 2, 0); out[4] = (0, (y1 - y0) // 2); return tuple(out) + ((x1 - x0) % 2 + (y1 - y0) % 2,)
