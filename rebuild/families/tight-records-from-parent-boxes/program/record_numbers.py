"""numbers_of_records: the numbers of a tight record out of the box of its parent and its own box.

A record stands over a small box of two parameters (s, d); rho2 = s - d and rho3 = s + d are two mass ratios.  Its numbers, whole multiples of 2^-80:
  P    the solution of the six equations over the box as a polynomial of degree 2 (6 complex unknowns, 6 monomials)
  Y    an approximate inverse of the derivative matrix in the middle of the box, Y1 its change with s and with d (real 12 x 12 matrices)
P is found by Newton steps in whole numbers.  Y and Y1 were made in double precision with numpy; here every step is written out (small_matrices.py), so the last digits are the same without numpy
and on every processor.  SKY = True: the way of numpy's matrix library on processors with AVX-512, where these records were made."""
import equations
import small_matrices as sm

F = 256                      # places behind the point in the fixed-point numbers
SC = 1 << 80
ONE = 1 << F


class Z:
    """a complex number in fixed point"""
    __slots__ = ('r', 'i')

    def __init__(s, r, i=0): s.r, s.i = r, i
    def __add__(a, b): return Z(a.r + b.r, a.i + b.i) if type(b) is Z else Z(a.r + (b << F), a.i)
    __radd__ = __add__
    def __neg__(a): return Z(-a.r, -a.i)
    def __sub__(a, b): return Z(a.r - b.r, a.i - b.i) if type(b) is Z else Z(a.r - (b << F), a.i)
    def __rsub__(a, b): return Z((b << F) - a.r, -a.i)
    def __mul__(a, b): return Z((a.r * b.r - a.i * b.i) >> F, (a.r * b.i + a.i * b.r) >> F) if type(b) is Z else Z(a.r * b, a.i * b)
    __rmul__ = __mul__

    def __pow__(a, n):
        r = a
        for _ in range(n - 1): r = r * a
        return r

    def over(a, b): n = b.r * b.r + b.i * b.i; return Z(((a.r * b.r + a.i * b.i) << F) // n, ((a.i * b.r - a.r * b.i) << F) // n)
    def double(a): return complex(a.r / ONE, a.i / ONE)


PAIRS = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (0, 2, 2), (2, 0, 2), (0, 3, 3), (3, 0, 3), (1, 1, 3), (0, 4, 4), (4, 0, 4), (1, 2, 4), (2, 1, 4), (0, 5, 5), (5, 0, 5), (2, 2, 5)]


class S:
    """a polynomial of degree 2 in two letters, monomials 1, s, d, s^2, s d, d^2, with fixed-point coefficients"""
    __slots__ = ('r', 'i')

    def __init__(s, r, i): s.r, s.i = r, i
    def __add__(a, b): return S([x + y for x, y in zip(a.r, b.r)], [x + y for x, y in zip(a.i, b.i)]) if type(b) is S else S([a.r[0] + (b << F)] + a.r[1:], a.i)
    __radd__ = __add__
    def __neg__(a): return S([-x for x in a.r], [-x for x in a.i])
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b

    def __mul__(a, b):
        if type(b) is not S: return S([x * b for x in a.r], [x * b for x in a.i])
        u, v, x, y = a.r, a.i, b.r, b.i; r, i = [0] * 6, [0] * 6
        for p, q, k in PAIRS: r[k] += u[p] * x[q] - v[p] * y[q]; i[k] += u[p] * y[q] + v[p] * x[q]
        return S([t >> F for t in r], [t >> F for t in i])
    __rmul__ = __mul__
    __pow__ = Z.__pow__


def inverse(M):
    """inverse of a small matrix of fixed-point numbers, with exchange of rows"""
    n = len(M); A = [list(r) + [Z(ONE if i == j else 0) for j in range(n)] for i, r in enumerate(M)]
    A = [[v if type(v) is Z else Z(v << F) for v in r] for r in A]
    for j in range(n):
        p = max(range(j, n), key=lambda t: A[t][j].r ** 2 + A[t][j].i ** 2); A[j], A[p] = A[p], A[j]; q = Z(ONE).over(A[j][j]); A[j] = [v * q if k > j else v for k, v in enumerate(A[j])]
        for t in range(n):
            if t != j:
                f = A[t][j]
                if f.r or f.i: A[t] = [v if k <= j else v - f * w for k, (v, w) in enumerate(zip(A[t], A[j]))]
    return [r[n:] for r in A]


def times(M, v): return [sum((a * b for a, b in zip(r, v)), Z(0)) for r in M]


class Chart:
    def __init__(s, name): s.equations, s.by_unknowns, s.by_parameters = (getattr(equations, name + e) for e in ('_equations', '_by_unknowns', '_by_parameters'))


CHARTS = {True: Chart('huge'), False: Chart('plain')}      # huge: the unknown w = 1 / e in place of e


def root(ch, x, s, d):
    """the solution near x for the parameters s, d, and the inverse of the derivative matrix there"""
    for _ in range(30):
        J = inverse(ch.by_unknowns(s - d, s + d, *x)); e = times(J, ch.equations(s - d, s + d, *x)); x = [a - b for a, b in zip(x, e)]
        if max(max(abs(v.r), abs(v.i)) for v in e) < 1 << (F // 2 - 8): break
    else: raise ValueError('no solution found')
    J = inverse(ch.by_unknowns(s - d, s + d, *x)); return [a - b for a, b in zip(x, times(J, ch.equations(s - d, s + d, *x)))], J


def polynomial(ch, x, J, s, d):
    """the solution as a polynomial of degree 2 in the distances of s and d from the middle"""
    X = [S([v.r] + [0] * 5, [v.i] + [0] * 5) for v in x]; z = [0] * 6; r2, r3 = S([(s - d).r, ONE, -ONE, 0, 0, 0], z), S([(s + d).r, ONE, ONE, 0, 0, 0], z)
    for _ in range(2):
        E = [v if type(v) is S else S([v << F] + [0] * 5, z) for v in ch.equations(r2, r3, *X)]
        for j in range(6): X[j] = X[j] - S([sum(J[j][k].r * E[k].r[m] - J[j][k].i * E[k].i[m] for k in range(6)) >> F for m in range(6)], [sum(J[j][k].r * E[k].i[m] + J[j][k].i * E[k].r[m] for k in range(6)) >> F for m in range(6)])
    return X


def nearest(v, places): h = 1 << (places - 1); return (v + h) >> places if v & ((h << 1) - 1) != h else ((v >> places) + 1) >> 1 << 1


def double_part(ch, x, s, d, SKY, ks=None):
    """Y and Y1 in double precision, in the order of the operations of the old program"""
    neg = lambda M: [[(-a, -b) for a, b in r] for r in M]; pair = lambda v: (v.real, v.imag); D = lambda v: v.double() if type(v) is Z else complex(v)
    J_, P_ = ch.by_unknowns, ch.by_parameters
    if ks: J_, P_ = (lambda *a, f=f: [[v * 2.0 ** -k if type(v) is not Z else Z(v.r >> k, v.i >> k) for v in r] for r, k in zip(f(*a), ks)] for f in (J_, P_))
    J0 = [[pair(D(v)) for v in r] for r in J_(s - d, s + d, *x)]; Q = [[D(v) for v in r] for r in P_(s - d, s + d, *x)]; P0 = [[pair(a + b), pair(-a + b)] for a, b in Q]
    Y0 = sm.inverse(J0, SKY); N = neg(Y0); dx = sm.product(N, P0, SKY); xf = [v.double() for v in x]; sc, dc = s.r / ONE, d.r / ONE; hh = 1e-6 * sc; Y1 = []
    for t in range(2):
        a, b = (hh, 0.0) if t == 0 else (0.0, hh); q = []
        for g in (1, -1): u, v = sc + g * a, dc + g * b; q.append(J_(u - v, u + v, *[xf[j] + complex(g * dx[j][t][0] * hh, g * dx[j][t][1] * hh) for j in range(6)]))
        f = 1.0 / (2 * hh); M = [[((complex(a) - complex(b)).real * f, (complex(a) - complex(b)).imag * f) for a, b in zip(r, w)] for r, w in zip(*q)]; Y1.append(sm.product(sm.product(N, M, SKY), Y0, SKY))
    real = lambda M: [[int(round(a * SC)) for a, _ in r] + [int(round(-b * SC)) for _, b in r] for r in M] + [[int(round(b * SC)) for _, b in r] + [int(round(a * SC)) for a, _ in r] for r in M]
    return real(Y0), [real(M) for M in Y1]


def parent(p, ks=None):
    """what all records of a parent need: the solution over its box; ks: the rows of the equations are scaled by 2^-ks for Y and Y1"""
    ch = CHARTS[bool(p['huge'])]; s, d = (Z(v << (F - 80)) for v in p['pc']); x, J = root(ch, [Z(a << (F - 80), b << (F - 80)) for a, b in zip(p['cR'], p['cI'])], s, d); return ch, s, d, polynomial(ch, x, J, s, d), ks


def record(q, pc, SKY=True):
    """P (12 rows of 6), Y (12 x 12), Y1 (2 x 12 x 12) of the record with the middle pc under the parent q = parent(p)"""
    ch, s0, d0, X, ks = q; s, d = (Z(v << (F - 80)) for v in pc); a, b = (s - s0).r, (d - d0).r; m = [ONE, a, b, a * a >> F, a * b >> F, b * b >> F]
    x, J = root(ch, [Z(sum(u * v for u, v in zip(w.r, m)) >> F, sum(u * v for u, v in zip(w.i, m)) >> F) for w in X], s, d); W = polynomial(ch, x, J, s, d)
    return ([[nearest(v, F - 80) for v in w.r] for w in W] + [[nearest(v, F - 80) for v in w.i] for w in W],) + double_part(ch, x, s, d, SKY, ks)
