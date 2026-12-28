"""series.py: the polynomials of one certificate, predicted from its box and the constant terms of its centre.

A certificate encloses the solution of six equations in six complex unknowns over a box in three real parameters. Its centre are six polynomials of
degree 7 (as a rule) in the parameters, its preconditioner 6 x 6 polynomials of degree 5 (the inverse of the matrix of derivatives). They were found in double
precision by a fixed iteration that started from a zero in the middle of the box. This start was not kept, only the constant terms after the last
step, which differ from it in the last digits. So the iteration written out here gives nearly all coefficients exactly, and the table of the folder
holds the few small deviations. Whatever is predicted here, the table corrects it; Lean checks the result.

Every step is a single operation of double precision in a fixed order, so the prediction is the same on every computer. A polynomial is a pair of lists (real parts, imaginary parts); the equations are a list of instructions."""
import itertools


def inverse(m):
    """the inverse of a matrix of pairs (real part, imaginary part), by elimination with the largest pivot of each column"""
    n = len(m)
    a = [list(m[i]) + [(1.0 if i == j else 0.0, 0.0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: (abs(a[i][c][0]) + abs(a[i][c][1]), -i))
        a[c], a[p] = a[p], a[c]
        x, y = a[c][c]
        d = x * x + y * y
        x, y = x / d, -y / d
        a[c] = [(u * x - v * y, u * y + v * x) for u, v in a[c]]
        for i in range(n):
            if i != c:
                x, y = a[i][c]
                a[i] = [(u - (p * x - q * y), v - (p * y + q * x)) for (u, v), (p, q) in zip(a[i], a[c])]
    return [r[n:] for r in a]


class Basis:
    """the monomials in three variables up to a degree, in the order of the certificates, and the pairs that a product sums up for each of them"""

    def __init__(self, degree):
        self.monos = [a for d in range(degree + 1) for a in sorted(itertools.product(range(d + 1), repeat=3), reverse=True) if sum(a) == d]
        self.n = len(self.monos)
        self.index = {a: i for i, a in enumerate(self.monos)}
        self.unit = [self.index[tuple(int(s == t) for s in range(3))] for t in range(3)]
        self.pairs = [([], []) for _ in self.monos]
        for i, a in enumerate(self.monos):
            for j, b in enumerate(self.monos):
                if sum(a) + sum(b) <= degree:
                    p = self.pairs[self.index[tuple(x + y for x, y in zip(a, b))]]
                    p[0].append(i)
                    p[1].append(j)

    def const(self, v):
        r, i = [0.0] * self.n, [0.0] * self.n
        r[0], i[0] = v.real, v.imag
        return r, i

    def mul(self, a, b):
        ar, ai = a
        br, bi = b
        re, im = [], []
        for ii, jj in self.pairs:
            s = t = 0.0
            for i, j in zip(ii, jj):
                p, q, u, v = ar[i], ai[i], br[j], bi[j]
                s += p * u - q * v
                t += p * v + q * u
            re.append(s)
            im.append(t)
        return re, im


def add(a, b):
    return [x + y for x, y in zip(a[0], b[0])], [x + y for x, y in zip(a[1], b[1])]


def sub(a, b):
    return [x - y for x, y in zip(a[0], b[0])], [x - y for x, y in zip(a[1], b[1])]


def scale(a, k):
    p, q = k.real, k.imag
    return [x * p - y * q for x, y in zip(*a)], [x * q + y * p for x, y in zip(*a)]


def lead(k, a):
    """k times a, the constant first"""
    p, q = k
    return [p * x - q * y for x, y in zip(*a)], [p * y + q * x for x, y in zip(*a)]


def values(ins, env, B):
    """the registers of the instruction list; v: variable, c: constant, a s m: sum, difference, product, k: times a constant, d: constant over a power of two"""
    V = []
    for t in ins:
        o = t[0]
        if o == 'v':
            V.append(env[t[1]])
        elif o == 'c':
            V.append(B.const(complex(t[1], t[2])))
        elif o == 'd':
            V.append(B.const(complex(t[1] / 2.0 ** t[3], t[2] / 2.0 ** t[3])))
        elif o == 'a':
            V.append(add(V[t[1]], V[t[2]]))
        elif o == 's':
            V.append(sub(V[t[1]], V[t[2]]))
        elif o == 'm':
            V.append(B.mul(V[t[1]], V[t[2]]))
        elif o == 'k':
            V.append(scale(V[t[1]], complex(t[2], t[3])))
        else:
            raise ValueError(o)
    return V


def slopes(ins, V, B, n=6):
    """the derivatives of the registers in the unknowns, as dictionaries"""
    one, S = B.const(1 + 0j), []
    for r, t in enumerate(ins):
        o = t[0]
        if o == 'v':
            S.append({t[1] - 3: one} if 0 <= t[1] - 3 < n else {})
        elif o in 'cd':
            S.append({})
        elif o in 'as':
            d = dict(S[t[1]])
            for j, v in S[t[2]].items():
                d[j] = (add if o == 'a' else sub)(d[j], v) if j in d else v if o == 'a' else ([-x for x in v[0]], [-x for x in v[1]])
            S.append(d)
        elif o == 'k':
            S.append({j: scale(v, complex(t[2], t[3])) for j, v in S[t[1]].items()})
        else:
            a, b, sa, sb = V[t[1]], V[t[2]], S[t[1]], S[t[2]]
            d = {}
            for j in range(n):
                p = B.mul(a, sb[j]) if j in sb else None
                if j in sa:
                    q = B.mul(sa[j], b)
                    p = q if p is None else add(p, q)
                if p is not None:
                    d[j] = p
            S.append(d)
    return S


def parameters(B, centre, half):
    out = []
    for t in range(3):
        p = B.const(complex(centre[t], 0.0))
        p[0][B.unit[t]] = half[t]
        out.append(p)
    return out


BASES = {}


def basis(degree):
    if degree not in BASES:
        BASES[degree] = Basis(degree)
    return BASES[degree]


def pairs(ins, out, centre, x):
    """the matrix of derivatives at a point, rows of pairs"""
    B = basis(1)
    env = [B.const(complex(c, 0.0)) for c in centre] + [B.const(v) for v in x]
    V = values(ins, env, B)
    S = slopes(ins, V, B)
    return [[(S[o][j][0][0], S[o][j][1][0]) if j in S[o] else (0.0, 0.0) for j in range(6)] for o in out]


def centre_series(ins, out, centre, half, x, degree):
    """six polynomials; x: the constant terms"""
    B = basis(degree)
    P = parameters(B, centre, half)
    Y = inverse(pairs(ins, out, centre, x))
    X = [B.const(v) for v in x]
    for _ in range(degree + 3):
        V = values(ins, P + X, B)
        F = [V[o] for o in out]
        new = []
        for i in range(6):
            d = lead(Y[i][0], F[0])
            for j in range(1, 6):
                d = add(d, lead(Y[i][j], F[j]))
            new.append(sub(X[i], d))
        X = new
    return X


def inverse_series(ins, out, centre, half, X, degree, steps=5):
    """6 x 6 polynomials; X: the centre, of which only the terms up to this degree are used"""
    B = basis(degree)
    env = parameters(B, centre, half) + [(a[:B.n], b[:B.n]) for a, b in X]
    S = slopes(ins, values(ins, env, B), B)
    zero = B.const(0j)
    J = [[S[o].get(j, zero) for j in range(6)] for o in out]
    Y0 = inverse([[(J[i][j][0][0], J[i][j][1][0]) for j in range(6)] for i in range(6)])
    Y = [[B.const(complex(*v)) for v in r] for r in Y0]
    for _ in range(steps):
        Z = []
        for i in range(6):
            row = []
            for j in range(6):
                a = zero
                for k in range(6):
                    a = add(a, B.mul(J[i][k], Y[k][j]))
                row.append(sub(B.const(2 + 0j if i == j else 0j), a))
            Z.append(row)
        new = []
        for i in range(6):
            row = []
            for j in range(6):
                a = zero
                for k in range(6):
                    a = add(a, B.mul(Y[i][k], Z[k][j]))
                row.append(a)
            new.append(row)
        Y = new
    return Y
