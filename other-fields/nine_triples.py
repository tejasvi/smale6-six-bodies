#!/usr/bin/env python3
"""The last step of the proposition on the types T(a,b;c), computed again.

Use:  python3 nine_triples.py        (Python 3.8 or later, nothing else; a few seconds)

The masses are 1, 1, 1, 4, 4, 4 mu with (mu - 1)(mu^3 - 11 mu^2 - 5 mu - 1) = 0. Put t = 4 mu, so t = 4 or
t^3 = 44 t^2 + 80 t + 64. Let the end have the type T(4,5;1). The cluster consists of the common body 1 (mass 1)
and the bodies 2, 3, 6 (masses 1, 1, t). x_k and y_k are the leading coefficients of the two coordinates of
body k relative to body 1, with x_2 = 1, and d_kl those of the inverse distances:

    x_2 + x_3 + t x_6 = 0,     (x_k - x_l)(y_k - y_l) d_kl^2 = 1,     x_k y_k d_k1^2 = 1,
    lam x_2 = d_23^3 (x_2 - x_3) + t d_26^3 (x_2 - x_6) + d_21^3 x_2,
    lam x_3 = d_23^3 (x_3 - x_2) + t d_36^3 (x_3 - x_6) + d_31^3 x_3,
    d_21^3 x_2 + d_31^3 x_3 + t d_61^3 x_6 = 0,
    and the same for y; only the difference of the equations of y_2 and y_3 is used.

The bodies 4 and 5 are far away in the color of y, at -y and y. So -x_k y d_4k^2 = 1 = x_k y d_5k^2, and their
torque is

    x_2 (d_42^3 - d_52^3) + x_3 (d_43^3 - d_53^3) + t x_6 (d_46^3 - d_56^3) = 0.

Without the square roots this says that one of four polynomials of degree 4 in x = x_3 is zero (QUARTICS). The
claim is that all these equations have no common solution in complex numbers. SYSTEM_nine_triples.txt has the
statement that is proved in Lean, with the four polynomials in the place of the torque; there the bodies
2, 3, 6, 1 have the numbers 1, 2, 3, 5. This program takes the two primes from the Lean files and computes
everything else from the equations above.

ELIMINATION. By a change of scale d_21 = 1. Put u = d_31, v = d_61, W = (1 + x) v^2. Then y_2 = 1,
y_3 = 1/(x u^2), y_6 = -t/W and W^3 = (1 + x)(1 + x u^3)^2. The two equations with lam and the one for y_2 - y_3
are linear in lam and in the cubes c_kl = d_kl^3. They give

    D (c_23 - c_26) = E,    D (c_23 - c_36) = F                                          (functions D, E, F),

and M^3 c_kl^2 = N^3 with known N and M (functions NM23, NM26, NM36). Without the square roots these are two
equations H1 = 0 and H2 = 0 for u and W. Their norms over W are two polynomials R1(u) and R2(u). Nothing is
divided by an unknown on this way, so every solution has R1(u) = R2(u) = 0. So the two special cases of the
paper, u^3 = 1 and t^6 x^4 = (1 + x)^4 (x^2 + 1)^2 or (1 + x)^4 (x^2 - 1)^2, need no treatment of their own
here.

WHY A PRIME IS ENOUGH. t and x are roots of monic polynomials with integer coefficients, and x is a unit,
because the quartics have the constant term 1. For each of the two equations for t and each quartic all pairs
(t, x) are conjugate, since the polynomial of degree 4 or 12 for x is irreducible; the program shows that modulo
some small prime. So it is enough to exclude a solution for one pair, modulo a prime p for which it becomes a
pair of numbers modulo p. A solution u becomes a number of a field of characteristic p, or it becomes infinite.
The second case is u = 0 after an exchange of the bodies 2 and 3, which have the same mass; this turns x and u
into 1/x and 1/u. So there is no solution if R1 and R2 have no common root modulo p, and if R1 and R2 for the
pair (t, 1/x) are not both zero at u = 0.

THE FIRST QUARTIC. For it R1 and R2 do have a common root u0, with x u0^2 = 1 and W = -t. (By the quartic the
equation W^3 = (1 + x)(1 + x u0^3)^2 holds there.) There y_2 = y_3 = y_6, which the equations forbid. M23, M26,
M36 and D vanish at this place. H1 and H2 have the form (a + b - c)^2 - 4 a b, where a, b, c vanish to the
orders 6, 5, 5, so H1 and H2 vanish to the order 10. Hence (u - u0)^10 divides R1 and R2, and the program
divides it off.
"""
import sys

QUARTICS = [lambda T, x: (x * x + (2 + T) * x + 1) ** 2 - 4 * x * (1 + x) ** 2,      # T = t^3
            lambda T, x: (x * x - T * x - 1) ** 2 + 4 * x * (1 + x) ** 2,
            lambda T, x: (x * x + (2 - T) * x + 1) ** 2 - 4 * x * (1 + x) ** 2,
            lambda T, x: (x * x + T * x - 1) ** 2 + 4 * x * (1 + x) ** 2]


def must(condition, text):
    if not condition:
        sys.exit('FAILED: ' + text)


class Poly:
    """a polynomial over the field with p elements; the constant coefficient comes first"""
    p = 0
    __slots__ = ('c',)

    def __init__(self, c):
        c = [a % Poly.p for a in c]
        while c and c[-1] == 0:
            c.pop()
        self.c = c

    def deg(self):
        return len(self.c) - 1

    def __add__(self, o):
        a, b = self.c, (o if isinstance(o, Poly) else Poly([o])).c
        if len(a) < len(b):
            a, b = b, a
        return Poly([s + t for s, t in zip(a, b)] + a[len(b):])

    def __neg__(self):
        return Poly([-a for a in self.c])

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly([o])
        r = [0] * max(len(self.c) + len(o.c) - 1, 0)
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                r[i + j] += a * b
        return Poly(r)

    __radd__ = __add__
    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly([1])
        for _ in range(n):
            r = r * self
        return r

    def __divmod__(self, o):
        a, b, p = self.c[:], o.c, Poly.p
        inverse, q = pow(b[-1], -1, p), [0] * max(len(a) - len(b) + 1, 0)
        for i in range(len(a) - len(b), -1, -1):
            q[i] = f = a[i + len(b) - 1] * inverse % p
            for j, bj in enumerate(b):
                a[i + j] = (a[i + j] - f * bj) % p
        return Poly(q), Poly(a)

    def __call__(self, z):
        r = 0
        for a in reversed(self.c):
            r = (r * z + a) % Poly.p
        return r


def gcd(a, b):
    while b.c:
        a, b = b, divmod(a, b)[1]
    return a


class Cubic:
    """a + b W + c W^2 with W^3 = w; w, a, b, c are polynomials in u or numbers"""
    __slots__ = ('w', 'v')

    def __init__(self, w, a, b=0, c=0):
        self.w, self.v = w, (a, b, c)

    def lift(self, o):
        return o if isinstance(o, Cubic) else Cubic(self.w, o)

    def __add__(self, o):
        return Cubic(self.w, *(a + b for a, b in zip(self.v, self.lift(o).v)))

    def __neg__(self):
        return Cubic(self.w, *(-a for a in self.v))

    def __sub__(self, o):
        return self + (-self.lift(o))

    def __mul__(self, o):
        (a, b, c), (d, e, f), w = self.v, self.lift(o).v, self.w
        return Cubic(w, a * d + w * (b * f + c * e), a * e + b * d + w * (c * f), a * f + b * e + c * d)

    __radd__ = __add__
    __rmul__ = __mul__

    def __pow__(self, n):
        r = Cubic(self.w, 1)
        for _ in range(n):
            r = r * self
        return r

    def norm(self):
        (a, b, c), w = self.v, self.w
        return a * a * a + w * (b * b * b) + w * w * (c * c * c) - 3 * (w * (a * b * c))


# ---- the elimination; u and W are numbers modulo p, or the variable u and the root W of the cubic equation over it
def D(t, x, u, W):
    return (W * (u * u * x - 1) * ((t + 1 + x) * (t * x + 1 + x)) + W * (t * x * (t + 1 + x))
            - W * (u * u) * (t * x * (t * x + 1 + x)) + (u * u) * (t * t * x * (x * x - 1)))


def E(t, x, u, W):
    return (u * u * u - 1) * (W * (1 + x) - (u * u) * (t * t * x * x))


def F(t, x, u, W):
    return (u * u * u - 1) * (u * u) * (x * x) * (W * (1 + x) - t * t)


def NM23(t, x, u, W):
    return u * u * x, (u * u * x - 1) * (1 - x)


def NM26(t, x, u, W):
    return W * t, (W + t) * (t + 1 + x)


def NM36(t, x, u, W):
    return W * (u * u) * (t * x), (W + (u * u) * (t * x)) * (t * x + 1 + x)


def without_roots(d, e, nm, nm1):
    """d (c - c1) = e,  c^2 = n^3/m^3,  c1^2 = n1^3/m1^3:  the equation that is left without c and c1"""
    (n, m), (n1, m1) = nm, nm1
    a, b, c = m ** 3 * m1 ** 3 * e ** 2, m1 ** 3 * n ** 3 * d ** 2, m ** 3 * n1 ** 3 * d ** 2
    return (a + b - c) ** 2 - 4 * (a * b)


def two_polynomials(t, x):
    u = Poly([0, 1])
    w = (1 + x) * (u ** 3 * x + 1) ** 2
    U, W = Cubic(w, u), Cubic(w, 0, 1)
    d, nm = D(t, x, U, W), NM23(t, x, U, W)
    return [without_roots(d, e(t, x, U, W), nm, nm1(t, x, U, W)).norm() for e, nm1 in ((E, NM26), (F, NM36))]


# ---- tests of the elimination: ALL solutions of the equations themselves modulo a small prime, for every t and every x
def test_cluster(p):
    Poly.p = p
    roots = {}
    for d in range(1, p):
        roots.setdefault(d * d % p, []).append(d)
    inverse = [0] + [pow(a, -1, p) for a in range(1, p)]
    found = lost = 0
    for t in range(1, p):
        for x3 in range(2, p - 1):
            x6, R = -(1 + x3) * inverse[t] % p, None
            for d31 in range(1, p):
                for d61 in range(1, p):
                    if (1 + x3 * d31 ** 3 + t * x6 * d61 ** 3) % p:
                        continue
                    y3, y6 = inverse[x3 * d31 * d31 % p], inverse[x6 * d61 * d61 % p]
                    for d23 in roots.get(inverse[(1 - x3) * (1 - y3) % p], []):
                        for d26 in roots.get(inverse[(1 - x6) * (1 - y6) % p], []):
                            for d36 in roots.get(inverse[(x3 - x6) * (y3 - y6) % p], []):
                                a, b, c, e, f = d23 ** 3, d26 ** 3, d36 ** 3, d31 ** 3, 1
                                lam = a * (1 - x3) + t * b * (1 - x6) + f
                                second = a * (x3 - 1) + t * c * (x3 - x6) + e * x3 - lam * x3
                                third = ((a * (1 - y3) + t * b * (1 - y6) + f)
                                         - (a * (y3 - 1) + t * c * (y3 - y6) + e * y3) - lam * (1 - y3))
                                if second % p == 0 == third % p:
                                    R = R or two_polynomials(t, x3) + two_polynomials(t, inverse[x3])
                                    found += 1
                                    lost += any((R[0](d31), R[1](d31), R[2](inverse[d31]), R[3](inverse[d31])))
    return found, lost


def test_torque(p):
    found = lost = 0
    for t in range(1, p):
        for x3 in range(1, p - 1):
            X = [(1, 1), (x3, x3), (-(1 + x3) * pow(t, -1, p) % p, -(1 + x3) % p)]          # x_k, and x_k times the mass
            for y in range(1, p):
                sums = [0]
                for xk, mx in X:
                    d4 = [d for d in range(1, p) if (xk * y * d * d + 1) % p == 0]
                    d5 = [d for d in range(1, p) if (xk * y * d * d - 1) % p == 0]
                    sums = [s + mx * (d ** 3 - e ** 3) for s in sums for d in d4 for e in d5]
                zero = sum(s % p == 0 for s in sums)
                found += zero
                lost += zero if all(Q(t ** 3, x3) % p for Q in QUARTICS) else 0
    return found, lost


# ---- the pairs (t, x) are conjugate
def irreducible(f, q):
    """Rabin's test: is f irreducible modulo q?"""
    Poly.p, n, X = q, f.deg(), Poly([0, 1])

    def frobenius(k):                                       # X^(q^k) modulo f
        r = X
        for _ in range(k):
            s, b, e = Poly([1]), r, q
            while e:
                s, b, e = divmod(s * b, f)[1] if e & 1 else s, divmod(b * b, f)[1], e >> 1
            r = s
        return r
    return (not divmod(frobenius(n) - X, f)[1].c
            and all(gcd(f, frobenius(n // r) - X).deg() == 0 for r in (2, 3) if n % r == 0))


def test_irreducible():
    Poly.p = 5                                              # X^4 - 2 and X^4 - 3 are irreducible modulo 5
    X = Poly([0, 1])                                        # X^3 - 2, ..., X^3 - 5 are irreducible modulo 7
    a, b, c = X ** 4 - 2, X ** 4 - 3, (X + 1) ** 4 - 2
    right = irreducible(a, 5) and not irreducible((X * X + 2) * (X * X + 3), 5) and not irreducible(a * b * c, 5)
    Poly.p = 7
    return right and not irreducible((X ** 3 - 2) * (X ** 3 - 3) * (X ** 3 - 4) * (X ** 3 - 5), 7)


def polynomial_of_x(quartic, cubic, q):
    """modulo q: the monic polynomial whose roots are the numbers x: the quartic for t = 4, else its norm from the field of t"""
    Poly.p, X = q, Poly([0, 1])
    if not cubic:
        return quartic(64, X)
    c, half = quartic(0, X), pow(2, -1, q)
    a, b = (quartic(1, X) + quartic(-1, X)) * half - c, (quartic(1, X) - quartic(-1, X)) * half      # = a T^2 + b T + c

    def times_t(g):                                         # g = (g0, g1, g2) stands for g0 + g1 t + g2 t^2
        return g[2] * 64, g[0] + g[2] * 80, g[1] + g[2] * 44
    g = (a, Poly([0]), Poly([0]))
    for s in (b, c):
        g = times_t(times_t(times_t(g)))
        g = (g[0] + s, g[1], g[2])
    (a, b, c), (d, e, f), (g, h, i) = g, times_t(g), times_t(times_t(g))
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def no_solution(p, t, x, first):
    """no common root modulo p for one pair (t, x)"""
    Poly.p = p
    R1, R2 = two_polynomials(t, x)
    text = f'degrees {R1.deg()} and {R2.deg()}'
    if first:
        u0 = -(x * x + (2 + t ** 3) * x + 1) * pow(2 * x * (x + 1), -1, p) % p
        must((x * u0 * u0 - 1) % p == 0 and gcd(R1, R2).deg() == 10, 'the common root is not as described')
        for _ in range(10):
            (R1, a), (R2, b) = divmod(R1, Poly([-u0, 1])), divmod(R2, Poly([-u0, 1]))
            must(not a.c and not b.c, '(u - u0)^10 does not divide')
        text += ', then divided by (u - u0)^10'
    must(gcd(R1, R2).deg() == 0, 'there is a common root')
    must(any(R(0) for R in two_polynomials(t, pow(x, -1, p))), 'u can become infinite')
    return text


def main():
    found, lost = test_torque(17)
    print(f'test of the four quartics: solutions of the torque relation modulo 17: {found}; '
          f'without a quartic that is zero: {lost}')
    must(found and not lost, 'the quartics')
    found, lost = test_cluster(31)
    print(f'test of the elimination: solutions of the equations of the cluster modulo 31, for all t and x: {found}; '
          f'where R1 or R2 is not zero, for (x, u) or for (1/x, 1/u): {lost}')
    must(found and not lost, 'the elimination')
    must(test_irreducible(), 'the test for irreducible polynomials')
    primes = [q for q in range(5, 9000) if all(q % r for r in range(2, int(q ** 0.5) + 1))]
    for name, cubic, p, t in (('t = 4', False, 8089, 4), ('t^3 = 44 t^2 + 80 t + 64', True, 3967, 3061)):
        must(p in primes and (t ** 3 - 44 * t * t - 80 * t - 64 if cubic else t - 4) % p == 0, 'the prime')
        for i, quartic in enumerate(QUARTICS):
            x = next((x for x in range(p) if quartic(t ** 3, x) % p == 0), 0)
            f = polynomial_of_x(quartic, cubic, p)
            must(x and f.deg() == (12 if cubic else 4) and f(x) == 0, 'the pair modulo the prime')
            q = next((q for q in primes if irreducible(polynomial_of_x(quartic, cubic, q), q)), 0)
            must(q, 'no prime shows that the pairs are conjugate')
            print(f'{name}, quartic {i + 1}: the pairs (t, x) are conjugate (modulo {q}); '
                  f'modulo {p} with t = {t}, x = {x}: no solution ({no_solution(p, t, x, i == 0)})')
    print('NO SOLUTION for t = 4 and for t^3 = 44 t^2 + 80 t + 64')


if __name__ == '__main__':
    main()
