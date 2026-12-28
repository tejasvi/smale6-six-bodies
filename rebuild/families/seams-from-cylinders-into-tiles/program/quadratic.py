"""Quadratic polynomials in four variables with complex coefficients in double precision."""
import numpy as np
EXP4 = [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (2, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 2, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 2, 0), (0, 0, 1, 1), (0, 0, 0, 2)]
MAP4 = {e: i for i, e in enumerate(EXP4)}
PROD4 = [[] for _ in range(15)]
for i in range(15):
    for j in range(15):
        s = tuple((EXP4[i][k] + EXP4[j][k] for k in range(4)))
        if sum(s) <= 2:
            PROD4[MAP4[s]].append((i, j))


class Quad4:
    __slots__ = ('c', 'e')

    def __init__(self, c, e=0.0):
        self.c = np.asarray(c, dtype=np.complex128)
        self.e = float(e)

    @staticmethod
    def const(z):
        c = np.zeros(15, dtype=np.complex128)
        c[0] = z
        return Quad4(c, 0.0)

    @staticmethod
    def var(idx, mid, hw):
        c = np.zeros(15, dtype=np.complex128)
        c[0] = mid
        c[idx] = hw
        return Quad4(c, 0.0)

    @staticmethod
    def cvar(mid, hr, hi):
        c = np.zeros(15, dtype=np.complex128)
        c[0] = mid
        c[3] = hr
        c[4] = 1j * hi
        return Quad4(c, 0.0)

    def __add__(self, o):
        if not isinstance(o, Quad4):
            o = Quad4.const(o)
        return Quad4(self.c + o.c, self.e + o.e)

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        if not isinstance(o, Quad4):
            o = Quad4.const(o)
        return Quad4(self.c - o.c, self.e + o.e)

    def __rsub__(self, o):
        return Quad4.const(o) - self

    def __neg__(self):
        return Quad4(-self.c, self.e)

    def conj(self):
        return Quad4(np.conj(self.c), self.e)

    def __mul__(self, o):
        if not isinstance(o, Quad4):
            z = complex(o)
            return Quad4(self.c * z, self.e * abs(z))
        c = np.zeros(15, dtype=np.complex128)
        for k, terms in enumerate(PROD4):
            acc = 0j
            for i, j in terms:
                acc += self.c[i] * o.c[j]
            c[k] = acc
        p0 = float(abs(self.c[0]))
        p1 = float(np.sum(np.abs(self.c[1:5])))
        p2 = float(np.sum(np.abs(self.c[5:])))
        q0 = float(abs(o.c[0]))
        q1 = float(np.sum(np.abs(o.c[1:5])))
        q2 = float(np.sum(np.abs(o.c[5:])))
        hi = p1 * q2 + p2 * q1 + p2 * q2
        err = self.e * (q0 + q1 + q2) + o.e * (p0 + p1 + p2) + self.e * o.e
        return Quad4(c, hi + err)

    def __rmul__(self, o):
        return self * o

    def __pow__(self, n):
        if n == 2:
            return self * self
        if n == 3:
            return self * self * self
        raise ValueError(n)

    def __truediv__(self, o):
        assert not isinstance(o, Quad4)
        return self * (1.0 / o)

    def abs_ub(self):
        return float(np.sum(np.abs(self.c))) + self.e

    def enc_re(self):
        r = float(np.sum(np.abs(self.c[1:].real))) + self.e
        return (self.c[0].real - r, self.c[0].real + r)

    def enc_im(self):
        r = float(np.sum(np.abs(self.c[1:].imag))) + self.e
        return (self.c[0].imag - r, self.c[0].imag + r)

    def non_zero(self):
        r = self.enc_re()
        im = self.enc_im()
        return r[0] > 0 or r[1] < 0 or im[0] > 0 or (im[1] < 0)
