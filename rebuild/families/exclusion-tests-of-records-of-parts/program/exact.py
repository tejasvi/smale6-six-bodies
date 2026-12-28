"""The exact test that a tube holds exactly one solution: programs for the equations and their derivatives; the arithmetic is in exact.c.

A polynomial of degree d is the list of its coefficients (whole numbers, units of 2^-60) in the order monomials(d), a complex one a pair of such lists."""
import ctypes
import itertools

ONE = 1 << 60
OPS = dict(fv=0, pv=1, cst=2, add=3, sub=4, neg=5, mul=6, times=7)


def monomials(deg):
    return sorted((a for a in itertools.product(range(deg + 1), repeat=3) if sum(a) <= deg), key=lambda a: (sum(a), tuple(-x for x in a)))


def model(cen, rad=0):
    """coefficients, the sum of their sizes, and the radius, 16 bytes each"""
    v = list(cen[0]) + list(cen[1])
    return b''.join(x.to_bytes(16, 'little', signed=True) for x in v + [sum(map(abs, v)), rad])


def derivative(n, prog):
    """program for a program and its derivatives in the n unknowns; for each node of prog the place of its value and of its derivatives"""
    out, at = [('cst', ONE, 0), ('cst', 0, 0)], []

    def put(*t):
        out.append(t)
        return len(out) - 1

    def back(p):
        return len(out) - p

    for t in prog:
        op = t[0]
        if op in ('fv', 'pv', 'cst'):
            p = put(*t)
            at.append((p, [0 if op == 'fv' and j == t[1] else None for j in range(n)]))
            continue
        if op == 'times':
            x, dx = at[-t[2]]
            p = put(op, t[1], back(x))
            at.append((p, [None if a is None else put(op, t[1], back(a)) for a in dx]))
            continue
        (x, dx), (y, dy) = at[-t[1]], at[-t[2]]
        p, ds = put(op, back(x), back(y)), []
        for a, b in zip(dx, dy):
            if a is None and b is None:
                r = None
            elif op == 'mul':
                if b is None:
                    r = put('mul', back(a), back(y))
                elif a is None:
                    r = put('mul', back(x), back(b))
                else:
                    r1 = put('mul', back(a), back(y))
                    r2 = put('mul', back(x), back(b))
                    r = put('add', back(r1), back(r2))
            elif b is None:
                r = a
            elif a is None:
                r = b if op == 'add' else put('neg', back(b))
            else:
                r = put(op, back(a), back(b))
            ds.append(r)
        at.append((p, ds))
    return out, at


class Test:
    """Krawczyk's test for n equations given as a program with n outputs; lib: exact.c compiled for one degree"""

    def __init__(self, n, prog, outs, lib):
        dprog, at = derivative(n, prog)
        douts = [1 if d is None else d for k in outs for d in at[k][1]]
        cst = b''.join(x.to_bytes(16, 'little', signed=True) for p in (prog, dprog) for t in p if t[0] == 'cst' for x in t[1:])
        code, seen = [], 0
        for p in (prog, dprog):
            code.append([])
            for t in p:
                a, b = (seen, 0) if t[0] == 'cst' else (t[2], t[1]) if t[0] == 'times' else (t[1], 0 if t[0] in ('fv', 'pv') else t[-1])
                code[-1] += [OPS[t[0]], a, b]
                seen += t[0] == 'cst'
        ints = [(ctypes.c_int * len(v))(*v) for v in (code[0], outs, code[1], douts)]
        self.lib, self.n, self.args = lib, n, (n, len(prog), ints[0], ints[1], len(dprog), ints[2], ints[3], cst)

    def radii(self, cen, Y, pins, most=12):
        """the radii of a tube around the centres that passes, or None. cen: n polynomials, Y: n x n polynomials, pins: models of the parameters"""
        rad = (ctypes.c_uint64 * (2 * self.n))()
        ok = self.lib.radii(*self.args, b''.join(map(model, cen)), b''.join(model(p) for row in Y for p in row), b''.join(pins), most, rad)
        return [rad[2 * i] + (rad[2 * i + 1] << 64) for i in range(self.n)] if ok else None


def disc(cen, rad):
    """a disc that holds the tube: constant term and the sum of all other coefficients plus the radius"""
    re, im = cen
    return re[0], im[0], sum(map(abs, re[1:])) + sum(map(abs, im[1:])) + rad


def away_from_zero(cen, rad):
    a, b, r = disc(cen, rad)
    return (r + 1) ** 2 <= a * a + b * b
