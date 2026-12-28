"""packed.py: certificates that are stored as one whole number each (`Ds : List Nat`).

A certificate is a box of the two parameters (middle and half width), for each of six complex unknowns a middle, two slopes and two radii, and the near inverse of
the matrix of derivatives with its two slopes, all in units 2^-80.  The number holds 53 fields of W1 bits and 216 fields of W2 bits, each with half its range added:
kind; the box; real parts and imaginary parts of the middles; the radii; the slopes; then the inverse (36 real, 36 imaginary parts) and its two slopes, these without
their last S bits.

In a stored text   \\x08 K T kind p0 p1 h0 h1 seed|slopes|radii|rest \\x08   stands for such a number.  K, T and seed as in records.py; slopes: 24 whole numbers, what the
slopes differ from the exact derivatives, in units of the last of 53 binary digits; rest: place and value where the inverse differs from the computed one."""
import re

import records as R

MARK = re.compile("\x08([01])([01]) (\\S+) (\\S+) (\\S+) (\\S+) (\\S+) ([^|]*)\\|([^|]*)\\|([^|]*)\\|([^\x08]*)\x08")
W1, W2, S = 88, 48, 40


def pack(fields, inverse):
    n = 0
    for v in reversed(inverse):
        n = n << W2 | v + (1 << W2 - 1)
    for v in reversed(fields):
        n = n << W1 | v + (1 << W1 - 1)
    return n


def unpack(n):
    v = [(n >> W1 * i & (1 << W1) - 1) - (1 << W1 - 1) for i in range(53)]
    n >>= 53 * W1
    return v, [(n >> W2 * i & (1 << W2) - 1) - (1 << W2 - 1) for i in range(216)]


def certificate(solver, K, T, p0, p1, seed, slopes):
    """twelve middles, 24 slopes and the 216 numbers of the inverse of the certificate over a box with the middle p0, p1"""
    c = solver.ask("%s%s %s %s %s" % (K + " ", T, p0, p1, seed))
    if c is None:
        raise ValueError("a certificate without a solution")
    v, d = [], iter(slopes.split(" "))
    for a in range(12):
        for q in (3, 1):
            w = c[6 * a + q]
            x = next(d)
            v.append(w + int(x[1:]) if x[0] == "x" else (R.short(w) + int(x)) * R.unit(w))
    return [c[6 * a] for a in range(12)], v


def number(m, solver):
    K, T, kind, p0, p1, h0, h1, seed, slopes, radii, rest = m.groups()
    middles, v = certificate(solver, K, T, p0, p1, seed, slopes)
    y = [x + (1 << S - 1) >> S for x in solver.ask("B00")[:216]]
    if rest:
        for x in rest.split(" "):
            i, d = x.split(":")
            y[int(i)] += int(d)
    return str(pack([int(kind), int(p0), int(p1), int(h0), int(h1)] + middles + [int(x) for x in radii.split(" ")] + v, y))


def decode(text, solver):
    return MARK.sub(lambda m: number(m, solver), text) if "\x08" in text else text
