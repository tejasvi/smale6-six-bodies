"""fused.py: x y + z with one rounding, for positive doubles, in whole numbers: the same on every machine and with every Python."""
from math import frexp, ldexp


def fused(x, y, z):
    (a, p), (b, q), (c, r) = frexp(x), frexp(y), frexp(z); e = p + q - 106; f = r - 53; n, m = int(a * 2.0 ** 53) * int(b * 2.0 ** 53), int(c * 2.0 ** 53)
    if not m: return ldexp(float(n), e)                              # a whole number becomes the nearest double
    if f - e > 200: return z
    return ldexp(float((n << max(e - f, 0)) + (m << max(f - e, 0))), min(e, f))
