# klog with the centre rounded as the Lean test does it (R0SC.Box.khint: the inverse of the centre with 24 bits): the constant 1 / hint and the remainder of the logarithm, whose constant term is the rounding error.
# With the exact centre, phases of size 1e-6 passed here and failed in the kernel.
def khint_(z):
    a, b = int(z.real * 2 ** 128) if abs(z.real) < 1e300 else 0, int(z.imag * 2 ** 128); n = a * a + b * b; k = max(max(abs(a), abs(b)).bit_length() - 1 + 24 - 128, 0)
    return a * 2 ** (128 + k) // n, -b * 2 ** (128 + k) // n, k
def klog(x):
    """(1 / hint, model of log(x * hint)) or None"""
    a = complex(x.c[0])
    if a == 0: return None
    kr, ki, k = khint_(a)
    if kr == 0 and ki == 0: return None
    kap = complex(kr, ki) / 2 ** k; g = kscale(x, kap) - kone(1.); q = g.mag()
    if not q < KLQ_: return None
    e = q ** 6 / (6 * (1 - q)); h = kone(.2)
    for z in (-.25, 1 / 3., -.5, 1.): h = h * g + kone(z)
    h = h * g; return 1 / kap, KM(h.c, h.er + e, h.ei + e)
