"""lower bounds by directions"""
import exact_polynomials as B

def geDirOk(ly, x, l):
    r0 = B.dig0(ly, x[0])
    i0 = B.dig0(ly, x[1])
    a = abs(r0)
    b = abs(i0)
    c0 = a * a + b * b
    S = B.l1N(ly, r0 * x[0] + i0 * x[1])
    w = l + x[3]
    D = max(2 * c0 - S, 0)
    return ((x[2] < ly.HALF) and ((a + b + 1) * x[2] < ly.HALF) and (0 < c0) and (S <= 2 * c0)
            and (c0 * (w * w) <= D * D))
