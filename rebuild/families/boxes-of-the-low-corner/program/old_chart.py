"""Part 1, the equations: family R (12 zeros), family H (3, for class ww2 only 2) and family E (not used here) in the chart (s, alpha, eta); boxes_exact turns a box with
dyadic ends into its centre and half widths as whole numbers."""
import mpmath as mp
import records as cm

gk = cm.gk
SC = cm.SC
S3C = cm.S3C
S3H = cm.S3H
cst, var, add, sub, mul = cm.cst, cm.var, cm.add, cm.sub, cm.mul
yv, pv, cube = cm.yv, cm.pv, cm.cube
CLASSES = cm.CLASSES
coef = cm.coef

def FR(A, B):   # params 0 = s, 1 = alpha, 2 = eps, 3 = s3
    s2 = mul(pv(0), pv(0))
    return [sub(mul(yv(0), yv(0)), add(add(yv(1), mul(pv(1), yv(2))), mul(pv(2), yv(3)))),
            sub(mul(yv(1), yv(1)), add(yv(0), mul(s2, add(mul(pv(1), yv(2)), mul(mul(A, pv(2)), yv(3)))))),
            sub(mul(yv(2), yv(2)), add(yv(0), mul(s2, add(yv(1), mul(mul(B, pv(2)), yv(3)))))),
            sub(mul(yv(3), yv(3)), add(yv(0), mul(s2, add(mul(A, yv(1)), mul(mul(B, pv(1)), yv(2))))))]

gRCE = add(add(add(cube(yv(0)), cube(yv(1))), mul(pv(1), cube(yv(2)))), mul(pv(2), cube(yv(3))))

def FH(A, B):   # params 0 = c, 1 = alpha, 2 = eta, 3 = s3
    a2 = mul(pv(1), pv(1))
    ca2 = mul(mul(pv(0), pv(0)), a2)
    return [sub(mul(ca2, mul(yv(0), yv(0))), add(add(yv(1), yv(2)), mul(pv(2), yv(3)))),
            sub(mul(a2, mul(yv(1), yv(1))), add(add(yv(0), yv(2)), mul(mul(A, pv(2)), yv(3)))),
            sub(mul(yv(2), yv(2)), add(add(yv(0), yv(1)), mul(mul(B, pv(2)), yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(A, yv(1))), mul(B, yv(2))))]

gHCE = add(add(add(mul(mul(mul(pv(0), pv(0)), mul(pv(1), pv(1))), cube(yv(0))), mul(mul(pv(1), pv(1)), cube(yv(1)))), cube(yv(2))),
           mul(pv(2), cube(yv(3))))

def FE(A, B):   # params 0 = c, 1 = alpha, 2 = eta, 3 = s3
    t2 = mul(pv(2), pv(2))
    ta2 = mul(t2, mul(pv(1), pv(1)))
    e2 = mul(ta2, mul(pv(0), pv(0)))
    return [sub(mul(e2, mul(yv(0), yv(0))), add(add(yv(1), yv(2)), yv(3))),
            sub(mul(ta2, mul(yv(1), yv(1))), add(add(yv(0), yv(2)), mul(A, yv(3)))),
            sub(mul(t2, mul(yv(2), yv(2))), add(add(yv(0), yv(1)), mul(B, yv(3)))),
            sub(mul(yv(3), yv(3)), add(add(yv(0), mul(A, yv(1))), mul(B, yv(2))))]

_t2 = mul(pv(2), pv(2))
_ta2 = mul(_t2, mul(pv(1), pv(1)))
_e2 = mul(_ta2, mul(pv(0), pv(0)))
gECE = add(add(add(mul(_e2, cube(yv(0))), mul(_ta2, cube(yv(1)))), mul(_t2, cube(yv(2)))), cube(yv(3)))

def kill_for(gfun, gce):
    def kf(y):
        g = gfun(y)
        cc = mp.conj(g) / abs(g)
        cr, ci = int(mp.nint(SC * mp.re(cc))), int(mp.nint(SC * mp.im(cc)))
        return mul(cst(cr, ci), gce), ('g', cr, ci)
    return kf


def cbrt_c(w, k):
    w = mp.mpc(w)
    r = abs(w) ** (mp.mpf(1) / 3)
    th = mp.arg(w) / 3 + 2 * mp.pi * k / 3
    return r * mp.expj(th)


def I(x):
    v = x * SC
    assert v.denominator == 1, x
    return int(v)


def boxes_exact(s0, s1, a0, a1, e0, e1):
    """exact version of boxes(): centre (lo + hi) / 2 and half-width (hi - lo) / 2 must be integers at scale SC (dyadic data)"""
    def ch(lo, hi):
        return I((lo + hi) / 2), I((hi - lo) / 2)
    pR, hR = zip(ch(s0, s1), ch(a0, a1), ch(e0 * a0, e1 * a1))
    pH, hH = zip(ch(s0 ** 3, s1 ** 3), ch(a0, a1), ch(e0, e1))
    return list(pR) + [S3C], list(hR) + [S3H], list(pH) + [S3C], list(hH) + [S3H]
