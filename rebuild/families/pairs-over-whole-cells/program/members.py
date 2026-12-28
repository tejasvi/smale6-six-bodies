"""members.py: the two solutions of a pair as boxes in five coordinates, in the polynomial form (HD45.FSC.memC, and memCX where the first unknown is split).

The pair is given by H = h^2: its members stand at +h and -h. The data are a polynomial ph near h with an error eh and a lower bound L, and for each member three polynomials q near the
quotients X1/X2, 1/X2, X5/X2 with radii r and five rectangles R at 2^-80. All of it follows in whole numbers from the environment g of the certificate, once the constants
1/h^2, h and 1/den at the middle of the box are fixed to 48 binary places; "choice" holds what the search decided: [kind, pm of each member, last digits of these constants]."""
import math
from taylor import *

SQRT = (1, .5, -.125, .0625, -.0390625, .02734375, -.0205078125)          # (1 + w)^(1/2)

def lo2(d): return max(0, abs(d[0]) - d[3]) ** 2 + max(0, abs(d[1]) - d[4]) ** 2
def hi2(d): return (abs(d[0]) + d[3]) ** 2 + (abs(d[1]) + d[4]) ** 2
def up_sqrt(n): r = math.isqrt(n); return r if r * r >= n else r + 1
def size(K, z): return math.sqrt(hi2(hull(K, z))) / 2 ** K.S
def const(K, z): return ccstD(K, z[0], z[1], 48)
def cleaned(K, x): return csan(K, poly(K, x))
def rect(S, d, r=0): f = 2 ** (80 - S); return [(d[0] - d[3] - r) * f, (d[0] + d[3] + r) * f, (d[1] - d[4] - r) * f, (d[1] + d[4] + r) * f]

def cut22(K, z):
    """the coefficients of z rounded to 2^(22 - S), errors dropped"""
    return [[((c + (1 << 21)) >> 22) << 22 for c in coefficients(K, x)] for x in z]

def horner(K, w, cf):
    s = const(K, (round(cf[-1] * 2 ** 48), 0))
    for c in cf[-2::-1]:
        s = cadd(K, cmulC(K, s, w), const(K, (round(c * 2 ** 48), 0)))
    return s

def inverse48(d):
    """1 / z to 48 binary places for the middle z of a hull"""
    n = d[0] ** 2 + d[1] ** 2
    return [(2 * (x << (d[2] + 48)) + n) // (2 * n) for x in (d[0], -d[1])]

def sqrt48(d):
    """the root of z with positive real part, to 48 binary places"""
    a, b = d[0] << (176 - d[2]), d[1] << (176 - d[2])
    m = math.isqrt(a * a + b * b)
    if a >= 0:
        x = math.isqrt((m + a) // 2); y = b // (2 * x)
    else:
        y = math.isqrt((m - a) // 2); x = abs(b) // (2 * y); y = y if b >= 0 else -y
    return [(x + (1 << 39)) >> 40, (y + (1 << 39)) >> 40]

def with_root(K, ph, eh, sign):
    p = ccstD(K, 0, 0, K.S) if ph is None else cleaned(K, ph)
    return caddErr(p if sign > 0 else cneg(p), eh, eh)

def quotients(K, g, hT, pm, split):
    """denominator, three numerators, X3 and X4 of a member, operand by operand as the registers of the check"""
    mul, add, sub = (lambda x, y: cmulC(K, x, y)), (lambda x, y: cadd(K, x, y)), (lambda x, y: csub(K, x, y))
    m, H, one = g[4], g[5], ccst(K, 1, 0)
    if not split:
        if pm == 0:
            den, num = add(m, hT), [add(g[6], mul(g[7], hT)), one, add(g[12], mul(g[13], hT))]
        else:
            part = lambda a, b: add(sub(mul(g[a], m), mul(g[b], H)), mul(sub(mul(g[b], m), g[a]), hT))
            den, num = sub(mul(m, m), H), [part(6, 7), sub(m, hT), part(12, 13)]
    else:
        c, d = g[6], g[7]; t = mul(d, hT)
        if pm == 0:
            den, num = add(c, t), [add(m, hT), one, add(g[12], mul(g[13], hT))]
        else:
            den = sub(mul(c, c), mul(mul(d, d), H))
            num = [add(sub(mul(m, c), mul(d, H)), mul(sub(c, mul(d, m)), hT)), sub(c, t), add(sub(mul(g[12], c), mul(mul(g[13], d), H)), mul(sub(mul(g[13], c), mul(g[12], d)), hT))]
    return den, num, add(g[8], mul(g[9], hT)), add(g[10], mul(g[11], hT))

def root_part(K, g, kind, a, b):
    """ph, eh, L: kind 0 = polynomial near the root, 1 = constant, 2 = no root (one box for both members)"""
    H, S2 = g[5], 2 ** (2 * K.S)
    if kind == 2:
        return None, up_sqrt(up_sqrt(hi2(hull(K, H)) * S2)), 0
    ph = cut22(K, cmulC(K, const(K, b), horner(K, csub(K, cmulC(K, const(K, a), H), ccst(K, 1, 0)), SQRT)) if kind == 0 else const(K, b))
    p = cleaned(K, ph)
    L = math.isqrt(lo2(hull(K, p))); M = up_sqrt(hi2(hull(K, csub(K, cmulC(K, p, p), H))) * S2)
    return ph, (L - math.isqrt(L * L - M) + 1 if M < L * L else -(-M // L)), L

def member_part(K, g, hT, pm, split, c):
    """q, r, R of one member; c gives 1 / den at the middle from the box round den"""
    den, num, x3, x4 = quotients(K, g, hT, pm, split)
    d = hull(K, den); l, k = lo2(d), const(K, c(d))
    w = csub(K, ccst(K, 1, 0), cmulC(K, k, den))
    inv = cmulC(K, k, horner(K, w, (1,) * 8)) if size(K, w) < .9 else k
    Q, r, R = [], [], [None] * 5
    for n, at in zip(num, (0, 1, 4)):
        q = cut22(K, cmulC(K, n, inv)); p = cleaned(K, q)
        e = up_sqrt(-(-hi2(hull(K, csub(K, n, cmulC(K, p, den)))) * 2 ** (2 * K.S) // l))
        Q.append(q); r.append(e); R[at] = rect(K.S, hull(K, p), e)
    R[2], R[3] = rect(K.S, hull(K, x3)), rect(K.S, hull(K, x4))
    return dict(pm=pm, q=Q, r=r, R=R)

def member_data(K, g, split, choice):
    """the member data of a certificate from the search's choices"""
    kind, pms, last = choice[0], choice[1], list(choice[2]) + [0] * 8
    fix = lambda z: [z[0] + last.pop(0), z[1] + last.pop(0)]
    a, b = (None, None) if kind == 2 else (fix(inverse48(hull(K, g[5]))) if kind == 0 else None, fix(sqrt48(hull(K, g[5]))))
    ph, eh, L = root_part(K, g, kind, a, b)
    mem = []
    for sign, pm in zip((1, -1), pms):
        mem.append(member_part(K, g, with_root(K, ph, eh, sign), pm, split, lambda d: fix(inverse48(d))))
    return dict(kind=1 if kind == 2 else 2, ph=ph, eh=eh, L=L, mem=mem)
