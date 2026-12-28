"""The equation of the far value U and a tube around its root."""
from same_sum import csum
import os, sys, json
from fractions import Fraction as F
import gk_aa_v1 as GA

SC = GA.SC
K1 = ('cst', SC, 0)
K2 = ('add', K1, K1)
KI = ('cst', 0, SC)


def var(i): return ('var', i)
def mul(a, b): return ('mul', a, b)
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)


def cpw(e, n):
    r = K1
    for _ in range(n):
        r = mul(r, e)
    return r


EA = add(var(2), KI)


def eB(p):
    return add(var(2), KI) if p else sub(var(2), KI)


EM3 = sub(K1, add(mul(var(0), var(0)), mul(mul(var(1), var(1)), mul(var(0), var(0)))))


def rowN2(d2, d3):
    return add(add(add(cpw(eB(d2), 2), mul(mul(cpw(EM3, 3), cpw(eB(d3), 2)), cpw(var(3), 2))),
                   mul(mul(mul(cpw(var(1), 3), cpw(var(0), 3)), var(3)),
                       mul(add(K2, mul(mul(cpw(var(1), 3), cpw(var(0), 3)), var(3))),
                           add(cpw(eB(d2), 2), mul(cpw(var(0), 6), mul(cpw(EA, 2), cpw(var(3), 2))))))),
               mul(cpw(var(0), 6), mul(cpw(EA, 2), cpw(var(3), 2))))


def rowF2(d2, d3):
    return add(add(mul(cpw(var(3), 2), add(cpw(mul(eB(d2), var(3)), 2), mul(cpw(EM3, 3), cpw(eB(d3), 2)))),
                   mul(mul(mul(cpw(var(0), 3), EA), add(mul(K2, mul(eB(d2), var(3))), mul(cpw(var(0), 3), EA))),
                       add(cpw(var(3), 2), mul(cpw(var(1), 6), cpw(var(0), 6))))),
               mul(cpw(mul(eB(d2), var(3)), 2), mul(cpw(var(1), 6), cpw(var(0), 6))))


def poly_val(near, s, r, T, w, b2, b3):
    A = T + 1j
    B2 = T + b2 * 1j
    B3 = T + b3 * 1j
    m3 = 1 - s ** 2 - r ** 2 * s ** 2
    mid = s ** 6 * A ** 2 + r ** 6 * s ** 6 * B2 ** 2 + m3 ** 3 * B3 ** 2
    if near:
        c = [B2 ** 2, 2 * r ** 3 * s ** 3 * B2 ** 2, mid, 2 * r ** 3 * s ** 9 * A ** 2, r ** 6 * s ** 12 * A ** 2]
    else:
        c = [r ** 6 * s ** 12 * A ** 2, 2 * r ** 6 * s ** 9 * A * B2, mid, 2 * s ** 3 * A * B2, B2 ** 2]
    f = csum(c[k] * w ** k for k in range(5))
    df = csum(k * c[k] * w ** (k - 1) for k in range(1, 5))
    return f, df


def parse_box(s):
    lo, hi = [], []
    for part in s.split(","):
        a, b = part.split(":")
        lo.append(F(a)); hi.append(F(b))
    return lo, hi


def arad(k, h, l, e):
    return GA.arad((0, list(l[:k]), e), h)


def boxInR(D, U, j=0):
    okR = arad(D["k"], D["h"], D["V"][j], D["rR"][j]) + abs(D["cR"][j] - U["cR"][j]) + arad(U["k"], U["h"], U["V"][j], 0) <= U["rR"][j]
    nD, nU = D["n"], U["n"]
    okI = arad(D["k"], D["h"], D["V"][nD + j], D["rI"][j]) + abs(D["cI"][j] - U["cI"][j]) + arad(U["k"], U["h"], U["V"][nU + j], 0) <= U["rI"][j]
    marg = min(U["rR"][j] - (arad(D["k"], D["h"], D["V"][j], D["rR"][j]) + abs(D["cR"][j] - U["cR"][j])),
               U["rI"][j] - (arad(D["k"], D["h"], D["V"][nD + j], D["rI"][j]) + abs(D["cI"][j] - U["cI"][j]))) / SC
    return bool(okR and okI), marg
