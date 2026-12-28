# The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
# Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release.
import os, sys, json
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ext"))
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


def csum(v):
    """what sum(v) gives since Python 3.14, under every version: Python's own real and complex numbers are added with a running correction, all others one by one"""
    it, r = iter(v), 0
    for z in it:                                   # whole numbers
        r = r + z
        if type(r) is not int: break
    else: return r
    if type(r) is float:                           # python's real numbers, corrected
        s, e = r, 0.0
        for z in it:
            if type(z) is float or isinstance(z, int):
                x = float(z); t = s + x; e += (s - t) + x if abs(s) >= abs(x) else (x - t) + s; s = t
            else: r = (s + e if e and e - e == 0 else s) + z; break
        else: return s + e if e and e - e == 0 else s
    if type(r) is complex:                         # python's complex numbers, each part corrected
        s, e = [r.real, r.imag], [0.0, 0.0]; end = lambda: complex(*(p + q if q and q - q == 0 else p for p, q in zip(s, e)))
        for z in it:
            if type(z) is complex: w = (z.real, z.imag)
            elif isinstance(z, (int, float)): w = (float(z),)
            else: r = end() + z; break
            for i, x in enumerate(w): t = s[i] + x; e[i] += (s[i] - t) + x if abs(s[i]) >= abs(x) else (x - t) + s[i]; s[i] = t
        else: return end()
    for z in it: r = r + z                         # everything else, one by one
    return r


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
    pass
    okR = arad(D["k"], D["h"], D["V"][j], D["rR"][j]) + abs(D["cR"][j] - U["cR"][j]) + arad(U["k"], U["h"], U["V"][j], 0) <= U["rR"][j]
    nD, nU = D["n"], U["n"]
    okI = arad(D["k"], D["h"], D["V"][nD + j], D["rI"][j]) + abs(D["cI"][j] - U["cI"][j]) + arad(U["k"], U["h"], U["V"][nU + j], 0) <= U["rI"][j]
    marg = min(U["rR"][j] - (arad(D["k"], D["h"], D["V"][j], D["rR"][j]) + abs(D["cR"][j] - U["cR"][j])),
               U["rI"][j] - (arad(D["k"], D["h"], D["V"][nD + j], D["rI"][j]) + abs(D["cI"][j] - U["cI"][j]))) / SC
    return bool(okR and okI), marg


def main():
    mode, d2, d3, boxs, gre, gim, R, outp = sys.argv[1:9]
    near = mode == "near"
    d2 = int(d2) == 1; d3 = int(d3) == 1
    lo, hi = parse_box(boxs)
    pc = [((a + b) * SC) // 2 for a, b in zip(lo, hi)]
    h = []
    for t in range(3):
        c = F(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-((-wdt.numerator * SC) // wdt.denominator))
    sm, rm, Tm = [pc[t] / SC for t in range(3)]
    W = complex(float(gre), float(gim))
    for _ in range(60):
        f, df = poly_val(near, sm, rm, Tm, W, 1 if d2 else -1, 1 if d3 else -1)
        dW = -f / df
        W += dW
        if abs(dW) < 1e-17 * max(1, abs(W)):
            break
    f, df = poly_val(near, sm, rm, Tm, W, 1 if d2 else -1, 1 if d3 else -1)
    g = 1 / df
    Rr = int(float(R) * SC)
    D = dict(k=3, n=1, F=[rowN2(d2, d3) if near else rowF2(d2, d3)], pc=pc, h=h,
             cR=[int(round(W.real * SC))], cI=[int(round(W.imag * SC))], V=[[0, 0, 0], [0, 0, 0]],
             rR=[Rr], rI=[Rr], Y=[[int(round(g.real * SC)), int(round(-g.imag * SC))], [int(round(g.imag * SC)), int(round(g.real * SC))]])
    ok, worst, rows = GA.kcheckA(D)
    Z = GA.zinv(D)
    zok, zworst = GA.zinvOK(D, Z)
    res = {"near": near, "d2": d2, "d3": d3, "box": boxs, "W": [W.real, W.imag], "fres": abs(f), "R": float(R),
           "kcheckA": bool(ok), "worst": worst, "zok": bool(zok), "zworst": zworst,
           "D": {kk: D[kk] for kk in ("k", "n", "pc", "h", "cR", "cI", "V", "rR", "rI", "Y")}, "Z": Z}
    if len(sys.argv) > 9:
        nin = 0; nall = 0; mmin = None
        for l in open(sys.argv[9]):
            if not l.strip():
                continue
            r = json.loads(l)
            if not r.get("ok"):
                continue
            okb, mg = boxInR(r, D, 0)
            nall += 1; nin += okb
            mmin = mg if mmin is None else min(mmin, mg)
        res["boxInR"] = {"records": nall, "inside": nin, "min_margin": mmin}
    json.dump(res, open(outp, "w"))
    print("U %s d2 %s d3 %s W %s kcheckA %s worst %.4f zok %s %s" % (mode, d2, d3, W, ok, worst, zok, res.get("boxInR")))


if __name__ == "__main__":
    main()
