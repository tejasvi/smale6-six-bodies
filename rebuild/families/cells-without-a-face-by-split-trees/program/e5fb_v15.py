"""e5fb_v15 (+ W2-contraction nodes (W, D2, child): W3 box := W3 box cap (W2 square - H ball); + LARGE_T combination E = T Z1 + H Z2 + c6 R3Z with linearised (1 +- i W3) v^3; W3 splits in the W3-big phase when they shrink the W3-slope radius best; box-based OUTW (W3 box + H ball) + W3 splits when the W2 range centre is off-square; v10 + OUTW leaves (kind 5, W2 ball outside its square, no roots) + W2-driven splits when the program is invalid; = v9 with the exact constant 4 c6 (Lean twin); LOC-contribution splits while W3 is big, max-contribution after; LOC-area lookahead while W3 is big; lookahead on contribution sums; v5 + regrouped X / Y + lookahead splits; v4 + FACTORED combination E; v3 + LOC-oriented splits; v2 + SYM program: R5 / R6 in cA / cB form, cube sums / differences via pi = v v', sigma = v + v', delta = v - v'): BIT-EXACT Python twin of the Lean E5 face checker (HpExt3.E5FaceV1, namespace HpExt3.E5F):
FB / SB arithmetic of RGB1.SK2 (FixBallV1 + SlopeBallV1 + E5FaceV1 additions smul / mulI / cmul), the straight-line program
`prog`, the leaf kinds (0 OUTR, 1 EMPTY, 2 OUTP, 3 NOZ, 4 IN) and the LOC node, plus a tree generator.

Units: every Int is a multiple of 2^-p.  FB = (a, b, r): disc centre (a + b i) / 2^p, radius r / 2^p.
Tree: ('L', ld) | ('S', i, m, left, right) (coordinate i of the box: lo / hi pairs 0..5 = x2, x3, Re rho, Im rho, Re W3,
Im W3; left = [lo, m], right = [m, hi]) | ('C', ld, child) (LOC: W3 localised by ld's combination, child on the new box).
ld = (k, s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, c5a, c5b, c6a, c6b, D2, D3).
usage: python3 -I e5fb_v1.py TABLE NAME [p] [maxnodes]"""
import json, os, sys, math, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from complex_root import csqrt, quot, size  # noqa: E402
from fractions import Fraction as Fr
from collections import Counter

# ---------------- FB ----------------
Z = (0, 0, 0)


def nb(x): return abs(x[0]) + abs(x[1])
def lcF(x): return max(abs(x[0]), abs(x[1]))
def bndF(x): return abs(x[0]) + abs(x[1]) + x[2]
def cdivN(u, v): return 0 if v == 0 else (u + v - 1) // v
def cdivP(p, u): return (u + (1 << p) - 1) >> p
def fadd(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def fsub(x, y): return (x[0] - y[0], x[1] - y[1], x[2] + y[2])
def fneg(x): return (-x[0], -x[1], x[2])


def fmul(p, x, y):
    return ((x[0] * y[0] - x[1] * y[1]) >> p, (x[0] * y[1] + x[1] * y[0]) >> p,
            cdivP(p, (abs(x[0]) + abs(x[1])) * y[2] + (abs(y[0]) + abs(y[1])) * x[2] + x[2] * y[2]) + 2)


def finvOK(x): return x[2] < max(abs(x[0]), abs(x[1]))


def finv(p, x):
    u = 1 << p
    a, b, r = x
    n = a * a + b * b
    if n == 0:
        A = B = 0
    else:
        A = (a * u * u) // n
        B = (-b * u * u) // n
    e1 = u * u - (a * A - b * B)
    e2 = -(a * B + b * A)
    lc = max(abs(a), abs(b))
    return (A, B, cdivN(r * u * u, max(lc - r, 0) * lc) + cdivN(abs(e1) + abs(e2), lc))


def fsmul(k, x): return (k * x[0], k * x[1], abs(k) * x[2])
def fmulI(x): return (-x[1], x[0], x[2])


# ---------------- SBH = (l0, l1, l2, l3, l4, s1, s2, s3, s4): Hansen levels (l_j: coordinates 1..j at the point, the rest at
# the centre; coordinate order x2, x3, rho, W3), slope s_j links l_{j-1} -> l_j ----------------
def sadd(S, T): return tuple(fadd(a, b) for a, b in zip(S, T))
def ssub(S, T): return tuple(fsub(a, b) for a, b in zip(S, T))
def ssmul(k, S): return tuple(fsmul(k, a) for a in S)
def smulI(S): return tuple(fmulI(a) for a in S)
def scst(k): return (k, k, k, k, k, Z, Z, Z, Z)


def svar(p, j, V, C):
    """coordinate j in 1..4"""
    one = (1 << p, 0, 0)
    return tuple(V if i >= j else C for i in range(5)) + tuple(one if i == j else Z for i in range(1, 5))


def smul(p, S, T):
    return tuple(fmul(p, S[i], T[i]) for i in range(5)) + tuple(fadd(fmul(p, S[4 + j], T[j]), fmul(p, S[j - 1], T[4 + j])) for j in range(1, 5))


def sinv(p, S):
    L = [finv(p, S[i]) for i in range(5)]
    return tuple(L) + tuple(fneg(fmul(p, S[4 + j], fmul(p, L[j], L[j - 1]))) for j in range(1, 5))


def sinvOK(S): return all(finvOK(S[i]) for i in range(5))


def sroot(p, S, L):
    return tuple(L) + tuple(fmul(p, S[4 + j], finv(p, fadd(L[j], L[j - 1]))) for j in range(1, 5))


def srootOK(L): return all(finvOK(fadd(L[j], L[j - 1])) for j in range(1, 5))


def scmul(p, k, S): return tuple(fmul(p, k, a) for a in S)


# ---------------- roots ----------------
def rootNum(p, f, sa, sb):
    return abs(f[0] * (1 << p) - (sa * sa - sb * sb)) + abs(f[1] * (1 << p) - 2 * sa * sb) + f[2] * (1 << p)


def rootBox(p, f, sa, sb, R): return (sa, sb, cdivN(rootNum(p, f, sa, sb), max(2 * max(abs(sa), abs(sb)) - R, 0)))
def rootCtr(p, f, sa, sb): return (sa, sb, cdivN(rootNum(p, f, sa, sb), max(abs(sa), abs(sb))))
def rootHalf(p, f, sa, sb): return rootBox(p, f, sa, sb, rootCtr(p, f, sa, sb)[2])
def rootHalfOK(p, f, sa, sb): return rootCtr(p, f, sa, sb)[2] < 2 * max(abs(sa), abs(sb))


# SqD = (cl, ch, dl, dh, rl, rh)
def sqconj(s): return (s[0], s[1], -s[3], -s[2], s[4], s[5])
def rootR(s, sa, sb): return max(2 * s[5] + max(s[1] - sa, sa - s[0]) + max(s[3] - sb, sb - s[2]), 0)


def mid(l, h): return (l + h) // 2
def hw(l, h): m = (l + h) // 2; return max(h - m, m - l, 0)


def isqrt_up(n):
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


# ---------------- the program ----------------
class PG:
    pass


def prog(p, bd, bx, ld, choose=None):
    """ld = leaf data tuple; if choose is given (dict of square centres as complex), s0 / D2 / D3 are chosen and returned."""
    x2l, x2h, x3l, x3h, rrl, rrh, ril, rih, wrl, wrh, wil, wih = bx
    sW2, sW3, s02, s03, Rlo, Rhi = bd
    G = PG()
    x2c = mid(x2l, x2h); x3c = mid(x3l, x3h); rrc = mid(rrl, rrh); ric = mid(ril, rih); wrc = mid(wrl, wrh); wic = mid(wil, wih)
    D0 = hw(x2l, x2h); D1 = hw(x3l, x3h)
    if choose is not None:
        D2 = isqrt_up(hw(rrl, rrh) ** 2 + hw(ril, rih) ** 2); D3 = isqrt_up(hw(wrl, wrh) ** 2 + hw(wil, wih) ** 2)
        s = [None] * 8
    else:
        D2, D3 = ld[21], ld[22]
        s = list(ld[1:17])
    G.D = (D0, D1, D2, D3)
    G.ctr = (x2c, x3c, rrc, ric, wrc, wic)
    X2 = svar(p, 1, (x2c, 0, D0), (x2c, 0, 0))
    X3 = svar(p, 2, (x3c, 0, D1), (x3c, 0, 0))
    RH = svar(p, 3, (rrc, ric, D2), (rrc, ric, 0))
    W3 = svar(p, 4, (wrc, wic, D3), (wrc, wic, 0))
    T = ssub(X3, X2)
    TI = sinv(p, T)
    R2 = smul(p, RH, RH)
    H = ssmul(4, smul(p, R2, TI))
    W2 = sadd(W3, H)
    one = (1 << p, 0, 0)
    ONE = scst(one)
    IC = (0, 1 << p, 0)
    sqs = (s02, sqconj(s02), s03, sqconj(s03))
    # level-4 value balls of the four v's (a priori from the squares)
    xs4 = (X2[4], X2[4], X3[4], X3[4])
    ws4 = (W2[4], W2[4], W3[4], W3[4])
    sg = (1, -1, 1, -1)
    Vb = []
    rok = True
    for k in range(4):
        Pk = fmul(p, fsub((0, sg[k] * (1 << p), 0), xs4[k]) if sg[k] == 1 else fadd(IC, xs4[k]),
                  fsub(IC, ws4[k]) if sg[k] == 1 else fadd(IC, ws4[k]))
        q4 = fsmul(-4, finv(p, Pk))
        rok = rok and finvOK(Pk)
        if choose is not None:
            qc = complex(q4[0], q4[1]) / float(1 << p)
            w = csqrt(qc)
            cc = choose[k]
            if size(-w - cc) < size(w - cc):
                w = -w
            s[2 * k] = int(round(w.real * (1 << p))); s[2 * k + 1] = int(round(w.imag * (1 << p)))
        sa, sb = s[2 * k], s[2 * k + 1]
        R = rootR(sqs[k], sa, sb)
        rok = rok and R < 2 * max(abs(sa), abs(sb))
        Vb.append(rootBox(p, q4, sa, sb, R))
    # symmetric functions of each pair: pi = v v', sigma = v + v', delta = v - v'
    pairs = []
    for (X, W, va, vb, kk) in ((X2, W2, Vb[0], Vb[1], 0), (X3, W3, Vb[2], Vb[3], 1)):
        den = smul(p, sadd(ONE, smul(p, X, X)), sadd(ONE, smul(p, W, W)))
        idn = sinv(p, den)
        S = ssmul(8, smul(p, ssub(ONE, smul(p, X, W)), idn))
        Dq = ssmul(-8, smulI(smul(p, sadd(X, W), idn)))
        Pp = ssmul(16, idn)
        rok = rok and sinvOK(den)
        pa = fmul(p, va, vb)       # a priori ball of pi at level 4
        sa_ = sadd(va, vb) if False else fadd(va, vb)
        if choose is not None:
            s.extend([pa[0], pa[1], sa_[0], sa_[1]])
        spa, spb, ssa, ssb = s[8 + 4 * kk: 12 + 4 * kk]
        Rpi = abs(pa[0] - spa) + abs(pa[1] - spb) + pa[2]
        Lpi = [rootHalf(p, Pp[i], spa, spb) for i in range(4)] + [rootBox(p, Pp[4], spa, spb, Rpi)]
        rok = rok and Rpi < 2 * max(abs(spa), abs(spb)) and all(rootHalfOK(p, Pp[i], spa, spb) for i in range(4)) and srootOK(Lpi)
        PI = sroot(p, Pp, Lpi)
        Sg2 = sadd(S, ssmul(2, PI))
        Rsg = abs(sa_[0] - ssa) + abs(sa_[1] - ssb) + sa_[2]
        Lsg = [rootHalf(p, Sg2[i], ssa, ssb) for i in range(4)] + [rootBox(p, Sg2[4], ssa, ssb, Rsg)]
        rok = rok and Rsg < 2 * max(abs(ssa), abs(ssb)) and all(rootHalfOK(p, Sg2[i], ssa, ssb) for i in range(4)) and srootOK(Lsg)
        SG = sroot(p, Sg2, Lsg)
        rok = rok and sinvOK(SG)
        DL = smul(p, Dq, sinv(p, SG))
        ApB = smul(p, SG, ssub(S, PI))
        AmB = smul(p, DL, sadd(S, PI))
        pairs.append((ApB, AmB))
    (ApB, AmB), (CpD, CmD) = pairs
    cA = sadd(H, T)
    cB = ssub(smul(p, X3, W2), smul(p, X2, W3))
    iB = smulI(cB)
    R5 = sadd(smul(p, cA, ssub(AmB, CmD)), smul(p, iB, ssub(ApB, CpD)))
    N2 = sadd(smul(p, cA, AmB), smul(p, iB, ApB))
    a2 = sadd(ApB, AmB)
    d2 = ssub(CpD, CmD)
    R3 = smul(p, R2, RH)
    Zr = ssub(smul(p, smul(p, iB, a2), d2), smul(p, N2, ssub(sadd(a2, d2), ssmul(2, ONE))))
    R3Z = smul(p, R3, Zr)
    R6 = sadd(ssmul(2, ssub(N2, ssmul(2, iB))), R3Z)
    G.fac = (cA, iB, AmB, CmD, ApB, CpD, R3Z, ONE)
    # ---- large-t pieces ----
    ICs = scst(IC)
    Pk = (smul(p, ssub(ICs, X2), ssub(ICs, W2)), smul(p, sadd(ICs, X2), sadd(ICs, W2)),
          smul(p, ssub(ICs, X3), ssub(ICs, W3)), smul(p, sadd(ICs, X3), sadd(ICs, W3)))
    Vr = []
    tok = True
    for k in range(4):
        Qk = ssmul(-4, sinv(p, Pk[k]))
        tok = tok and sinvOK(Pk[k])
        sa, sb = s[2 * k], s[2 * k + 1]
        Lk = [rootHalf(p, Qk[i], sa, sb) for i in range(4)] + [Vb[k]]
        tok = tok and all(rootHalfOK(p, Qk[i], sa, sb) for i in range(4)) and srootOK(Lk)
        Vr.append(sroot(p, Qk, Lk))
    K0 = sinv(p, ssub(ICs, X2)); M0 = sinv(p, ssub(ICs, W2))
    K1 = sinv(p, sadd(ICs, X2)); M1 = sinv(p, sadd(ICs, W2))
    K2 = sinv(p, ssub(ICs, X3)); K3 = sinv(p, sadd(ICs, X3))
    tok = tok and sinvOK(ssub(ICs, X2)) and sinvOK(ssub(ICs, W2)) and sinvOK(sadd(ICs, X2)) and sinvOK(sadd(ICs, W2)) \
        and sinvOK(ssub(ICs, X3)) and sinvOK(sadd(ICs, X3))
    Ap = ssmul(4, smulI(smul(p, smul(p, K0, Vr[0]), sadd(ONE, smul(p, H, M0)))))
    Bp = ssmul(4, smulI(smul(p, smul(p, K1, Vr[1]), ssub(ONE, smul(p, H, M1)))))
    Cp = ssmul(4, smulI(smul(p, K2, Vr[2])))
    Dp = ssmul(4, smulI(smul(p, K3, Vr[3])))
    G.tfac = (T, H, W3, X3, ssub(Ap, Bp), ssub(Cp, Dp))
    G.tok = tok
    Ps = ()
    G.ok = (D2 * D2 >= hw(rrl, rrh) ** 2 + hw(ril, rih) ** 2 and D3 * D3 >= hw(wrl, wrh) ** 2 + hw(wil, wih) ** 2 and
            sinvOK(T) and rok)
    if LARGE_T:
        G.ok = G.ok and G.tok
    G.W2, G.V = W2, Vb
    G.R5, G.R6 = R5, R6
    G.s = s
    G.D2, G.D3 = D2, D3
    return G


# ---------------- tests ----------------
def dist0(l, h): return l if l > 0 else (-h if h < 0 else 0)


def outR(bd, bx):
    nr = dist0(bx[4], bx[5]); ni = dist0(bx[6], bx[7])
    return bd[5] * bd[5] < nr * nr + ni * ni


def inR(bd, bx):
    mr = max(abs(bx[4]), abs(bx[5])); mi = max(abs(bx[6]), abs(bx[7]))
    return mr * mr + mi * mi < bd[4] * bd[4]


def emptyB(bx): return bx[0] > bx[1] or bx[2] > bx[3] or bx[4] > bx[5] or bx[6] > bx[7] or bx[8] > bx[9] or bx[10] > bx[11]


def inSqS(s, x):
    return max(x[0] - s[0], s[1] - x[0]) + x[2] < s[4] and max(x[1] - s[2], s[3] - x[1]) + x[2] < s[4]


def outSq(s, x):
    return (s[5] + x[2] < x[0] - s[1] or s[5] + x[2] < s[0] - x[0] or s[5] + x[2] < x[1] - s[3] or s[5] + x[2] < s[2] - x[1])


def boxInSq(s, bx):
    return max(bx[9] - s[0], s[1] - bx[8]) < s[4] and max(bx[11] - s[2], s[3] - bx[10]) < s[4]


def sqs_of(bd): return (bd[0], bd[2], sqconj(bd[2]), bd[3], sqconj(bd[3]))


def outP(bd, G):
    sq = sqs_of(bd)
    return outSq(sq[0], G.W2[4]) or any(outSq(sq[1 + k], G.V[k]) for k in range(4))


def inP(bd, bx, G):
    sq = sqs_of(bd)
    return (inR(bd, bx) and boxInSq(bd[1], bx) and inSqS(sq[0], G.W2[4]) and all(inSqS(sq[1 + k], G.V[k]) for k in range(4)))


import os as _os
LARGE_T = _os.environ.get('E5_LARGE_T', '0') == '1'


def comb(p, G, c):
    if LARGE_T:
        return comb_t(p, G, c)
    return comb_s(p, G, c)


def comb_t(p, G, c):
    """large-t form: E = T Z1 + H Z2 + c6 R3Z, Z1 = kk (A' - B') - c5 (C' - D') - 4 i c6 W3, Z2 = X + i X3 Y"""
    cA, iB, AmB, CmD, ApB, CpD, R3Z, ONE = G.fac
    T, H, W3, X3, AB, CD = G.tfac
    k5 = (c[0], c[1], 0); k6 = (c[2], c[3], 0)
    kk = (c[0] + 2 * c[2], c[1] + 2 * c[3], 0)
    X = ssub(scmul(p, kk, AmB), scmul(p, k5, CmD))
    Y = ssub(ssub(scmul(p, kk, ApB), scmul(p, k5, CpD)), scst((4 * c[2], 4 * c[3], 0)))
    Z1 = ssub(ssub(scmul(p, kk, AB), scmul(p, k5, CD)), scmul(p, (-4 * c[3], 4 * c[2], 0), W3))
    Z2 = sadd(X, smulI(smul(p, X3, Y)))
    return sadd(sadd(smul(p, T, Z1), smul(p, H, Z2)), scmul(p, k6, R3Z))


def comb_s(p, G, c):
    """E = c5 R5 + c6 R6 in factored form: cA (c5 Dm + c6 2AmB) + iB (c5 Sp + c6 2(ApB - 2)) + c6 R3 Zr"""
    cA, iB, AmB, CmD, ApB, CpD, R3Z, ONE = G.fac
    k5 = (c[0], c[1], 0); k6 = (c[2], c[3], 0)
    kk = (c[0] + 2 * c[2], c[1] + 2 * c[3], 0)          # c5 + 2 c6
    X = ssub(scmul(p, kk, AmB), scmul(p, k5, CmD))
    Y = ssub(ssub(scmul(p, kk, ApB), scmul(p, k5, CpD)), scst((4 * c[2], 4 * c[3], 0)))
    return sadd(sadd(smul(p, cA, X), smul(p, iB, Y)), scmul(p, k6, R3Z))


def noz(p, G, E):
    if finvOK(E[4]):
        return True
    s = sum(bndF(E[5 + j]) * G.D[j] for j in range(4))
    return s < max(lcF(E[0]) - E[0][2], 0) * (1 << p)


def locBox(p, bx, G, E):
    """None if E.s3 not invertible; else the new box"""
    if not finvOK(E[8]):
        return None
    D = G.D
    num = (-E[0][0], -E[0][1], E[0][2] + cdivP(p, bndF(E[5]) * D[0] + bndF(E[6]) * D[1] + bndF(E[7]) * D[2]))
    Nd = fmul(p, num, finv(p, E[8]))
    wrc, wic = G.ctr[4], G.ctr[5]
    nb_ = list(bx)
    nb_[8] = max(bx[8], wrc + Nd[0] - Nd[2]); nb_[9] = min(bx[9], wrc + Nd[0] + Nd[2])
    nb_[10] = max(bx[10], wic + Nd[1] - Nd[2]); nb_[11] = min(bx[11], wic + Nd[1] + Nd[2])
    return tuple(nb_)


def w2only(p, bd, bx, D2, D3):
    """(ok, W2 SBH) using only the coordinates, T = x3 - x2 and H = 4 rho^2 / t (no roots)"""
    x2l, x2h, x3l, x3h, rrl, rrh, ril, rih, wrl, wrh, wil, wih = bx
    x2c = mid(x2l, x2h); x3c = mid(x3l, x3h); rrc = mid(rrl, rrh); ric = mid(ril, rih); wrc = mid(wrl, wrh); wic = mid(wil, wih)
    D0 = hw(x2l, x2h); D1 = hw(x3l, x3h)
    X2 = svar(p, 1, (x2c, 0, D0), (x2c, 0, 0))
    X3 = svar(p, 2, (x3c, 0, D1), (x3c, 0, 0))
    RH = svar(p, 3, (rrc, ric, D2), (rrc, ric, 0))
    W3 = svar(p, 4, (wrc, wic, D3), (wrc, wic, 0))
    T = ssub(X3, X2)
    H = ssmul(4, smul(p, smul(p, RH, RH), sinv(p, T)))
    W2 = sadd(W3, H)
    ok = (D2 * D2 >= hw(rrl, rrh) ** 2 + hw(ril, rih) ** 2 and D3 * D3 >= hw(wrl, wrh) ** 2 + hw(wil, wih) ** 2 and sinvOK(T))
    return ok, W2


def honly(p, bx, D2):
    x2l, x2h, x3l, x3h, rrl, rrh, ril, rih = bx[:8]
    x2c = mid(x2l, x2h); x3c = mid(x3l, x3h); rrc = mid(rrl, rrh); ric = mid(ril, rih)
    X2 = svar(p, 1, (x2c, 0, hw(x2l, x2h)), (x2c, 0, 0))
    X3 = svar(p, 2, (x3c, 0, hw(x3l, x3h)), (x3c, 0, 0))
    RH = svar(p, 3, (rrc, ric, D2), (rrc, ric, 0))
    T = ssub(X3, X2)
    H = ssmul(4, smul(p, smul(p, RH, RH), sinv(p, T)))
    ok = D2 * D2 >= hw(rrl, rrh) ** 2 + hw(ril, rih) ** 2 and sinvOK(T)
    return ok, H


def outWB(s, bx, h):
    """the box W3-box + ball h misses the closed square s"""
    a, b, r = h
    return (s[5] + r < (bx[8] + a) - s[1] or s[5] + r < s[0] - (bx[9] + a) or
            s[5] + r < (bx[10] + b) - s[3] or s[5] + r < s[2] - (bx[11] + b))


def wcBox(p, bd, bx, D2):
    """W3 box intersected with (W2 square - H ball); None if the H ball is not valid"""
    ok, H = honly(p, bx, D2)
    if not ok:
        return None
    s = bd[0]; a, b, r = H[4]
    nb_ = list(bx)
    nb_[8] = max(bx[8], s[0] - s[5] - (a + r)); nb_[9] = min(bx[9], s[1] + s[5] - (a - r))
    nb_[10] = max(bx[10], s[2] - s[5] - (b + r)); nb_[11] = min(bx[11], s[3] + s[5] - (b - r))
    return tuple(nb_)


def outW(p, bd, bx, D2, D3):
    ok, H = honly(p, bx, D2)
    return ok and outWB(bd[0], bx, H[4])


def leafChk(p, bd, bx, ld):
    k = ld[0]
    if k == 0:
        return outR(bd, bx)
    if k == 1:
        return emptyB(bx)
    if k == 5:
        return outW(p, bd, bx, ld[21], ld[22])
    G = prog(p, bd, bx, ld)
    if not G.ok:
        return False
    if k == 2:
        return outP(bd, G)
    if k == 3:
        return noz(p, G, comb(p, G, ld[17:21]))
    return inP(bd, bx, G)


def setHi(bx, i, m): b = list(bx); b[2 * i + 1] = m; return tuple(b)
def setLo(bx, i, m): b = list(bx); b[2 * i] = m; return tuple(b)


def chkFT(p, bd, bx, t):
    if t[0] == 'L':
        return leafChk(p, bd, bx, t[1])
    if t[0] == 'W':
        nb_ = wcBox(p, bd, bx, t[1])
        return nb_ is not None and chkFT(p, bd, nb_, t[2])
    if t[0] == 'S':
        _, i, m, a, b = t
        return chkFT(p, bd, setHi(bx, i, m), a) and chkFT(p, bd, setLo(bx, i, m), b)
    _, ld, ch = t
    G = prog(p, bd, bx, ld)
    if not G.ok:
        return False
    nb_ = locBox(p, bx, G, comb(p, G, ld[17:21]))
    return nb_ is not None and chkFT(p, bd, nb_, ch)


# ---------------- data ----------------
def load_box(table, name, p):
    rec = [json.loads(l) for l in open(table) if json.loads(l)['name'] == name][0]
    e = rec['e5ints']
    xl, xh, tl, th, Ucr, Uci, rU, u2r, u2i, ru2, u3r, u3i, ru3 = e
    sh = p - 36
    assert sh >= 0
    S = lambda v: v << sh
    sqU = (S(Ucr), S(Ucr), S(Uci), S(Uci), S(rU), S(rU))
    s02 = (S(u2r), S(u2r), S(u2i), S(u2i), S(ru2), S(ru2))
    s03 = (S(u3r), S(u3r), S(u3i), S(u3i), S(ru3), S(ru3))
    rq = Fr(2 * tl, 5) * (1 << sh)      # rhom * 2^p
    Rlo = math.floor(rq); Rhi = math.ceil(rq)
    bd = (sqU, sqU, s02, s03, Rlo, Rhi)
    cell = [Fr(c) * (1 << p) for c in rec['cell']]
    assert all(c.denominator == 1 for c in cell)
    a2, b2, a3, b3 = [int(c) for c in cell]
    root = (a2, b2, a3, b3, -Rhi, Rhi, -Rhi, Rhi, S(Ucr) - S(rU), S(Ucr) + S(rU), S(Uci) - S(rU), S(Uci) + S(rU))
    cen = [complex(u2r, u2i) / 2 ** 36, complex(u2r, -u2i) / 2 ** 36, complex(u3r, u3i) / 2 ** 36, complex(u3r, -u3i) / 2 ** 36]
    return rec, bd, root, cen


# ---------------- generator ----------------
def cands(p, G):
    """combinations (c5a, c5b, c6a, c6b) at scale 2^p"""
    one = 1 << p
    out = [(one, 0, 0, 0), (0, 0, one, 0)]
    for j in (3, 2, 0, 1):
        a = complex(*G.R5[5 + j][:2]); b = complex(*G.R6[5 + j][:2])
        if abs(b) > 0 and abs(a) > 0:
            lam = quot(a, b)                 # E = R5 - lam R6 kills slope j at the centre
            if size(lam) <= 1:
                out.append((one, 0, int(round(-lam.real * one)), int(round(-lam.imag * one))))
            else:
                il = quot(1.0, lam)
                out.append((int(round(il.real * one)), int(round(il.imag * one)), -one, 0))
    return out


class Gen:
    def __init__(self, p, bd, cen, maxnodes=10 ** 6, maxdepth=80):
        self.p, self.bd, self.cen = p, bd, cen
        self.stats = Counter(); self.nodes = 0; self.maxnodes = maxnodes; self.maxdepth = maxdepth; self.fail = 0

    def ld_of(self, k, G=None, c=(0, 0, 0, 0)):
        if G is None:
            return (k,) + (0,) * 22
        return (k,) + tuple(G.s) + tuple(c) + (G.D2, G.D3)

    look = True
    wc = _os.environ.get('E5_WC', '1') == '1'

    def contrib_sum(self, bx, c):
        p, bd = self.p, self.bd
        if emptyB(bx) or outR(bd, bx):
            return 0.0
        G = prog(p, bd, bx, None, choose=self.cen)
        if not G.ok:
            return 1e30
        E = comb(p, G, c)
        return float(sum(bndF(E[5 + j]) * G.D[j] for j in range(4)))

    W3BIG = 64

    def locarea(self, bx):
        """best LOC area ratio over the candidates (0 if the box is closed by a cheap test)"""
        p, bd = self.p, self.bd
        if emptyB(bx) or outR(bd, bx):
            return 0.0
        G = prog(p, bd, bx, None, choose=self.cen)
        if not G.ok:
            return 1.0
        if outP(bd, G):
            return 0.0
        a0 = (bx[9] - bx[8] + 1) * (bx[11] - bx[10] + 1)
        best = 1.0
        for c in cands(p, G):
            E = comb(p, G, c)
            if noz(p, G, E):
                return 0.0
            nb_ = locBox(p, bx, G, E)
            if nb_ is None:
                continue
            if emptyB(nb_):
                return 0.0
            best = min(best, (nb_[9] - nb_[8] + 1) * (nb_[11] - nb_[10] + 1) / a0)
        return best

    def s4rel(self, bx):
        """best relative W3-slope radius over the candidates (inf if the program is invalid)"""
        p, bd = self.p, self.bd
        if emptyB(bx) or outR(bd, bx):
            return 0.0
        G = prog(p, bd, bx, None, choose=self.cen)
        if not G.ok:
            return float('inf')
        best = float('inf')
        for c in cands(p, G)[:2]:
            E = comb(p, G, c)
            lc = max(lcF(E[8]), 1)
            best = min(best, E[8][2] / lc)
        return best

    def locsplit(self, bx, G):
        """W3-big phase: split W3 if that halves the W3-slope radius better than any (x2, x3, rho) split; else split the
        (x2, x3, rho) coordinate with the largest LOC contribution of the best LOC candidate"""
        p = self.p
        r0 = self.s4rel(bx)
        if r0 > 0.25:
            iw = 4 if bx[9] - bx[8] >= bx[11] - bx[10] else 5
            mw = (bx[2 * iw] + bx[2 * iw + 1]) // 2
            rw = max(self.s4rel(setHi(bx, iw, mw)), self.s4rel(setLo(bx, iw, mw)))
            ir = 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3
            mr = (bx[2 * ir] + bx[2 * ir + 1]) // 2
            rr = max(self.s4rel(setHi(bx, ir, mr)), self.s4rel(setLo(bx, ir, mr)))
            mx = (bx[0] + bx[1]) // 2
            rx = max(self.s4rel(setHi(bx, 0, mx)), self.s4rel(setLo(bx, 0, mx)))
            if rw < 0.8 * min(rr, rx):
                self.stats['WSPLIT'] += 1
                return iw
        bestc = None
        for c in cands(p, G):
            E = comb(p, G, c)
            if not finvOK(E[8]):
                continue
            q = [bndF(E[5 + j]) * G.D[j] for j in range(3)]
            lc = lcF(E[8]) - E[8][2]
            key = sum(q) / lc
            if bestc is None or key < bestc[0]:
                bestc = (key, q)
        if bestc is None:
            rmax = max(abs(bx[4]), abs(bx[5]), abs(bx[6]), abs(bx[7]))
            hr = max(bx[5] - bx[4], bx[7] - bx[6]) / 2
            tmin = max(bx[2] - bx[1], 1)
            dH = 8 * rmax * hr / tmin
            dt = (bx[1] - bx[0]) / 2 + (bx[3] - bx[2]) / 2
            self.stats['NOINV'] += 1
            j = 2 if dH >= dt else (0 if bx[1] - bx[0] >= bx[3] - bx[2] else 1)
        else:
            q = bestc[1]
            j = max(range(3), key=lambda jj: q[jj])
        if j == 2:
            return 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3
        return j

    def lookloc(self, bx, i0):
        opts = [0, 1, 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3]
        best = None
        for i in opts:
            if bx[2 * i + 1] - bx[2 * i] < 2:
                continue
            m = (bx[2 * i] + bx[2 * i + 1]) // 2
            r = max(self.locarea(setHi(bx, i, m)), self.locarea(setLo(bx, i, m)))
            key = (r, -(bx[2 * i + 1] - bx[2 * i]) / self.rootw[i])
            if best is None or key < best[0]:
                best = (key, i)
        return i0 if best is None else best[1]

    def lookahead(self, bx, i0, c):
        opts = [0, 1, 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3, 4 if bx[9] - bx[8] >= bx[11] - bx[10] else 5]
        best = None
        for i in opts:
            if bx[2 * i + 1] - bx[2 * i] < 2:
                continue
            m = (bx[2 * i] + bx[2 * i + 1]) // 2
            r = max(self.contrib_sum(setHi(bx, i, m), c), self.contrib_sum(setLo(bx, i, m), c))
            if best is None or r < best[0]:
                best = (r, i)
        return i0 if best is None else best[1]

    def run(self, bx, depth=0):
        self.nodes += 1
        p, bd = self.p, self.bd
        if self.nodes > self.maxnodes:
            raise RuntimeError('node budget')
        if emptyB(bx):
            self.stats['EMPTY'] += 1; return ('L', self.ld_of(1))
        if outR(bd, bx):
            self.stats['OUTR'] += 1; return ('L', self.ld_of(0))
        D2q = isqrt_up(hw(bx[4], bx[5]) ** 2 + hw(bx[6], bx[7]) ** 2); D3q = isqrt_up(hw(bx[8], bx[9]) ** 2 + hw(bx[10], bx[11]) ** 2)
        if outW(p, bd, bx, D2q, D3q):
            self.stats['OUTW'] += 1
            return ('L', (5,) + (0,) * 20 + (D2q, D3q))
        if self.wc:
            nbw = wcBox(p, bd, bx, D2q)
            if nbw is not None:
                a0 = (bx[9] - bx[8] + 1) * (bx[11] - bx[10] + 1)
                a1 = 0 if emptyB(nbw) else (nbw[9] - nbw[8] + 1) * (nbw[11] - nbw[10] + 1)
                if a1 <= 0.7 * a0:
                    self.stats['WC'] += 1
                    return ('W', D2q, self.run(nbw, depth + 1))
        okH, Hh = honly(p, bx, D2q)
        if okH:
            s = bd[0]; a, b, r = Hh[4]
            cre = (bx[8] + bx[9]) // 2 + a; cim = (bx[10] + bx[11]) // 2 + b
            far = (cre - s[1] > s[5] or s[0] - cre > s[5] or cim - s[3] > s[5] or s[2] - cim > s[5])
            wide = max(bx[9] - bx[8], bx[11] - bx[10]) > 4 * r
            if far and wide:
                i = 4 if bx[9] - bx[8] >= bx[11] - bx[10] else 5
                m = (bx[2 * i] + bx[2 * i + 1]) // 2
                self.stats['SPLITW%d' % i] += 1
                return ('S', i, m, self.run(setHi(bx, i, m), depth + 1), self.run(setLo(bx, i, m), depth + 1))
        G = prog(p, bd, bx, None, choose=self.cen)
        if depth > self.maxdepth:
            self.fail += 1; self.stats['FAIL'] += 1; return ('L', self.ld_of(9))
        if G.ok:
            if outP(bd, G):
                self.stats['OUTP'] += 1; return ('L', self.ld_of(2, G))
            best = None
            for c in cands(p, G):
                E = comb(p, G, c)
                if noz(p, G, E):
                    self.stats['NOZ'] += 1; return ('L', self.ld_of(3, G, c))
                lc = max(lcF(E[0]) - E[0][2], 1)
                contrib = [bndF(E[5 + j]) * G.D[j] for j in range(4)]
                ratio = sum(contrib) / (lc * (1 << p))
                if best is None or ratio < best[0]:
                    best = (ratio, contrib, c)
            if inP(bd, bx, G):
                self.stats['IN'] += 1; return ('L', self.ld_of(4, G))
            # LOC
            area0 = (bx[9] - bx[8] + 1) * (bx[11] - bx[10] + 1)
            bestloc = None
            for c in cands(p, G):
                E = comb(p, G, c)
                nbx = locBox(p, bx, G, E)
                if nbx is None:
                    continue
                if emptyB(nbx):
                    bestloc = (0, nbx, c); break
                area = (nbx[9] - nbx[8] + 1) * (nbx[11] - nbx[10] + 1)
                if bestloc is None or area < bestloc[0]:
                    bestloc = (area, nbx, c)
            if bestloc is not None and bestloc[0] <= 0.7 * area0:
                self.stats['LOC'] += 1
                ld = self.ld_of(5, G, bestloc[2])
                return ('C', ld, self.run(bestloc[1], depth + 1))
            contrib = best[1]
            j = max(range(4), key=lambda jj: contrib[jj])
            if j == 3 and bestloc is None:
                # W3 slope not invertible: tighten it by splitting rho (H range) or x2 / x3 (t range)
                rmax = max(abs(bx[4]), abs(bx[5]), abs(bx[6]), abs(bx[7]))
                hr = max(bx[5] - bx[4], bx[7] - bx[6]) / 2
                tmin = max(bx[2] - bx[1], 1)
                dH = 8 * rmax * hr / tmin
                dt = (bx[1] - bx[0]) / 2 + (bx[3] - bx[2]) / 2
                self.stats['NOINV'] += 1
                if dH >= dt:
                    j = 2
                else:
                    j = 0 if bx[1] - bx[0] >= bx[3] - bx[2] else 1
        else:
            j = None
        # split
        if j is None:
            # program invalid on this box: split what drives the W2 range (rho via H = 4 rho^2 / t, or W3)
            rmax = max(abs(bx[4]), abs(bx[5]), abs(bx[6]), abs(bx[7]))
            hr = max(bx[5] - bx[4], bx[7] - bx[6]) / 2
            tmin = max(bx[2] - bx[1], 1)
            dH = 8 * rmax * hr / tmin + 4 * hr * hr / tmin
            dW = max(bx[9] - bx[8], bx[11] - bx[10]) / 2
            dX = max(bx[1] - bx[0], bx[3] - bx[2]) / 2
            if dH >= dW and dH >= dX:
                i = 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3
            elif dW >= dX:
                i = 4 if bx[9] - bx[8] >= bx[11] - bx[10] else 5
            else:
                i = 0 if bx[1] - bx[0] >= bx[3] - bx[2] else 1
        elif j == 0:
            i = 0
        elif j == 1:
            i = 1
        elif j == 2:
            i = 2 if bx[5] - bx[4] >= bx[7] - bx[6] else 3
        else:
            i = 4 if bx[9] - bx[8] >= bx[11] - bx[10] else 5
        if G.ok and self.look:
            w3area = (bx[9] - bx[8]) * (bx[11] - bx[10])
            if w3area * self.W3BIG > self.w3root:
                i = self.locsplit(bx, G)
        m = (bx[2 * i] + bx[2 * i + 1]) // 2
        self.stats['SPLIT%d' % i] += 1
        return ('S', i, m, self.run(setHi(bx, i, m), depth + 1), self.run(setLo(bx, i, m), depth + 1))


def count_leaves(t):
    if t[0] == 'L':
        return 1
    if t[0] == 'S':
        return count_leaves(t[3]) + count_leaves(t[4])
    return count_leaves(t[2])


def main():
    table, name = sys.argv[1], sys.argv[2]
    p = int(sys.argv[3]) if len(sys.argv) > 3 else 48
    maxn = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
    rec, bd, root, cen = load_box(table, name, p)
    g = Gen(p, bd, cen, maxnodes=maxn)
    g.rootw = [max(root[2 * i + 1] - root[2 * i], 1) for i in range(6)]
    g.w3root = (root[9] - root[8]) * (root[11] - root[10])
    t0 = time.time()
    try:
        t = g.run(root)
    except RuntimeError as e:
        print(name, 'ABORT', e, dict(g.stats), flush=True)
        return
    t1 = time.time()
    ok = chkFT(p, bd, root, t)
    t2 = time.time()
    print('%s p %d leaves %d nodes %d %s fail %d recheck %s gen %.1fs chk %.1fs' %
          (name, p, count_leaves(t), g.nodes, dict(g.stats), g.fail, ok, t1 - t0, t2 - t1), flush=True)


if __name__ == '__main__':
    main()
