#!/usr/bin/env python3
"""pk4_proto_v1.py: arithmetic of Taylor models of order 4 with four parameters in exact integers over 2^80, equal to Lean's O3P1.TM4.CoreV1, and a
packed form of it."""
import random
import sys

SC = 1 << 80
KB = 1 << 256
KO = 1 << 255
KBIG = 1 << 255
KSC = SC
KOB = KO - KBIG // KSC
K = 4
W = [0, 1, 3, 7]
PAIRS = [(s, t) for t in range(K) for s in range(t + 1)]      # qmag row order
QPOS = {p: W[p[0]] + W[p[1]] for p in PAIRS}
CPOS = {(u, s, t): 15 * u + QPOS[(s, t)] for u in range(K) for (s, t) in PAIRS}
DPOS = {(u, v, s, t): 60 * u + 15 * v + QPOS[(s, t)] for u in range(K) for v in range(K) for (s, t) in PAIRS}
assert len(set(QPOS.values())) == 10 and len(set(CPOS.values())) == 40 and len(set(DPOS.values())) == 160


def KP(p):
    return 1 << (256 * p)


OL = sum(KP(w) for w in W)
OQ = sum(KP(QPOS[p]) for p in PAIRS)
OC = sum(KP(v) for v in CPOS.values())
OD = sum(KP(v) for v in DPOS.values())
OL15 = sum(KP(15 * u) for u in range(K))
OL60 = sum(KP(60 * u) for u in range(K))
OQ60 = sum(KP(60 * s + 15 * t) for (s, t) in PAIRS)          # positions 60 u + 15 v for u <= v
OOL, OOQ, OOC, OOD = KO * OL, KO * OQ, KO * OC, KO * OD
M80L, M80Q, M80C, M80D = (KSC - 1) * OL, (KSC - 1) * OQ, (KSC - 1) * OC, (KSC - 1) * OD
CC = KO * KO + KBIG
CL = 2 * KO * KO * OL + KBIG * OL
CQ = 2 * KO * KO * OQ + KO * KO * OL * OL + KBIG * OQ
CCC = 4 * KO * KO * OC + KBIG * OC
CCD = 4 * KO * KO * OD + KO * KO * (OQ60 * OQ) + KBIG * OD


def ceil_div(a, b):
    return -((-a) // b)


# ---------------- reference TM4 (k = 4) ----------------
class T4:
    __slots__ = ("c", "l", "Q", "C", "D", "e")

    def __init__(self, c, l, Q, C, D, e):
        self.c, self.l, self.Q, self.C, self.D, self.e = c, list(l), dict(Q), dict(C), dict(D), e


def zQ():
    return {p: 0 for p in PAIRS}


def t4const(x):
    return T4(x, [0] * K, zQ(), {k: 0 for k in CPOS}, {k: 0 for k in DPOS}, 0)


def t4ofTM2(c, l, Q, e):
    return T4(c, l, Q, {k: 0 for k in CPOS}, {k: 0 for k in DPOS}, e)


def t4add(a, b):
    return T4(a.c + b.c, [a.l[t] + b.l[t] for t in range(K)], {p: a.Q[p] + b.Q[p] for p in PAIRS},
              {k: a.C[k] + b.C[k] for k in CPOS}, {k: a.D[k] + b.D[k] for k in DPOS}, a.e + b.e)


def t4neg(a):
    return T4(-a.c, [-x for x in a.l], {p: -a.Q[p] for p in PAIRS}, {k: -a.C[k] for k in CPOS},
              {k: -a.D[k] for k in DPOS}, a.e)


def linmag(l, h):
    return sum(abs(l[t]) * h[t] for t in range(K))


def qmagF(f, h):  # f(s, t)
    return sum(sum(abs(f(s, t)) * h[s] for s in range(t + 1)) * h[t] for t in range(K))


def cmag(C, h):
    return sum(h[u] * qmagF(lambda s, t, u=u: C[(u, s, t)], h) for u in range(K))


def dmag(D, h):
    return sum(h[u] * sum(h[v] * qmagF(lambda s, t, u=u, v=v: D[(u, v, s, t)], h) for v in range(K)) for u in range(K))


def hsum(h):
    return sum(ceil_div(h[t], SC) + 1 for t in range(K))


def qsum(h):
    return sum(sum(ceil_div(h[s] * h[t], SC * SC) + 1 for s in range(t + 1)) for t in range(K))


def csum(h):
    return ceil_div(sum(h) * qsum(h), SC)


def dsum(h):
    return ceil_div(sum(h) * sum(h) * qsum(h), SC * SC)


def t4la(a, h):
    return ceil_div(linmag(a.l, h), SC)


def t4qa(a, h):
    return ceil_div(qmagF(lambda s, t: a.Q[(s, t)], h), SC * SC)


def t4ca(a, h):
    return ceil_div(cmag(a.C, h), SC ** 3)


def t4da(a, h):
    return ceil_div(dmag(a.D, h), SC ** 4)


def t4M(a, h):
    return t4la(a, h) + t4qa(a, h) + t4ca(a, h) + t4da(a, h)


def t4mag(a, h):
    return abs(a.c) + t4M(a, h) + a.e


def lprod(la, lb, s, t):
    return la[s] * lb[t] if s == t else la[s] * lb[t] + la[t] * lb[s]


def t4mul(a, b, h):
    c = (a.c * b.c) // SC
    l = [(a.c * b.l[t] + b.c * a.l[t]) // SC for t in range(K)]
    Q = {(s, t): (a.c * b.Q[(s, t)] + b.c * a.Q[(s, t)] + lprod(a.l, b.l, s, t)) // SC for (s, t) in PAIRS}
    C = {(u, s, t): (a.c * b.C[(u, s, t)] + b.c * a.C[(u, s, t)] + a.l[u] * b.Q[(s, t)] + b.l[u] * a.Q[(s, t)]) // SC
         for (u, s, t) in CPOS}
    D = {(u, v, s, t): (a.c * b.D[(u, v, s, t)] + b.c * a.D[(u, v, s, t)] + a.l[u] * b.C[(v, s, t)] + b.l[u] * a.C[(v, s, t)]
                        + (a.Q[(u, v)] * b.Q[(s, t)] if u <= v else 0)) // SC for (u, v, s, t) in DPOS}
    la, qa, ca = t4la(a, h), t4qa(a, h), t4ca(a, h)
    lb, qb, cb = t4la(b, h), t4qa(b, h), t4ca(b, h)
    e = (ceil_div(abs(a.c) * b.e + abs(b.c) * a.e + (t4M(a, h) + a.e) * (t4M(b, h) + b.e) -
                  (la * lb + la * qb + la * cb + qa * lb + qa * qb + ca * lb), SC)
         + 1 + hsum(h) + qsum(h) + csum(h) + dsum(h))
    return T4(c, l, Q, C, D, e)


# ---------------- packed P4 ----------------
class P4:
    __slots__ = ("c", "L", "Q", "C", "D", "e", "bL", "bQ", "bC", "bD", "ok")

    def __init__(self, c, L, Q, C, D, e, bL, bQ, bC, bD, ok):
        (self.c, self.L, self.Q, self.C, self.D, self.e, self.bL, self.bQ, self.bC, self.bD, self.ok) = (
            c, L, Q, C, D, e, bL, bQ, bC, bD, ok)


def kdig(Y, p):
    return (Y >> (256 * p)) % KB


def kad(x, y):
    return x - y if y <= x else y - x


def kcd(x, y):
    return (x + (y - 1)) // y


def nsub(a, b):
    return a - b if a >= b else 0


def p4const(x):
    return P4(max(KO + x, 0), OOL, OOQ, OOC, OOD, 0, 0, 0, 0, 0, abs(x) < KBIG)


def p4add(a, b):
    c = nsub(a.c + b.c, KO)
    return P4(c, nsub(a.L + b.L, OOL), nsub(a.Q + b.Q, OOQ), nsub(a.C + b.C, OOC), nsub(a.D + b.D, OOD), a.e + b.e,
              a.bL + b.bL, a.bQ + b.bQ, a.bC + b.bC, a.bD + b.bD,
              a.ok and b.ok and kad(c, KO) < KBIG and a.bL + b.bL < KBIG and a.bQ + b.bQ < KBIG and a.bC + b.bC < KBIG
              and a.bD + b.bD < KBIG)


def p4neg(a):
    return P4(nsub(2 * KO, a.c), nsub(2 * OOL, a.L), nsub(2 * OOQ, a.Q), nsub(2 * OOC, a.C), nsub(2 * OOD, a.D), a.e,
              a.bL, a.bQ, a.bC, a.bD, a.ok)


def p4sub(a, b):
    return p4add(a, p4neg(b))


def pla(h, a):
    return kcd(sum(kad(kdig(a.L, W[t]), KO) * h[t] for t in range(K)), KSC)


def qm_digits(X, base, h):
    d = lambda s, t: kad(kdig(X, base + QPOS[(s, t)]), KO)
    return sum(sum(d(s, t) * h[s] for s in range(t + 1)) * h[t] for t in range(K))


def pqa(h, a):
    return kcd(qm_digits(a.Q, 0, h), KSC * KSC)


def pca(h, a):
    return kcd(sum(h[u] * qm_digits(a.C, 15 * u, h) for u in range(K)), KSC ** 3)


def pda(h, a):
    return kcd(sum(h[u] * sum(h[v] * qm_digits(a.D, 60 * u + 15 * v, h) for v in range(K)) for u in range(K)), KSC ** 4)


def L15(a):
    return sum(kdig(a.L, W[u]) * KP(15 * u) for u in range(K))


def L60(a):
    return sum(kdig(a.L, W[u]) * KP(60 * u) for u in range(K))


def Q60(a):
    return sum(kdig(a.Q, QPOS[(s, t)]) * KP(60 * s + 15 * t) for (s, t) in PAIRS)


def pYL(a, b):
    return nsub(a.c * b.L + b.c * a.L + CL, KO * (a.L + b.L) + OOL * (a.c + b.c))


def pYQ(a, b):
    return nsub(a.c * b.Q + b.c * a.Q + a.L * b.L + CQ, KO * (a.Q + b.Q) + OOQ * (a.c + b.c) + OOL * (a.L + b.L))


def pYC(a, b):
    la, lb = L15(a), L15(b)
    return nsub(a.c * b.C + b.c * a.C + la * b.Q + lb * a.Q + CCC,
                KO * (a.C + b.C) + OOC * (a.c + b.c) + KO * (la + lb) * OQ + KO * (a.Q + b.Q) * OL15)


def pYD(a, b):
    la, lb, qa = L60(a), L60(b), Q60(a)
    return nsub(a.c * b.D + b.c * a.D + la * b.C + lb * a.C + qa * b.Q + CCD,
                KO * (a.D + b.D) + OOD * (a.c + b.c) + KO * (la + lb) * OC + KO * (a.C + b.C) * OL60 + KO * qa * OQ +
                KO * b.Q * OQ60)


def pfl(Y, M80, O):
    return ((Y - (Y & M80)) >> 80) + KOB * O


def p4mul(h, hs, qs, cs, ds, a, b):
    kac, kbc = kad(a.c, KO), kad(b.c, KO)
    la, qa, ca, da = pla(h, a), pqa(h, a), pca(h, a), pda(h, a)
    lb, qb, cb, db = pla(h, b), pqa(h, b), pca(h, b), pda(h, b)
    c = (nsub(a.c * b.c + CC, KO * (a.c + b.c))) // KSC + KOB
    X = kac * b.e + kbc * a.e + (la + qa + ca + da + a.e) * (lb + qb + cb + db + b.e)
    Y = la * lb + la * qb + la * cb + qa * lb + qa * qb + ca * lb
    e = kcd(nsub(X, Y), KSC) + 1 + hs + qs + cs + ds
    g1 = kac * kbc
    g2 = kac * b.bL + kbc * a.bL
    g3 = kac * b.bQ + kbc * a.bQ + 2 * (a.bL * b.bL)
    g4 = kac * b.bC + kbc * a.bC + a.bL * b.bQ + b.bL * a.bQ
    g5 = kac * b.bD + kbc * a.bD + a.bL * b.bC + b.bL * a.bC + a.bQ * b.bQ
    ok = a.ok and b.ok and g1 < KBIG and g2 < KBIG and g3 < KBIG and g4 < KBIG and g5 < KBIG
    return P4(c, pfl(pYL(a, b), M80L, OL), pfl(pYQ(a, b), M80Q, OQ), pfl(pYC(a, b), M80C, OC), pfl(pYD(a, b), M80D, OD), e,
              g2 // KSC + 1, g3 // KSC + 1, g4 // KSC + 1, g5 // KSC + 1, ok)


def p4mag(h, a):
    return kad(a.c, KO) + pla(h, a) + pqa(h, a) + pca(h, a) + pda(h, a) + a.e


def relp(x, a):
    if x.c != a.c + KO:
        return "c"
    if x.L != sum((a.l[t] + KO) * KP(W[t]) for t in range(K)):
        return "L"
    if x.Q != sum((a.Q[p] + KO) * KP(QPOS[p]) for p in PAIRS):
        return "Q"
    if x.C != sum((a.C[k] + KO) * KP(CPOS[k]) for k in CPOS):
        return "C"
    if x.D != sum((a.D[k] + KO) * KP(DPOS[k]) for k in DPOS):
        return "D"
    if x.e != a.e:
        return "e"
    if not abs(a.c) < KBIG:
        return "bc"
    if (any(abs(v) > x.bL for v in a.l) or any(abs(a.Q[p]) > x.bQ for p in PAIRS) or any(abs(a.C[k]) > x.bC for k in CPOS)
            or any(abs(a.D[k]) > x.bD for k in DPOS)):
        return "bounds"
    if not (x.bL < KBIG and x.bQ < KBIG and x.bC < KBIG and x.bD < KBIG):
        return "bB"
    return None


def rnd_t4(rng, mag):
    r = lambda: rng.randint(-(1 << mag), 1 << mag)
    return T4(r(), [r() for _ in range(K)], {p: r() for p in PAIRS}, {k: r() for k in CPOS}, {k: r() for k in DPOS},
              rng.randint(0, 1 << (mag - 4)))


def pack_t4(a):
    return P4(a.c + KO, sum((a.l[t] + KO) * KP(W[t]) for t in range(K)), sum((a.Q[p] + KO) * KP(QPOS[p]) for p in PAIRS),
              sum((a.C[k] + KO) * KP(CPOS[k]) for k in CPOS), sum((a.D[k] + KO) * KP(DPOS[k]) for k in DPOS), a.e,
              max(abs(v) for v in a.l), max(abs(a.Q[p]) for p in PAIRS), max(abs(a.C[k]) for k in CPOS),
              max(abs(a.D[k]) for k in DPOS), True)


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 500
    rng = random.Random(seed)
    bad = 0
    okc = {"add": 0, "neg": 0, "sub": 0, "mul": 0}
    for it in range(n):
        mag = rng.choice([60, 90, 110, 118])
        h = [rng.randint(1, 1 << 75) for _ in range(K)]
        hs, qs, cs, ds = hsum(h), qsum(h), csum(h), dsum(h)
        a, b = rnd_t4(rng, mag), rnd_t4(rng, mag)
        x, y = pack_t4(a), pack_t4(b)
        assert relp(x, a) is None and relp(y, b) is None
        for name, pr, rf in (("add", p4add(x, y), t4add(a, b)), ("neg", p4neg(x), t4neg(a)),
                             ("sub", p4sub(x, y), t4add(a, t4neg(b))), ("mul", p4mul(h, hs, qs, cs, ds, x, y), t4mul(a, b, h))):
            if not pr.ok:
                continue
            okc[name] += 1
            r = relp(pr, rf)
            if r is not None:
                bad += 1
                if bad < 10:
                    print("MISMATCH", it, name, mag, r)
        if p4mag(h, x) != t4mag(a, h):
            bad += 1
            print("MAG MISMATCH", it)
        v = rng.randint(-(1 << mag), 1 << mag)
        if relp(p4const(v), t4const(v)) is not None:
            bad += 1
            print("CONST MISMATCH", it)
    print("DONE seed", seed, "n", n, "bad", bad, "ok counts", okc)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
