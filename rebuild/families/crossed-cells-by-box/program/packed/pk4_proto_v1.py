import random
import sys
SC = 1 << 80
KO = 1 << 255
KSC = SC
K = 4
W = [0, 1, 3, 7]
PAIRS = [(s, t) for t in range(K) for s in range(t + 1)]
QPOS = {p: W[p[0]] + W[p[1]] for p in PAIRS}
CPOS = {(u, s, t): 15 * u + QPOS[s, t] for u in range(K) for s, t in PAIRS}
DPOS = {(u, v, s, t): 60 * u + 15 * v + QPOS[s, t] for u in range(K) for v in range(K) for s, t in PAIRS}
assert len(set(QPOS.values())) == 10 and len(set(CPOS.values())) == 40 and (len(set(DPOS.values())) == 160)

def KP(p):
    return 1 << 256 * p
OL = sum((KP(w) for w in W))
OQ = sum((KP(QPOS[p]) for p in PAIRS))
OC = sum((KP(v) for v in CPOS.values()))
OD = sum((KP(v) for v in DPOS.values()))
OL15 = sum((KP(15 * u) for u in range(K)))
OL60 = sum((KP(60 * u) for u in range(K)))
OQ60 = sum((KP(60 * s + 15 * t) for s, t in PAIRS))
OOL, OOQ, OOC, OOD = (KO * OL, KO * OQ, KO * OC, KO * OD)
M80L, M80Q, M80C, M80D = ((KSC - 1) * OL, (KSC - 1) * OQ, (KSC - 1) * OC, (KSC - 1) * OD)

def ceil_div(a, b):
    return -(-a // b)

class T4:
    __slots__ = ('c', 'l', 'Q', 'C', 'D', 'e')

    def __init__(self, c, l, Q, C, D, e):
        self.c, self.l, self.Q, self.C, self.D, self.e = (c, list(l), dict(Q), dict(C), dict(D), e)

def zQ():
    return {p: 0 for p in PAIRS}

def t4const(x):
    return T4(x, [0] * K, zQ(), {k: 0 for k in CPOS}, {k: 0 for k in DPOS}, 0)

def t4ofTM2(c, l, Q, e):
    return T4(c, l, Q, {k: 0 for k in CPOS}, {k: 0 for k in DPOS}, e)

def t4add(a, b):
    return T4(a.c + b.c, [a.l[t] + b.l[t] for t in range(K)], {p: a.Q[p] + b.Q[p] for p in PAIRS}, {k: a.C[k] + b.C[k] for k in CPOS}, {k: a.D[k] + b.D[k] for k in DPOS}, a.e + b.e)

def t4neg(a):
    return T4(-a.c, [-x for x in a.l], {p: -a.Q[p] for p in PAIRS}, {k: -a.C[k] for k in CPOS}, {k: -a.D[k] for k in DPOS}, a.e)

def linmag(l, h):
    return sum((abs(l[t]) * h[t] for t in range(K)))

def qmagF(f, h):
    return sum((sum((abs(f(s, t)) * h[s] for s in range(t + 1))) * h[t] for t in range(K)))

def cmag(C, h):
    return sum((h[u] * qmagF(lambda s, t, u=u: C[u, s, t], h) for u in range(K)))

def dmag(D, h):
    return sum((h[u] * sum((h[v] * qmagF(lambda s, t, u=u, v=v: D[u, v, s, t], h) for v in range(K))) for u in range(K)))

def hsum(h):
    return sum((ceil_div(h[t], SC) + 1 for t in range(K)))

def qsum(h):
    return sum((sum((ceil_div(h[s] * h[t], SC * SC) + 1 for s in range(t + 1))) for t in range(K)))

def csum(h):
    return ceil_div(sum(h) * qsum(h), SC)

def dsum(h):
    return ceil_div(sum(h) * sum(h) * qsum(h), SC * SC)

def t4la(a, h):
    return ceil_div(linmag(a.l, h), SC)

def t4qa(a, h):
    return ceil_div(qmagF(lambda s, t: a.Q[s, t], h), SC * SC)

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
    c = a.c * b.c // SC
    l = [(a.c * b.l[t] + b.c * a.l[t]) // SC for t in range(K)]
    Q = {(s, t): (a.c * b.Q[s, t] + b.c * a.Q[s, t] + lprod(a.l, b.l, s, t)) // SC for s, t in PAIRS}
    C = {(u, s, t): (a.c * b.C[u, s, t] + b.c * a.C[u, s, t] + a.l[u] * b.Q[s, t] + b.l[u] * a.Q[s, t]) // SC for u, s, t in CPOS}
    D = {(u, v, s, t): (a.c * b.D[u, v, s, t] + b.c * a.D[u, v, s, t] + a.l[u] * b.C[v, s, t] + b.l[u] * a.C[v, s, t] + (a.Q[u, v] * b.Q[s, t] if u <= v else 0)) // SC for u, v, s, t in DPOS}
    la, qa, ca = (t4la(a, h), t4qa(a, h), t4ca(a, h))
    lb, qb, cb = (t4la(b, h), t4qa(b, h), t4ca(b, h))
    e = ceil_div(abs(a.c) * b.e + abs(b.c) * a.e + (t4M(a, h) + a.e) * (t4M(b, h) + b.e) - (la * lb + la * qb + la * cb + qa * lb + qa * qb + ca * lb), SC) + 1 + hsum(h) + qsum(h) + csum(h) + dsum(h)
    return T4(c, l, Q, C, D, e)
