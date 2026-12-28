"""tk_mirror.py: the same integers as TRA1/TK.lean (Taylor models of order K in two box variables).
TK = (co, ls, e): co = list of blocks, block d = coefficients of X^(d-j) Y^j (j <= d; entries beyond d ignored)."""
import sys
from tra2_mirror import pt_add, pt_neg, pt_mul, pt_mod, pt_inv, pt_ofNat, pt_conj, cdivP, lsAdd, lsNeg, lsMul, lsBound
from tra1_mirror import cb_up

PT0 = (0, 0, 0, 0)


def pt_mulX(a, b):
    rp = a[0] * b[0] + a[1] * b[1] + (a[2] * b[3] + a[3] * b[2])
    rq = a[0] * b[1] + a[1] * b[0] + (a[2] * b[2] + a[3] * b[3])
    ip = a[0] * b[2] + a[1] * b[3] + (a[2] * b[0] + a[3] * b[1])
    iq = a[0] * b[3] + a[1] * b[2] + (a[2] * b[1] + a[3] * b[0])
    return (max(rp - rq, 0), max(rq - rp, 0), max(ip - iq, 0), max(iq - ip, 0))


def pt_shr(P, a):
    rp, rq, ip, iq = a[0] >> P, a[1] >> P, a[2] >> P, a[3] >> P
    return (max(rp - rq, 0), max(rq - rp, 0), max(ip - iq, 0), max(iq - ip, 0))


def takeN(n, A): return list(A[:n])


def cutCo(d, F): return [takeN(d + 1 + i, A) for i, A in enumerate(F)]


def coAdd(F, G):
    out = [lsAdd(A, B) for A, B in zip(F, G)]
    return out + [list(x) for x in (F[len(G):] if len(F) > len(G) else G[len(F):])]


def coNeg(F): return [lsNeg(A) for A in F]


def scaleX(a, B): return [pt_mulX(a, b) for b in B]


def convX(A, B):
    # Lean: convX (a :: as) (b :: bs) = mulX a b :: lsAdd (scaleX a bs) (convX as (b :: bs))
    if not A or not B: return []
    a, b = A[0], B[0]
    return [pt_mulX(a, b)] + lsAdd(scaleX(a, B[1:]), convX(A[1:], B))


def blkRowX(A, L, Bs):
    out = []
    for B in Bs:
        if L == 0: break
        out.append(convX(A, B)); L -= 1
    return out


def gMulX(L, F, G):
    if L == 0 or not F: return []
    return coAdd(blkRowX(F[0], L, G), [[]] + gMulX(L - 1, F[1:], G))


def rowShr(P, A): return [pt_shr(P, a) for a in A]


def coShr(P, F): return [rowShr(P, A) for A in F]


def _sshr(v, P): return v >> P if v >= 0 else -((-v) >> P)    # Pt.shr on a canonical component: toward zero


def _canon(re, im): return (re if re > 0 else 0, -re if re < 0 else 0, im if im > 0 else 0, -im if im < 0 else 0)


def gMulShr_fast(P, L, F, G):
    """== coShr P (gMulX L F G) for canonical inputs (same block list shape, same values), with signed-integer accumulation.
    Shape of gMulX: length(L, i) = 0 if L = 0 or i >= m else max(min(L, n), 1 + length(L - 1, i + 1)); block p has
    max over contributions A_i * B_j (i + j = p, j < L - i, both nonempty) of |A_i| + |B_j| - 1 entries."""
    m, n = len(F), len(G)
    def length(Lr, i):
        return 0 if (Lr == 0 or i >= m) else max(min(Lr, n), 1 + length(Lr - 1, i + 1))
    tot = length(L, 0)
    Fs = [[(a[0] - a[1], a[2] - a[3]) for a in A] for A in F]
    Gs = [[(b[0] - b[1], b[2] - b[3]) for b in B] for B in G]
    sre = [[] for _ in range(tot)]; sim = [[] for _ in range(tot)]
    for i in range(min(m, L)):
        A = Fs[i]
        if not A: continue
        for j in range(min(L - i, n)):
            B = Gs[j]
            if not B: continue
            p = i + j
            size = len(A) + len(B) - 1
            R = sre[p]; I = sim[p]
            if len(R) < size:
                R.extend([0] * (size - len(R))); I.extend([0] * (size - len(I)))
            for a, (ar, ai) in enumerate(A):
                for b, (br, bi) in enumerate(B):
                    R[a + b] += ar * br - ai * bi
                    I[a + b] += ar * bi + ai * br
    return [[_canon(_sshr(r, P), _sshr(q, P)) for r, q in zip(sre[p], sim[p])] for p in range(tot)]


def dmax(D): return D[1] if D[0] <= D[1] else D[0]


def wpow(P, dl, n, v):
    for _ in range(n): v = cdivP(P, v * dl)
    return v


def modSum(n, A): return sum(pt_mod(a) for a in A[:n + 1])


def normsG(P, dl, d, F): return [wpow(P, dl, d + i, modSum(d + i, A)) for i, A in enumerate(F)]


def dropSum(k, a, b):
    s = 0
    for x in a:
        s += x * sum(b[k:]); k = max(k - 1, 0)
    return s


def cen(f):
    co = f[0]
    return co[0][0] if co and co[0] else PT0


def norms(P, D, f): return normsG(P, dmax(D), 0, f[0])


def supS(P, D, f): return cdivP(P, lsBound(f[1], D[2]))


def rndCo(P, dl, K):
    s = 2
    for n in range(K): s += wpow(P, dl, n + 1, 2 * (n + 2))
    return s


def rndK(P, K, D): return rndCo(P, dmax(D), K) + cdivP(P, 4 * sum(D[2]))


def tk_add(f, g): return (coAdd(f[0], g[0]), lsAdd(f[1], g[1]), f[2] + g[2])


def tk_neg(f): return (coNeg(f[0]), lsNeg(f[1]), f[2])


def tk_sub(f, g): return tk_add(f, tk_neg(g))


def tk_ofPt(c): return ([[c]], [], 0)


def tk_cst(P, b, n):
    v = n << P
    return tk_ofPt((0, v, 0, 0) if b else (v, 0, 0, 0))


def tk_mul(P, K, D, f, g):
    sf = norms(P, D, f); sg = norms(P, D, g)
    aS = supS(P, D, f); bS = supS(P, D, g)
    aN = sum(sf[1:]); bN = sum(sg[1:])
    dropped = (dropSum(K + 1, sf, sg) + aN * bS) + (aS * bN + aS * bS)
    supf = sum(sf) + aS + f[2]
    supg = sum(sg) + bS
    co = gMulShr_fast(P, K + 1, cutCo(0, f[0]), cutCo(0, g[0])) if FAST[0] else coShr(P, gMulX(K + 1, cutCo(0, f[0]), cutCo(0, g[0])))
    return (co, lsMul(P, cen(f), cen(g), f[1], g[1]), cdivP(P, dropped + supf * g[2] + supg * f[2]) + rndK(P, K, D))


FAST = [True]    # gMulShr_fast (checked equal to coShr (gMulX ..) by _fasttest)


def cbRad(P, D, f): return sum(norms(P, D, f)[1:]) + supS(P, D, f) + f[2]


def tk_toCB(P, D, f):
    c = cen(f)
    return (c[0], c[1], c[2], c[3], cbRad(P, D, f))


def noE(f): return (f[0], f[1], 0)


def nbits(fuel, n):
    c = 0
    while fuel > 0 and n > 0:
        c += 1; n >>= 1; fuel -= 1
    return c


def newton(P, K, D, g, n, u):
    one = tk_cst(P, False, 1)
    for _ in range(n):
        u = noE(tk_add(u, tk_mul(P, K, D, u, tk_sub(one, tk_mul(P, K, D, g, u)))))
    return u


def invCand(P, K, D, g): return noE(newton(P, K, D, g, nbits(K, K), tk_ofPt(pt_inv(P, cen(g)))))


def tk_inv(P, K, D, g):
    u = invCand(P, K, D, g)
    dm = tk_sub(tk_cst(P, False, 1), tk_mul(P, K, D, g, u))
    d = cb_up(tk_toCB(P, D, dm))
    one = 1 << P
    if not d < one: return None
    return (u[0], u[1], (cb_up(tk_toCB(P, D, u)) * d) // (one - d) + 1)


def tk_dropTo(P, D, f, k): return (f[0], f[1][:k], f[2] + cdivP(P, lsBound(f[1][k:], D[2][k:])))


# ---------------------------------------------------------------- exact semantics (Fractions) for the self-test
from fractions import Fraction as Fr


def tk_ballAt(cT, rad): return (cT[0], cT[1], cT[2] + rad)
