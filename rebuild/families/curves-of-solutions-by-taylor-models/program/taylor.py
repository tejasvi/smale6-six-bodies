"""taylor.py: Taylor models in one real variable with whole numbers, operation by operation as the Lean library of the proof computes them
(same order, same divisions rounded up, same shifts), so a number written here is the one the kernel finds.
A ball is (re, im, r) in units of 2^-256, with its size m; a model is a list of such balls (the coefficients) and a rest r."""
ONEN = 1 << 256


def fdn(n):
    return n >> 256


def cdiv(x, d):
    return (x + d - 1) // d


# ---- balls (HUTMBall) ----
def mag(b):
    return abs(b[0]) + abs(b[1]) + b[2]


def cb_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def pmul(a, b, ma, mb):
    return (fdn(a[0] * b[0] - a[1] * b[1]), fdn(a[0] * b[1] + a[1] * b[0]), cdiv(ma * b[2] + a[2] * mb, ONEN) + 2)


def cb_smul(c, a):
    return (c * a[0], c * a[1], abs(c) * a[2])


def mkm(b):                       # CBm.mk'
    return (b, mag(b))


ZERO_TM = ([], 0)
ONE_TM = ([mkm((ONEN, 0, 0))], 0)


# ---- core (HUTMCore) ----
def addL(xs, ys):
    out = []
    i = 0
    while i < len(xs) and i < len(ys):
        out.append(mkm(cb_add(xs[i][0], ys[i][0]))); i += 1
    return out + list(xs[i:]) + list(ys[i:])


def scaleL(x, ys):
    return [mkm(pmul(x[0], y[0], x[1], y[1])) for y in ys]


def mulT(n, xs, ys):
    if n == 0 or not xs or not ys:
        return []
    x = xs[0]; y0 = ys[0]
    head = mkm(pmul(x[0], y0[0], x[1], y0[1]))
    return [head] + addL(scaleL(x, ys[1:][:n - 1]), mulT(n - 1, xs[1:], ys))


def tailN(tp, n, ns, p):
    # Lean: | _, [], _ => 0 | 0, b :: ns, p => b * tp[p] + tailN 0 ns (p+1) | n+1, _ :: ns, p => tailN n ns (p+1)
    s = 0
    while ns:
        if n == 0:
            s += ns[0] * (tp[p] if p < len(tp) else 0)
        else:
            n -= 1
        ns = ns[1:]; p += 1
    return s


def dsN(tp, n, ms, ns, p):
    s = 0
    for m in ms:
        s += m * tailN(tp, n, ns, p)
        n = n - 1 if n > 0 else 0
        p += 1
    return s


def mags(xs):
    return [x[1] for x in xs]


def nrm(tp, xs):
    return cdiv(tailN(tp, 0, mags(xs), 0), ONEN)


def tm_add(A, B):
    return (addL(A[0], B[0]), A[1] + B[1])


def tm_smul(c, A):
    return ([mkm(cb_smul(c, x[0])) for x in A[0]], abs(c) * A[1])


def tm_mul(n, tp, A, B):
    return (mulT(n, A[0], B[0]),
            cdiv(dsN(tp, n, mags(A[0]), mags(B[0]), 0), ONEN * ONEN)
            + cdiv(A[1] * nrm(tp, B[0]) + nrm(tp, A[0]) * B[1] + A[1] * B[1], ONEN))


def trunc(n, tp, bs):
    return (bs[:n], cdiv(tailN(tp, n, mags(bs), 0), ONEN))


# ---- evaluation (HUTMEval) ----
def dig(k, i):
    return k // (256 ** i) % 256


def exD(k, j, i):
    d = dig(k, i)
    return (d - 1 if d > 0 else 0) if i == j else d


def tent(tbl, i, a):
    if i < len(tbl) and a < len(tbl[i]):
        return tbl[i][a]
    return ZERO_TM


def prodTM(n, tp, tbl, ex):
    acc = None
    for i in range(12):
        e = ex(i)
        if acc is None:
            if e != 0:
                acc = tent(tbl, i, e)
        else:
            if e != 0:
                acc = tm_mul(n, tp, acc, tent(tbl, i, e))
    return acc if acc is not None else ONE_TM


def termTM(n, tp, tbl, t):
    k, c = t
    return tm_smul(c, prodTM(n, tp, tbl, lambda i: dig(k, i)))


def chunkTM(n, tp, tbl, f):
    acc = ZERO_TM
    for t in reversed(f):
        acc = tm_add(termTM(n, tp, tbl, t), acc)
    return acc


def termTMD(n, tp, tbl, j, t):
    k, c = t
    d = dig(k, j)
    if d == 0:
        return ZERO_TM
    return tm_smul(c * d, prodTM(n, tp, tbl, lambda i: exD(k, j, i)))


def chunkTMD(n, tp, tbl, j, f):
    acc = ZERO_TM
    for t in reversed(f):
        acc = tm_add(termTMD(n, tp, tbl, j, t), acc)
    return acc


def cbsub(a, b):
    return (abs(a[0][0] - b[0][0]) + abs(a[0][1] - b[0][1]) + a[0][2] <= b[0][2]) and mag(b[0]) <= b[1]


def tmsub(A, B):
    return len(A[0]) == len(B[0]) and all(cbsub(a, b) for a, b in zip(A[0], B[0])) and A[1] <= B[1]


def digOK(D, f):
    return all(dig(k, i) <= D for k, c in f for i in range(12))


# ---- box (HUTMBoxN) ----
def upw(u, a):
    v = ONEN
    for _ in range(a):
        v = cdiv(v * u, ONEN)
    return v


def pN(UN, ex, L):
    v = ONEN
    for i in reversed(L):
        v = cdiv(upw(UN[i], ex(i)) * v, ONEN)
    return v


def bN(UN, RN, ex, L):
    # bN (i :: L) = ceil(upw(e_i) * bN L / S) + e_i * RN_i * ceil(upw(e_i - 1) * pN L / S)
    b = 0; p = ONEN
    for i in reversed(L):
        e = ex(i)
        b_new = cdiv(upw(UN[i], e) * b, ONEN) + e * RN[i] * cdiv(upw(UN[i], e - 1 if e > 0 else 0) * p, ONEN)
        p = cdiv(upw(UN[i], e) * p, ONEN)
        b = b_new
    return b


def boxN(UN, RN, j, f):
    s = 0
    for k, c in f:
        s += abs(c) * dig(k, j) * bN(UN, RN, lambda i: exD(k, j, i), list(range(12)))
    return s


# ---- Lean literal syntax ----
def lit_cbm(x):
    b, m = x
    return f'⟨⟨{b[0]}, {b[1]}, {b[2]}⟩, {m}⟩'


def lit_tm(T):
    return '⟨[' + ', '.join(lit_cbm(x) for x in T[0]) + f'], {T[1]}⟩'
