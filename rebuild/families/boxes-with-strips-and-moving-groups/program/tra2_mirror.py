"""tra2_mirror.py: the same integers as TRA1/Core.lean, T2.lean and Drv.lean, operation by operation (Nat.sub truncates, >> floors, // floors, x // 0 = 0)."""
import sys
from tra1_mirror import (nsub, ndiv, absN, modub, cb_up, cb_lo2, cb_nz, cb_notNonnegReal, distInf, isqrt_ceil,
                         E3Ops, e3_sc, e3_gen, e3_norm, DTOps, BOT, ev, npow, lean_ex)

# ---------- Pt ----------
PT0 = (0, 0, 0, 0)
def pt_add(a, b):
    rp = a[0] + b[0]; rq = a[1] + b[1]; ip = a[2] + b[2]; iq = a[3] + b[3]
    return (nsub(rp, rq), nsub(rq, rp), nsub(ip, iq), nsub(iq, ip))
def pt_neg(a): return (a[1], a[0], a[3], a[2])
def pt_sub(a, b): return pt_add(a, pt_neg(b))
def pt_conj(a): return (a[0], a[1], a[3], a[2])
def pt_mul(P, a, b):
    ap, aq, bp, bq = a; cp, cq, dp, dq = b
    rp = ap * cp + aq * cq + (bp * dq + bq * dp)
    rq = ap * cq + aq * cp + (bp * dp + bq * dq)
    ip = ap * dp + aq * dq + (bp * cp + bq * cq)
    iq = ap * dq + aq * dp + (bp * cq + bq * cp)
    rp_ = rp >> P; rq_ = rq >> P; ip_ = ip >> P; iq_ = iq >> P
    return (nsub(rp_, rq_), nsub(rq_, rp_), nsub(ip_, iq_), nsub(iq_, ip_))
def pt_mod(a): return modub(a[0], a[1], a[2], a[3])
def pt_inv(P, a):
    x = nsub(a[0], a[1]); x_ = nsub(a[1], a[0]); y = nsub(a[2], a[3]); y_ = nsub(a[3], a[2])
    ax = x + x_; ay = y + y_; X = ax * ax + ay * ay
    S = 1 << (P + P)
    return (ndiv(S * x, X), ndiv(S * x_, X), ndiv(S * y_, X), ndiv(S * y, X))
def pt_ofNat(P, n): return (n << P, 0, 0, 0)
def pt_smul(k, a): return (k * a[0], k * a[1], k * a[2], k * a[3])

def cdivP(P, a): return (a >> P) + 1

def lsAdd(a, b):
    out = []; i = 0
    while i < len(a) and i < len(b): out.append(pt_add(a[i], b[i])); i += 1
    return out + (b[i:] if i >= len(a) else a[i:])
def lsNeg(a): return [pt_neg(x) for x in a]
def lsMul(P, cf, cg, a, b):
    out = []; n = max(len(a), len(b))
    for i in range(n):
        x = a[i] if i < len(a) else PT0
        y = b[i] if i < len(b) else PT0
        out.append(pt_add(pt_mul(P, cf, y), pt_mul(P, cg, x)))
    return out
def lsScale(P, k, a): return [pt_mul(P, k, x) for x in a]
def lsBound(a, ds):
    s = 0
    for x, d in zip(a, ds): s += pt_mod(x) * d
    return s

def supS(P, D, f): return cdivP(P, lsBound(f[3], D[2]))
def rnd(P, D):
    dx, dy, ds = D
    return 2 + (cdivP(P, 4 * (dx + dy + sum(ds))) + cdivP(P, cdivP(P, 6 * dx) * dx + cdivP(P, 8 * dx) * dy + cdivP(P, 6 * dy) * dy))


