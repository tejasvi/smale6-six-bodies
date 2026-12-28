"""The records of pairs of solutions, second form."""
from math import isqrt
import length, complex_functions                      # the square root of a complex number with the last digits of the first run (a C library with fused multiply-add), on every machine
root = complex_functions.functions(length.fused)[1]
from rr_twin_v1 import *
from rec_twin_v1 import nzW, sq, root4
z = lambda B, j: rOf(B[j])
def frame(kd, tau, vi, pc, h, B, D):
    """rectangles over d in D: e, d25 * e (without the factor), and what is needed for d25"""
    P = aR(pc, h); P2 = mul(P, P); P3 = mul(P2, P); T = ONE if tau == 1 else neg(ONE); L = add(ONE, P2)
    vr = lambda i: ONE if i == vi else z(B, 8 + i) if i < vi else z(B, 7 + i); u = lambda i: add(z(B, 3 + i), mul(vr(i), D))
    if kd == 'C': E = add(mul(z(B, 0), T), mul(P2, u(0)))
    elif kd == 'A1': E = mul(u(0), P3)
    else: E = u(0)
    return P, P2, P3, T, L, vr, u, E
def d25(kd, F, B, v, m):
    P, P2, P3, T, L, vr, u, E = F
    if kd in ('C', 'A1'): return mul(u(1), v)
    if kd == 'B1': return mul(mul(u(1), P3), v)
    if kd == 'D1': return mul(m, add(mul(L, T), mul(P2, mul(u(1), v))))
    return mul(mul(m, add(mul(mul(z(B, 0), T), L), mul(u(1), P2))), v)
def nz25(kd, F, B):
    """a rectangle whose number is 0 exactly where d25 = 0"""
    P, P2, P3, T, L, vr, u, E = F
    if kd in ('C', 'A1', 'B1'): return u(1)
    if kd == 'D1': return add(mul(mul(L, T), E), mul(P2, u(1)))
    return add(mul(mul(z(B, 0), T), L), mul(u(1), P2))
Z0 = (0, 0, 0, 0)
def base(pc, h, B):
    P = aR(pc, h); P2 = mul(P, P); return [n for n, ok in (('posB', B[1][0] - B[1][2] > 0 and B[2][0] - B[2][2] > 0), ('p', no0(P)), ('1-p2', no0(sub(ONE, P2))), ('box', box1(pc, h))) if not ok]
def two(kd, tau, vi, pc, h, B):
    bad = base(pc, h, B)
    if bad: return None, bad
    n12 = nI(z(B, 12))[1]; dl = root4(n12 * U ** 3); F = frame(kd, tau, vi, pc, h, B, (-dl, dl, -dl, dl)); E = F[7]; V = inv(E) if no0(E) else None; Q = inv(F[0]); N = inv(sub(ONE, F[1]))
    if V is None: return None, ['e']
    if None in (Q, N): return None, ['inverse']
    v = sq(*V); W1 = nz25(kd, F, B); vr = F[5]; F0 = frame(kd, tau, vi, pc, h, B, Z0); E0 = F0[7]; P2, P3 = F[1], F[2]
    if kd == 'C': nq = sub(mul(vr(1), E0), mul(z(B, 4), mul(P2, vr(0))))
    elif kd in ('D1', 'B1'): nq = sub(mul(vr(1), E0), mul(z(B, 4), vr(0)))
    elif kd == 'A1': nq = sub(mul(vr(1), z(B, 3)), mul(z(B, 4), vr(0)))
    else: nq = sub(mul(mul(P2, vr(1)), E0), mul(add(mul(mul(z(B, 0), F[3]), F[4]), mul(z(B, 4), P2)), vr(0)))
    bad = [n for n, ok in (('d25', no0(W1)), ('two different', no0(vr(0)) or no0(vr(1))), ('SIG or kernel', no0(z(B, 12)) or no0(nq))) if not ok]
    return (dl,) + V + Q + N, bad
def root_box(B, sg):
    """centre and half width of a square round a square root of SIG, as the test takes them: |z - c^2| <= r (2 l - r), r <= l <= |c|"""
    S = z(B, 12); m = complex((S[0] + S[1]) / 2 / U, (S[2] + S[3]) / 2 / U)
    if not no0(S) or m == 0: return None
    c = root(m) * sg; c1, c2 = int(c.real * U), int(c.imag * U); l = isqrt(c1 * c1 + c2 * c2); D = sub(S, mul((c1, c1, c2, c2), (c1, c1, c2, c2))); t = isqrt(nI(D)[1] * U) + 1; f = lambda r: r * (2 * l - r) >= t * U
    if not f(l): return None
    lo, hi = 0, l
    while hi - lo > 1:
        k = (lo + hi) // 2
        if f(k): hi = k
        else: lo = k
    return c1, c2, l, hi
def half(kd, tau, vi, pc, h, B, sg):
    bad = base(pc, h, B)
    if bad: return None, bad
    R = root_box(B, sg)
    if R is None: return None, ['SIG has 0']
    F = frame(kd, tau, vi, pc, h, B, (R[0] - R[3], R[0] + R[3], R[1] - R[3], R[1] + R[3])); E = F[7]; V = inv(E) if no0(E) else None; Q = inv(F[0]); N = inv(sub(ONE, F[1]))
    if V is None: return None, ['e']
    W1 = nz25(kd, F, B); return R + V + Q + N, [n for n, ok in (('d25', no0(W1)),) if not ok]
