import math

import numpy as np


def lin_steps(A, n, j, neg, y1, y2, k1, k2, d1, d2):
    V, CS, M_, A_, S_, N_, CJ, IM, ce, SC = A.V, A.CS, A.M_, A.A_, A.S_, A.N_, A.CJ, A.IM, A.ce, A.SC
    sg = N_ if neg else (lambda x: x)
    mul = lambda u: M_(A_(A_(A_(CS(0, -u[0]), M_(CS(0, -u[1]), V(0))), M_(CS(0, -u[2]), V(1))), M_(CS(0, -u[3]), V(2))), V(161))
    cub = lambda y: M_(CS(k2), M_(CS(k1), M_(M_(CS(y), M_(CS(y), CS(y))), A_(CS(y), A.YC[j]))))
    W, P, Z = V(n + 4), V(n + 5), V(146)
    st = [A.XE[j], M_(V(n), V(n)), M_(V(A.KS[j]), M_(V(n + 1), V(n))), M_(CS(k1), V(n + 2)), M_(CS(k2), V(n + 3)), M_(W, A.YC[j]),
          sg(IM(A_(P, M_(CS(y1), W)))), mul(d1), M_(CS(d1[4]), V(n + 7)), M_(CS(d1[5]), V(n + 8)), A_(V(n + 6), V(n + 9)),
          sg(IM(A_(P, M_(CS(y2), W)))), mul(d2), M_(CS(d2[4]), V(n + 12)), M_(CS(d2[5]), V(n + 13)), A_(V(n + 11), V(n + 14)),
          M_(M_(V(143), V(143)), M_(W, CJ(W))), cub(y1), S_(V(n + 16), M_(V(n + 17), CJ(V(n + 17)))), cub(y2), S_(M_(V(n + 19), CJ(V(n + 19))), V(n + 16)),
          S_(M_(CS(192 * SC), M_(Z, CJ(Z))), M_(CS(49 * SC), M_(A_(Z, CJ(Z)), A_(Z, CJ(Z)))))]
    return [ce(n + i, x) for i, x in enumerate(st)], [n + 10, n + 15, n + 18, n + 20, n + 21]


def yroot(q, Y):
    f = lambda y: 3 * math.log(y) + math.log(abs(y + Y)) - math.log(q)
    lo, hi = 1e-12, max(1.0, 2 * q ** 0.25, 2 * abs(Y))
    while f(hi) < 0:
        hi *= 2
    for _ in range(200):
        m = math.sqrt(lo * hi)
        if f(m) < 0:
            lo = m
        else:
            hi = m
    return math.sqrt(lo * hi)


def lin_label(A, KM, O, env, e11, pre, j, n=169, reserve=0.004):
    K, SC = A.K, A.SC
    zero = (0, 0, 0, 0, 0, 0)
    R = A.run11(KM, O, e11, pre + lin_steps(A, n, j, False, SC, SC, SC, SC, zero, zero)[0][:3])
    if R is None:
        return None, 'chain flag'
    gr, regof, regs = R

    def val(k):
        a = K.arr(KM, K.tm_of(O, regof, regs, k))
        s = 2.0 ** (-gr['ex'][k])
        return complex(a[0][0], a[1][0]) * s, math.hypot(np.abs(a[0][1:]).sum() + a[2], np.abs(a[1][1:]).sum() + a[3]) * s
    W, dW = val(n + 2)
    Z, dZ = val(146)
    r3, d3 = val(143)
    Y = {2: Z, 3: -Z, 4: Z.conjugate(), 5: -Z.conjugate()}[j]
    if abs(W) <= dW:
        return None, 'W holds 0'
    if 48 * abs(Y) ** 2 - 49 * Y.real ** 2 <= 200 * abs(Y) * dZ:
        return None, 'size of q not monotone'
    y1 = yroot((r3.real - d3) * (abs(W) - dW), Y)
    y2 = yroot((r3.real + d3) * (abs(W) + dW), Y)
    pad = reserve + 2 * dZ / max(abs(Y), 1e-300)
    y1, y2 = int(y1 * (1 - pad) * 2 ** 80), int(y2 * (1 + pad) * 2 ** 80) + 1
    up = max(0, -int(math.floor(math.log2(abs(W)) + gr['ex'][n + 2])))
    lim = 28 if KM.L.w <= 160 else 50
    k1 = SC << min(up, lim)
    k2 = SC << min(max(up - lim, 0), lim)
    st, at = lin_steps(A, n, j, False, y1, y2, k1, k2, zero, zero)
    R = A.run11(KM, O, e11, pre + st)
    if R is None:
        return None, 'second run flag'
    gr, regof, regs = R
    M, exM = K.tm_of(O, regof, regs, 161), gr['ex'][161]
    out = []
    for k in (n + 6, n + 11):
        pos, w, lam, _ = A.width(KM, K.tm_of(O, regof, regs, k), M)
        mu = A.mu_ints(KM, env, lam if pos else -lam, gr['ex'][k], exM)
        out.append((pos, w, mu))
    if out[0][0] != out[1][0]:
        return None, 'the form changes its sign between y1 and y2'
    w = max(out[0][1], out[1][1])
    if out[0][2] is None or out[1][2] is None:
        return None, 'multiplier out of range'
    return dict(neg=not out[0][0], y1=y1, y2=y2, k1=k1, k2=k2, d1=out[0][2], d2=out[1][2], w=w), 'width %.3f' % w


def lin_text(A, j, r):
    num = A.G.num
    lab = lambda u: '{ j := %d, ty := 0, m := %s, m0 := %s, m1 := %s, m2 := %s, k1 := %s, k2 := %s }' % ((j,) + tuple(num(x) for x in u))
    return '{ j := %d, neg := %s, y1 := %d, y2 := %d, k1 := %d, k2 := %d, d1 := %s, d2 := %s }' % (j, 'true' if r['neg'] else 'false', r['y1'], r['y2'], r['k1'], r['k2'], lab(r['d1']), lab(r['d2']))
