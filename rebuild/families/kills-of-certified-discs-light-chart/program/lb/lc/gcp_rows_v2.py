"""gcp_rows_v2.py (v1 with ratios in the kinds A and B: unknowns E, f, X12 = D12 / E, d13, X23 = D23 / E and e, F, d12, X13 = D13 / F, X23 = D23 / F, rows divided by E^2, F^2) (maker01, 2026-12-23; maker10-3 v6 point 3): THE FIVE KINDS AT THE FOURTH CURVE WITH THE SMALL NUMBER AS A TRUE PARAMETER.
Real parameters 0, 1, 2: u, v, nu;  p = u + i v,  nu = rho2 / rho3.   k = a3 / a2 = - K1 / K2,  K1 = 1 + p^2,  K2 = 1 - p^2  (p = 0: a3 = -a2, the curve).   x2 - x3 = 4 p^2 / (K1^2 a2^2).
Unknowns 3 .. 9 (z0 .. z6): a = a2, r = rho3 (real at real places), and the five numbers of the kind; eh = d25 / a2, fh = d35 / a3:
  A  (E f D12 d13 D23): eh = p^3 E, d12 = p^3 D12, d23 = p^2 D23        B (e F d12 D13 D23): fh = p^3 F, d13 = p^3 D13, d23 = p^2 D23
  C  (h f D12 d13 D23): eh = sg + p^2 h, d12 = D12 / p, d23 = D23 / p   D2 (e h d12 D13 D23): fh = sg + p^2 h, d13 = D13 / p, d23 = D23 / p
  D1 (e h d12 d13 D23): fh = sg eh + p^2 h, d23 = D23 / p^2
Rows: 0 a2^2 = -(rho2 + rho3 / k^2);  1 |E|^2 = 1 for E = -(rho2 a2 + rho3 a3) squared: r^6 M Mb = W Wb, M = (nu K1^2 + K2^2)(nu K2 - K1)^2, W = K1^2 K2^2;  2 .. 6 as in gch_rows_v2 (centre of mass force of body 5, d12, d13, d23, last).  s does not occur: it is read off from E."""
class Prog:
    def __init__(s): s.I = []; s.memo = {}
    def add_(s, t):
        if t in s.memo: return s.memo[t]
        s.I.append(t); s.memo[t] = len(s.I) - 1; return len(s.I) - 1
    var = lambda s, i: s.add_(('v', i))
    cst = lambda s, a, b=0: s.add_(('c', a, b))
    add = lambda s, a, b: s.add_(('a', a, b))
    sub = lambda s, a, b: s.add_(('s', a, b))
    mul = lambda s, a, b: s.add_(('m', a, b))
    k = lambda s, x, a, b=0: s.add_(('k', x, a, b))
    pw = lambda s, x, m: s.add_(('p', x, m)) if m > 1 else x
def rows(kind, sg):
    q = Prog(); u, v, nu = q.var(0), q.var(1), q.var(2); a, r, u1, u2, u3, u4, u5 = [q.var(3 + i) for i in range(7)]
    iv = q.k(v, 0, 1); p, pb = q.add(u, iv), q.sub(u, iv); p2, pb2 = q.pw(p, 2), q.pw(pb, 2); one = q.cst(1)
    K1, K2, K1b, K2b = q.add(one, p2), q.sub(one, p2), q.add(one, pb2), q.sub(one, pb2); K1s, K2s, K1bs, K2bs = [q.pw(x, 2) for x in (K1, K2, K1b, K2b)]
    G, Gb = q.add(q.mul(nu, K1s), K2s), q.add(q.mul(nu, K1bs), K2bs); L, Lb = q.sub(q.mul(nu, K2), K1), q.sub(q.mul(nu, K2b), K1b)
    A = q.pw(a, 2); r0 = q.add(q.mul(A, K1s), q.mul(r, G))
    MM = q.mul(q.mul(G, Gb), q.pw(q.mul(L, Lb), 2)); WW = q.pw(q.mul(q.mul(K1, K2), q.mul(K1b, K2b)), 2); r1 = q.sub(q.mul(q.pw(r, 6), MM), WW)
    p3 = q.mul(p, p2); p6 = q.pw(p3, 2); p9 = q.mul(p3, p6); KA = q.mul(K1s, A); Am1 = q.sub(A, one); KAm = q.sub(KA, K2s); ar = q.mul(a, r)
    def row2(e3, f3): return q.add(K2, q.mul(ar, q.sub(q.mul(q.mul(nu, K2), e3), q.mul(K1, f3))))
    if kind == 'A':
        E, f, X12, d13, X23 = u1, u2, u3, u4, u5; E2, f2 = q.pw(E, 2), q.pw(f, 2); eh2 = q.mul(p6, E2)
        r2 = row2(q.mul(p9, q.mul(E, E2)), q.mul(f, f2)); r3 = q.sub(q.mul(q.mul(q.pw(X12, 2), Am1), q.sub(eh2, one)), A); r4 = q.sub(q.mul(q.mul(q.pw(d13, 2), KAm), q.sub(f2, one)), q.mul(KA, f2))
        r5 = q.sub(q.k(q.mul(q.pw(X23, 2), q.sub(f2, eh2)), 4), q.mul(KA, f2))
        r6 = q.add(q.mul(E, q.add(q.mul(q.mul(p3, q.pw(X12, 3)), q.mul(q.sub(eh2, A), q.mul(f2, K2s))), q.mul(q.mul(q.pw(X23, 3), A), q.sub(q.mul(f2, K2s), q.mul(K1s, eh2))))), q.mul(q.pw(d13, 3), q.sub(KA, q.mul(K2s, f2))))
    elif kind == 'B':
        e, F, d12, X13, X23 = u1, u2, u3, u4, u5; e2, F2 = q.pw(e, 2), q.pw(F, 2); fh2 = q.mul(p6, F2)
        r2 = row2(q.mul(e, e2), q.mul(p9, q.mul(F, F2))); r3 = q.sub(q.mul(q.mul(q.pw(d12, 2), Am1), q.sub(e2, one)), q.mul(A, e2)); r4 = q.sub(q.mul(q.mul(q.pw(X13, 2), KAm), q.sub(fh2, one)), KA)
        r5 = q.sub(q.k(q.mul(q.pw(X23, 2), q.sub(fh2, e2)), 4), q.mul(KA, e2))
        r6 = q.add(q.mul(q.pw(d12, 3), q.mul(q.sub(e2, A), K2s)), q.mul(F, q.add(q.mul(q.mul(q.pw(X23, 3), A), q.sub(q.mul(fh2, K2s), q.mul(K1s, e2))), q.mul(q.mul(q.mul(p3, q.pw(X13, 3)), e2), q.sub(KA, q.mul(K2s, fh2))))))
    elif kind == 'C':
        h, f, D12, d13, D23 = u1, u2, u3, u4, u5; ph = q.mul(p2, h); e = q.add(q.cst(sg), ph); e2, f2 = q.pw(e, 2), q.pw(f, 2)
        r2 = row2(q.mul(e, e2), q.mul(f, f2)); r3 = q.sub(q.mul(q.mul(q.pw(D12, 2), Am1), q.mul(h, q.add(q.cst(2 * sg), ph))), q.mul(A, e2)); r4 = q.sub(q.mul(q.mul(q.pw(d13, 2), KAm), q.sub(f2, one)), q.mul(KA, f2))
        r5 = q.sub(q.k(q.mul(q.pw(D23, 2), q.sub(f2, e2)), 4), q.mul(KA, q.mul(e2, f2)))
        r6 = q.add(q.add(q.mul(q.pw(D12, 3), q.mul(q.sub(e2, A), q.mul(f2, K2s))), q.mul(q.mul(q.pw(D23, 3), A), q.sub(q.mul(f2, K2s), q.mul(K1s, e2)))), q.mul(q.mul(q.mul(p3, q.pw(d13, 3)), e2), q.sub(KA, q.mul(K2s, f2))))
    elif kind == 'D2':
        e, h, d12, D13, D23 = u1, u2, u3, u4, u5; ph = q.mul(p2, h); f = q.add(q.cst(sg), ph); e2, f2 = q.pw(e, 2), q.pw(f, 2)
        r2 = row2(q.mul(e, e2), q.mul(f, f2)); r3 = q.sub(q.mul(q.mul(q.pw(d12, 2), Am1), q.sub(e2, one)), q.mul(A, e2)); r4 = q.sub(q.mul(q.mul(q.pw(D13, 2), KAm), q.mul(h, q.add(q.cst(2 * sg), ph))), q.mul(KA, f2))
        r5 = q.sub(q.k(q.mul(q.pw(D23, 2), q.sub(f2, e2)), 4), q.mul(KA, q.mul(e2, f2)))
        r6 = q.add(q.add(q.mul(q.mul(p3, q.pw(d12, 3)), q.mul(q.sub(e2, A), q.mul(f2, K2s))), q.mul(q.mul(q.pw(D23, 3), A), q.sub(q.mul(f2, K2s), q.mul(K1s, e2)))), q.mul(q.mul(q.pw(D13, 3), e2), q.sub(KA, q.mul(K2s, f2))))
    elif kind == 'D1':
        e, h, d12, d13, D23 = u1, u2, u3, u4, u5; ph = q.mul(p2, h); f = q.add(q.k(e, sg), ph); e2, f2 = q.pw(e, 2), q.pw(f, 2); T = q.mul(h, q.add(q.k(e, 2 * sg), ph))
        r2 = row2(q.mul(e, e2), q.mul(f, f2)); r3 = q.sub(q.mul(q.mul(q.pw(d12, 2), Am1), q.sub(e2, one)), q.mul(A, e2)); r4 = q.sub(q.mul(q.mul(q.pw(d13, 2), KAm), q.sub(f2, one)), q.mul(KA, f2))
        r5 = q.sub(q.k(q.mul(q.pw(D23, 2), T), 4), q.mul(KA, q.mul(e2, f2)))
        r6 = q.add(q.mul(q.pw(p2, 2), q.add(q.mul(q.pw(d12, 3), q.mul(q.sub(e2, A), q.mul(f2, K2s))), q.mul(q.mul(q.pw(d13, 3), e2), q.sub(KA, q.mul(K2s, f2))))), q.mul(q.mul(q.pw(D23, 3), A), q.sub(q.mul(K2s, T), q.k(e2, 4))))
    return q.I, [r0, r1, r2, r3, r4, r5, r6]
def scale(kind, sg, p, a2, a3, e, f, d12, d13, d23, r3):
    """plain numbers -> unknowns of the chart"""
    eh, fh = e / a2, f / a3
    if kind == 'A': w = [eh / p ** 3, fh, d12 / eh, d13, d23 * p / eh]
    elif kind == 'B': w = [eh, fh / p ** 3, d12, d13 / fh, d23 * p / fh]
    elif kind == 'C': w = [(eh - sg) / p ** 2, fh, d12 * p, d13, d23 * p]
    elif kind == 'D2': w = [eh, (fh - sg) / p ** 2, d12, d13 * p, d23 * p]
    else: w = [eh, (fh - sg * eh) / p ** 2, d12, d13, d23 * p ** 2]
    return [a2, r3] + w
def plainp(kind, sg, p, U):
    """unknowns -> a2, a3, d25, d35, d12, d13, d23, rho3"""
    a2, r3, a, b, c, d, e_ = U; a3 = -a2 * (1 + p * p) / (1 - p * p)
    if kind == 'A': eh, fh, d12, d13, d23 = p ** 3 * a, b, p ** 3 * a * c, d, p ** 2 * a * e_
    elif kind == 'B': eh, fh, d12, d13, d23 = a, p ** 3 * b, c, p ** 3 * b * d, p ** 2 * b * e_
    elif kind == 'C': eh, fh, d12, d13, d23 = sg + p * p * a, b, c / p, d, e_ / p
    elif kind == 'D2': eh, fh, d12, d13, d23 = a, sg + p * p * b, c, d / p, e_ / p
    else: eh, fh, d12, d13, d23 = a, sg * a + p * p * b, c, d, e_ / p ** 2
    return a2, a3, eh * a2, fh * a3, d12, d13, d23, r3
def run(I, env, der=()):
    """values (and gradients with respect to the register inputs der) of a program at numbers"""
    R, G = [], []
    for t in I:
        c = t[0]
        if c == 'v': x = env[t[1]]; g = [1 if t[1] == j else 0 for j in der]
        elif c == 'c': x = complex(t[1], t[2]) if not hasattr(env[0], 'ae') and not hasattr(env[3], 'ae') else (t[1] + 1j * t[2] if t[2] else env[3] * 0 + t[1]); g = [0] * len(der)
        elif c == 'a': x = R[t[1]] + R[t[2]]; g = [m + n for m, n in zip(G[t[1]], G[t[2]])]
        elif c == 's': x = R[t[1]] - R[t[2]]; g = [m - n for m, n in zip(G[t[1]], G[t[2]])]
        elif c == 'm': x = R[t[1]] * R[t[2]]; g = [m * R[t[2]] + n * R[t[1]] for m, n in zip(G[t[1]], G[t[2]])]
        elif c == 'k': w = t[2] + 1j * t[3] if t[3] else t[2]; x = w * R[t[1]]; g = [w * m for m in G[t[1]]]
        elif c == 'p': x = R[t[1]] ** t[2]; g = [t[2] * R[t[1]] ** (t[2] - 1) * m for m in G[t[1]]]
        R.append(x); G.append(g)
    return R, G
