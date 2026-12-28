import ptm_ref_v1 as R

def cdiv(z, k):
    return z + (1 << k) - 1 >> k

def phis(ly, A, B):
    vsh = [ly.s * ly.D ** j for j in range(ly.n)]
    out = []
    for i in range(ly.n):
        pr = A[i][0] + sum((B[i][j][0] << vsh[j] for j in range(ly.n)))
        pi = A[i][1] + sum((B[i][j][1] << vsh[j] for j in range(ly.n)))
        out.append((pr, pi))
    return out

def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def horner(phi, cs):
    acc = (0, 0)
    for c in reversed(cs):
        m = cmul(phi, acc)
        acc = (c[0] + m[0], c[1] + m[1])
    return acc

def subst_aff(ly, k, A, B, M):
    assert ly.n == 3
    re, im, L, e = M
    d, D, s = (ly.d, ly.D, ly.s)
    ok = k * d <= ly.SC and L << ly.SC < ly.HALF
    for i in range(3):
        ok = ok and abs(A[i][0]) + abs(A[i][1]) + sum((abs(B[i][j][0]) + abs(B[i][j][1]) for j in range(3))) <= 1 << k
    Qr, Qi = (max(re + ly.BIASKF, 0), max(im + ly.BIASKF, 0))

    def dig(Q, j):
        return (Q >> s * j & ly.MS) - ly.HALF
    P0, P1, P2 = phis(ly, A, B)
    T = []
    for a0 in range(d + 1):
        S = []
        for a1 in range(d + 1 - a0):
            cs = []
            for a2 in range(d + 1 - a0 - a1):
                j = a0 + D * a1 + D * D * a2
                sh = k * (d - a0 - a1 - a2)
                cs.append((dig(Qr, j) << sh, dig(Qi, j) << sh))
            S.append(horner(P2, cs))
        T.append(horner(P1, S))
    N = horner(P0, T)
    sh = ly.SC - k * d
    xr, xi = (N[0] << sh, N[1] << sh) if sh >= 0 else (0, 0)
    pr, ksr, dr = R.part(ly, xr)
    pi, ksi, di = R.part(ly, xi)
    return ((pr, pi, cdiv(ksr + ksi, ly.SC) + 2 * ly.NK, e + cdiv(dr + di, ly.SC) + 2 * ly.NK), bool(ok))

def eval_model(ly, M, b):
    dr, di = (ly.unpack(M[0]), ly.unpack(M[1]))
    v = 0j
    for a in ly.K:
        mono = 1
        for i, ai in enumerate(a):
            mono *= b[i] ** ai
        v += complex(dr[a], di[a]) * mono
    return v / ly.ONE
