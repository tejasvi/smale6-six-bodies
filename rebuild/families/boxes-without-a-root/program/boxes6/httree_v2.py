import frgen_v1 as FR
P40 = FR.P40
def coef(e, A, T):
    tp = 1 - e * T + 1j
    m2 = (1 - e) * (1 + e * A)
    G4 = (1 - e) ** 3 * (2j * (3 * A + 1j * T) + e * (T * T - 6j * A * T) + (e * A) ** 2 * (2j * (1 - e * T) * A - 3 * T * (2 - e * T)))
    return tp * tp * m2 * m2, tp * tp * e * m2, 4 * tp * tp * e * e + G4
def F(c, u):
    a4, a3, a2 = c
    return a4 * (u ** 4 + 2 * u) + a3 * (4 * u ** 3 + 2) + a2 * u * u
def move(B, U):
    z = FR.rootnear(B, FR.cen(U))
    e = [(B[0] / P40) ** 2, (B[1] / P40) ** 2]
    A = [B[2] / P40, B[3] / P40]
    T = [B[4] / P40, B[5] / P40]
    em, Am, Tm = sum(e) / 2, sum(A) / 2, sum(T) / 2
    d = lambda p, q: abs(F(coef(*p), z) - F(coef(*q), z))
    return d((e[0], Am, Tm), (e[1], Am, Tm)), d((em, A[0], Tm), (em, A[1], Tm)), d((em, Am, T[0]), (em, Am, T[1]))
def est(B, U):
    C = FR.mkCo(B)
    cx, cy = FR.wit(FR.rootnear(B, FR.cen(U)))
    g = FR.lo(FR.dd(C, (cx, cy, 0), (cx, cy, 0)))
    return FR.hi(FR.evalF(C, (cx, cy, 0))) / g if g > 0 else 9e9
def tree(B, boxes, V2, V3, dep=0, cnt=None, lim=60000):
    cnt = [0] if cnt is None else cnt
    c = [b for b in boxes if FR.overlap(B, b['bx'])]
    if not c:
        raise FR.Stuck(('no base box', B))
    full = [b for b in c if FR.subB(B, b['bx'])]
    why = None
    for b in full:
        t = FR.leaf(B, b, V2, V3)
        if not isinstance(t, str):
            cnt[0] += 1
            if cnt[0] > lim:
                raise FR.Stuck(('more than %d pieces' % lim, B))
            return t
        why = t
    if full:
        if dep > 40:
            raise FR.Stuck((why, B))
        w = []
        for j in range(3):
            q = (B[2 * j] + B[2 * j + 1]) // 2
            w.append(-max(est(x, full[0]['u']) for x in FR.cut(B, j, q)) if B[2 * j] < q < B[2 * j + 1] else -8e9)
        k = max(range(3), key=lambda i: w[i])
        m = (B[2 * k] + B[2 * k + 1]) // 2
        if not B[2 * k] < m < B[2 * k + 1]:
            raise FR.Stuck((why, B))
    else:
        best = None
        for k in range(3):
            for m in {b['bx'][2 * k + j] for b in c for j in (0, 1)}:
                if B[2 * k] < m < B[2 * k + 1]:
                    cr = sum(1 for b in c if b['bx'][2 * k] < m < b['bx'][2 * k + 1])
                    bal = abs(2 * sum(1 for b in c if b['bx'][2 * k + 1] <= m) - len(c))
                    v = (cr, bal, k, m)
                    if best is None or v < best:
                        best = v
        if best is None:
            raise FR.Stuck(('no cut plane', B))
        k, m = best[2], best[3]
    le, ri = FR.cut(B, k, m)
    d = dep + (1 if full else 0)
    return ('c' + 'sat'[k], m, tree(le, c, V2, V3, d, cnt, lim), tree(ri, c, V2, V3, d, cnt, lim))
def build(f, boxes, lim=60000):
    return tree(FR.pinB(f['pins']), boxes, FR.disc_in(f['d2']), FR.disc_in(f['d3']), lim=lim)
def pieces(t):
    return 1 if t[0] == 'lf' else pieces(t[2]) + pieces(t[3])
