"""entries.py: the 49 entries of the matrix, as nested tuples over named atoms"""
def entries():
    p = lambda i, j: 'p %d %d' % (i, j)
    r = lambda i, j: 'r %d %d' % (i, j)
    zx = lambda i, j: 'zx %d %d' % (i, j)
    zz = lambda i, j: 'zq %d %d' % (i, j)
    wx = lambda i, j: 'wx %d %d' % (i, j)
    ww = lambda i, j: 'wq %d %d' % (i, j)
    E = lambda i: 'E %d' % i
    J = lambda i: 'J %d' % i
    s = lambda i: 's %d' % i
    add = lambda x, y, *l: add(('add', x, y), *l) if l else ('add', x, y)
    neg = lambda x: ('neg', x)
    hf = lambda x: ('hf', x)
    th = lambda x: ('th', x)
    mul = lambda x, y: ('mul', x, y)
    M = {}
    CZ = {0: 0, 1: 1, 3: 2}
    CW = {0: 3, 1: 4, 3: 5}
    for a, i in enumerate((0, 1, 3)):
        j, k = [q for q in (0, 1, 3) if q != i]
        d = hf(add(p(i, 2), p(i, j), p(i, k)))
        M[a, CZ[i]] = d if i == 3 else add('one', d)
        M[a, CW[i]] = th(add(mul(p(i, 2), E(i)), mul(p(i, j), zz(i, j)), mul(p(i, k), zz(i, k))))
        M[a, 6] = 'zero'
        for q in (j, k):
            t = neg(hf(mul(p(i, q), r(i, q))))
            M[a, CZ[q]] = add(t, neg(r(i, 3))) if q == 3 else t
            M[a, CW[q]] = neg(th(mul(p(i, q), zx(i, q))))
    for q in (0, 1, 3):
        t = mul(p(2, q), 'rk k1 %d' % q)
        u = neg(hf(t))
        M[3, CZ[q]] = add(u, neg('rk k1 3')) if q == 3 else u
        M[3, CW[q]] = neg(th(mul(t, E(q))))
    M[3, 6] = 'zero'
    for a, i in ((4, 0), (5, 1)):
        j, k = [q for q in (0, 1, 3) if q != i]
        M[a, CZ[i]] = th(add(mul(p(i, 2), J(i)), mul(p(i, j), ww(i, j)), mul(p(i, k), ww(i, k))))
        M[a, CW[i]] = add('one', hf(add(p(i, 2), p(i, j), p(i, k))))
        M[a, 6] = 'rk k2 %d' % i
        for q in (j, k):
            M[a, CZ[q]] = neg(th(mul(p(i, q), wx(i, q))))
            M[a, CW[q]] = neg(hf(mul(p(i, q), r(q, i))))
    for q in (0, 1, 3):
        t = mul(p(2, q), s(q))
        M[6, CZ[q]] = neg(th(mul(t, J(q))))
        M[6, CW[q]] = neg(hf(t))
    M[6, 6] = 's k2'
    return M
