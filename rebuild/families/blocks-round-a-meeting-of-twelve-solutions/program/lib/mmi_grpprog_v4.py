from mmd_grpprog_v1 import parts

def kill6(Bd):
    p = parts(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    a, b, x, y, one, m1, m2, m3 = (p['a'], p['b'], p['x'], p['y'], p['one'], p['m1'], p['m2'], p['m3'])
    c3 = lambda v: mul(mul(v, v), v)
    X, Y, Z = (mul(x, p['k12']), mul(y, p['k13']), mul(mul(x, y), p['k23']))
    X3, Y3, Z3, x3 = (c3(X), c3(Y), c3(Z), c3(x))
    A1, B1, AB = (sub(a, one), sub(b, one), sub(a, b))
    E5 = sub(sub(mul(X3, A1), mul(Y3, B1)), mul(Z3, AB))
    D5 = mul(b, sub(one, x3))
    KK = add(add(mul(mul(m1, m2), X), mul(mul(m1, m3), Y)), mul(mul(m2, m3), Z))
    m2u, m3u = (mul(m2, p['u2']), mul(m3, p['u3']))
    R1 = add(one, sub(mul(m2u, p['xi']), mul(m3u, p['et'])))
    N = add(mul(D5, KK), mul(mul(m3, E5), R1))
    x1 = add(one, p['Sx'])
    B7 = add(add(mul(mul(mul(X3, b), A1), add(m1, mul(m2u, c3(x1)))), mul(mul(m3, x3), mul(Y3, B1))), mul(mul(m3, AB), Z3))
    return [N, B7, D5]
