NU = 7

def parts(Bd):
    u2, u3, xi, et, k12, k13, k23 = (Bd.fv(j) for j in range(NU))
    m1, m2, m3, T = (Bd.pv(k) for k in range(4))
    mul, add, neg = (Bd.mul, Bd.add, Bd.neg)
    one = Bd.one()
    S = Bd.sub(add(m1, mul(m2, u2)), mul(m3, u3))
    Sx, Se = (mul(S, xi), mul(S, et))
    return dict(S=S, u2=u2, u3=u3, xi=xi, et=et, k12=k12, k13=k13, k23=k23, m1=m1, m2=m2, m3=m3, T=T, a=mul(u2, u2), b=mul(u3, u3), Sx=Sx, Se=Se, x=mul(u2, add(one, Sx)), y=neg(mul(u3, add(one, Se))), one=one)

def rows7(Bd):
    p = parts(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    one, a, b, x, y, Sx, Se = (p['one'], p['a'], p['b'], p['x'], p['y'], p['Sx'], p['Se'])
    m1, m2, m3, T, u2, u3 = (p['m1'], p['m2'], p['m3'], p['T'], p['u2'], p['u3'])
    two, three, I = (Bd.cst(2 * Bd.ONE), Bd.cst(3 * Bd.ONE), Bd.cst(0, Bd.ONE))
    Tm, Tp = (sub(T, I), add(T, I))
    EB = add(add(mul(mul(m1, a), b), mul(m2, b)), mul(m3, a))
    EA = add(add(mul(mul(m3, Tm), u3), mul(m1, Tp)), mul(mul(m2, Tm), u2))
    px = add(add(three, Bd.smul(3, Sx)), mul(Sx, Sx))
    pz = add(add(three, Bd.smul(3, Se)), mul(Se, Se))
    R0 = add(one, sub(mul(mul(m2, u2), mul(p['xi'], px)), mul(mul(m3, u3), mul(p['et'], pz))))
    k12s, k13s, k23s = (mul(p['k12'], p['k12']), mul(p['k13'], p['k13']), mul(p['k23'], p['k23']))
    E12 = sub(mul(mul(sub(a, one), mul(p['xi'], add(two, Sx))), k12s), one)
    E13 = sub(mul(mul(sub(b, one), mul(p['et'], add(two, Se))), k13s), one)
    E23 = sub(mul(mul(mul(sub(b, a), sub(p['et'], p['xi'])), add(two, add(Sx, Se))), k23s), one)
    a2, b2, x2, y2 = (mul(a, a), mul(b, b), mul(x, x), mul(y, y))
    K = sub(sub(mul(mul(x, sub(a2, x2)), mul(k12s, p['k12'])), mul(mul(y, sub(b2, y2)), mul(k13s, p['k13']))), mul(mul(mul(x, y), sub(mul(a2, y2), mul(b2, x2))), mul(k23s, p['k23'])))
    return [EB, EA, R0, E12, E13, E23, K]

def kill7(Bd):
    p = parts(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    a, b, x, y, one = (p['a'], p['b'], p['x'], p['y'], p['one'])
    num = add(add(p['m1'], mul(mul(p['m2'], a), x)), mul(mul(p['m3'], b), y))
    k13c = mul(mul(p['k13'], p['k13']), p['k13'])
    k23c = mul(mul(p['k23'], p['k23']), p['k23'])
    X1, Y1 = (add(one, p['Sx']), add(one, p['Se']))
    X2, Y2 = (mul(X1, X1), mul(Y1, Y1))
    L1 = sub(mul(mul(mul(p['m2'], x), sub(mul(a, Y2), mul(b, X2))), k23c), mul(mul(p['m1'], sub(b, Y2)), k13c))
    return [num, L1, p['S'], x, y]
