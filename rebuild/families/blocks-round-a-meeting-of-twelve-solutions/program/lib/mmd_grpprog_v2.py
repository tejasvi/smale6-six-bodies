from mmd_grpprog_v1 import NU, parts, rows7, kill7

def rows7m(Bd):
    rows = rows7(Bd)
    p = parts(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    m1, m2, m3, T, u2, u3 = (p['m1'], p['m2'], p['m3'], p['T'], p['u2'], p['u3'])
    I = Bd.cst(0, Bd.ONE)
    Tm, Tp = (sub(T, I), add(T, I))
    EA = add(sub(mul(mul(m3, Tm), u3), mul(m1, Tp)), mul(mul(m2, Tm), u2))
    return [rows[0], EA] + rows[2:]

def kill5(Bd):
    p = parts(Bd)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    a, b, x, y, one = (p['a'], p['b'], p['x'], p['y'], p['one'])
    c3 = lambda v: mul(mul(v, v), v)
    A = mul(c3(mul(x, p['k12'])), sub(a, one))
    B = mul(c3(mul(y, p['k13'])), sub(b, one))
    C = mul(c3(mul(mul(x, y), p['k23'])), sub(a, b))
    return [sub(sub(A, B), C), mul(b, sub(one, c3(x)))]
