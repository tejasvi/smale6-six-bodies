"""Rows of the pair system in scaled variables, for each class."""
NX = 13
NP = 3
PARAMS = ('sig', 'C', 't')
XNAMES = ('a2', 'Ts', 'Tp', 'af', 'bf', 'a12', 'b12', 'a13', 'b13', 'a23', 'b23', 'au', 'bu')
CLS = 'mix2'

def _add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def _sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]

def _mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i in range(len(a)):
        for j in range(len(b)):
            out[i + j] = out[i + j] + a[i] * b[j]
    return out

def _sc(c, a):
    return [c * v for v in a]

def _red(poly, s, p):
    r = [v for v in poly]
    while len(r) > 2:
        h = r.pop()
        k = len(r)
        r[k - 1] = r[k - 1] + s * h
        r[k - 2] = r[k - 2] - p * h
    return r

def rows_cls(x, p, cls):
    sig, C, t = p
    a2, Ts, Tp, af, bf, a12, b12, a13, b13, a23, b23, au, bu = x
    S12 = sig ** 12
    It = 1j * t
    if cls == 'mix1':
        c = 1 - It
        Ps = S12 * (1 + It) + a2 * (1 - It)
        Q1s = 2j * S12
    elif cls == 'mix2':
        c = 1 - It
        Ps = S12 * (1 - It) + a2 * (1 + It)
        Q1s = 2j * a2
    else:
        c = 1 + It
        Ps = (S12 + a2) * (1 - It)
        Q1s = -2j * (S12 + a2)
    c2 = c * c
    Ps2 = Ps * Ps
    a22 = a2 * a2
    C2c2 = C * C * c2
    ca2 = c * a2
    m = lambda a, b: _red(_mul(a, b), Ts, Tp)
    X = [0, 1]
    f = [af, bf]
    e12, e13, e23, u = ([a12, b12], [a13, b13], [a23, b23], [au, bu])
    f2 = m(f, f)
    f3 = m(f2, f)
    fX = m(f, X)
    X2 = m(X, X)
    X1 = [1, 1]
    F1 = _add([1], fX)
    X12 = m(X1, X1)
    F12 = m(F1, F1)
    r0 = a22 * Ps2 * S12 + Ps2 + C * C * C * a22 * c2
    R1 = _add(_sc(Q1s, u), _sc(3, _sub(_sc(Ps, f), [ca2])))
    R1 = _add(R1, _sc(3, m(X, _sub(_sc(Ps, f2), [ca2]))))
    R1 = _add(R1, m(X2, _sub(_sc(Ps, f3), [ca2])))
    R2 = _sub(_sc(a22 - 1, m(m(e12, e12), [2, 1])), _sc(a22, X12))
    R3 = _sub(_sc(Ps2 - C2c2, m(m(m(e13, e13), f), _add([2], fX))), _sc(Ps2, F12))
    R4 = _sub(_sc(Ps2 - C2c2 * a22, m(m(m(e23, e23), _sub(f, [1])), _add([2], m(X, _add(f, [1]))))), _sc(a22 * Ps2, m(X12, F12)))
    c12 = m(m(e12, e12), e12)
    c13 = m(m(e13, e13), e13)
    c23 = m(m(e23, e23), e23)
    R5 = m(_sc(C2c2, F12), m(c12, _sub(X12, [a22])))
    R5 = _sub(R5, m(m(c13, _sub(_sc(C2c2, F12), [Ps2])), X12))
    R5 = _sub(R5, m(c23, _sub(_sc(Ps2, X12), _sc(C2c2 * a22, F12))))
    R6 = _sub(m(X, u), [t])
    out = [r0]
    for Q in (R1, R2, R3, R4, R5, R6):
        out += [Q[0], Q[1] if len(Q) > 1 else 0]
    return out

def rows(x, p):
    return rows_cls(x, p, CLS)
