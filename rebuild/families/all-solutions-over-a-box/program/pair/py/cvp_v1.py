import json
SC = 1 << 80
ZERO, ONE = 'zero', 'one'


def tup(t):
    return (t[0],) + tuple(tup(x) if isinstance(x, (list, tuple)) else x for x in t[1:])


def ex(o):
    return ('cst', 0, 0) if o == ZERO else ('cst', SC, 0) if o == ONE else o


def omul(x, y):
    return ZERO if x == ZERO or y == ZERO else y if x == ONE else x if y == ONE else ('mul', x, y)


def mulO(x, e):
    return ZERO if x == ZERO else e if x == ONE else ('mul', x, e)


def Omul(e, y):
    return ZERO if y == ZERO else e if y == ONE else ('mul', e, y)


def oadd(x, y):
    return y if x == ZERO else x if y == ZERO else ('add', ex(x), ex(y))


def osub(x, y):
    return x if y == ZERO else ('neg', ex(y)) if x == ZERO else ('sub', ex(x), ex(y))


def cvP(t):
    o = t[0]
    if o == 'cst':
        return t, ZERO
    if o == 'var':
        v = t[1]
        return (t, ZERO) if v < 5 else (t, ('var', v + 5)) if v < 9 else (t, ONE) if v == 9 else (('cst', 0, 0), ZERO)
    if o == 'neg':
        a, x = cvP(t[1])
        return ('neg', a), ZERO if x == ZERO else ('neg', ex(x))
    a, x = cvP(t[1])
    b, y = cvP(t[2])
    if o == 'add':
        return ('add', a, b), oadd(x, y)
    if o == 'sub':
        return ('sub', a, b), osub(x, y)
    if o == 'mul':
        w = omul(x, y)
        return (('mul', a, b) if w == ZERO else ('add', ('mul', a, b), ('mul', ('var', 14), ex(w)))), oadd(Omul(a, y), mulO(x, b))
    raise ValueError(o)


def rows12(R7):
    R = [cvP(tup(r)) for r in R7]
    assert R[0][1] == ZERO and R[1][1] == ZERO
    out = [R[0][0], R[1][0]]
    for i in range(2, 7):
        out += [R[i][0], ex(R[i][1])]
    return out


def compile_rows(rows, N):
    pass
    body, ix = [], {}

    def reg(t):
        if t in ix:
            return ix[t]
        o = t[0]
        if o == 'var':
            r = t[1] - 3 if t[1] >= 3 else N + t[1]
            assert 0 <= r < N + 3
            ix[t] = r
            return r
        if o == 'cst':
            assert t[1] % SC == 0 and t[2] % SC == 0
            i = ('cst', t[1] // SC, t[2] // SC)
        elif o == 'neg':
            i = ('neg', reg(t[1]))
        elif o == 'mul' and t[1][0] == 'cst':
            assert t[1][1] % SC == 0 and t[1][2] % SC == 0
            i = ('kmul', reg(t[2]), t[1][1] // SC, t[1][2] // SC)
        else:
            i = (o, reg(t[1]), reg(t[2]))
        body.append(i)
        ix[t] = N + 2 + len(body)
        return ix[t]
    out = [reg(t) for t in rows]
    return body, out


def replay(body, outs, x, p, nin, G):
    pass
    if isinstance(x[0], G.Reg):
        P = x[0].P
        assert len(P.ins) == nin
        for t in body:
            P.emit(tuple(t))
        return [G.Reg(P, o) for o in outs]
    v = list(x) + list(p)
    for t in body:
        o = t[0]
        if o == 'add':
            a = v[t[1]] + v[t[2]]
        elif o == 'sub':
            a = v[t[1]] - v[t[2]]
        elif o == 'mul':
            a = v[t[1]] * v[t[2]]
        elif o == 'neg':
            a = 0 - v[t[1]]
        elif o == 'kmul':
            a = v[t[1]] * complex(t[2], t[3])
        elif o == 'cst':
            a = x[0] * 0 + complex(t[1], t[2])
        else:
            raise ValueError(t)
        v.append(a)
    return [v[o] for o in outs]


if __name__ == '__main__':
    import sys
    R7 = json.load(open(sys.argv[1]))['rows']
    b, o = compile_rows(rows12(R7), 12)
    b7, o7 = compile_rows([tup(r) for r in R7], 7)
    print('12 rows: body', len(b), 'out', o, '| 7 rows: body', len(b7), 'out', o7)
