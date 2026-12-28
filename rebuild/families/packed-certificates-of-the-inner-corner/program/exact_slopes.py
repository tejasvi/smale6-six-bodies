"""exact_slopes.py: expression trees with whole numbers at the scale 2^80, and their slopes, as the Lean checker builds them (CE and CE.slope3).

A tree is a Python tuple: ('cst', re, im), ('var', i), ('add', a, b), ('sub', a, b), ('mul', a, b), ('neg', a), ('conj', a).
slope3(e, j, N) is a tree in the variables 0 .. N-1 and their second copies N .. 2N-1; its value is the difference quotient of e in the variable j."""
SC = 2 ** 80


def shift(e, N):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return ('var', e[1] + N)
    if t in ('neg', 'conj'):
        return (t, shift(e[1], N))
    return (t, shift(e[1], N), shift(e[2], N))


def occ(j, e):
    t = e[0]
    if t == 'cst':
        return False
    if t == 'var':
        return e[1] == j
    if t in ('neg', 'conj'):
        return occ(j, e[1])
    return occ(j, e[1]) or occ(j, e[2])


def slope3(e, j, N):
    t = e[0]
    if t == 'cst':
        return ('cst', 0, 0)
    if t == 'var':
        return ('cst', SC, 0) if e[1] == j else ('cst', 0, 0)
    if t in ('add', 'sub'):
        if occ(j, e[1]) or occ(j, e[2]):
            return (t, slope3(e[1], j, N), slope3(e[2], j, N))
        return ('cst', 0, 0)
    if t == 'mul':
        a, b = e[1], e[2]
        oa, ob = occ(j, a), occ(j, b)
        if oa:
            if ob:
                return ('add', ('mul', slope3(a, j, N), b), ('mul', shift(a, N), slope3(b, j, N)))
            return ('mul', slope3(a, j, N), b)
        if ob:
            return ('mul', shift(a, N), slope3(b, j, N))
        return ('cst', 0, 0)
    if t == 'neg':
        return ('neg', slope3(e[1], j, N)) if occ(j, e[1]) else ('cst', 0, 0)
    if t == 'conj':
        return ('cst', 0, 0)
    raise ValueError(t)


def share(e, table):
    """the same tree, equal parts stored once (exact_test.py computes every part once; the values do not change)"""
    if e[0] in ('cst', 'var'):
        return table.setdefault(e, e)
    k = (e[0],) + tuple(share(x, table) for x in e[1:])
    return table.setdefault((e[0],) + tuple(id(x) for x in k[1:]), k)
