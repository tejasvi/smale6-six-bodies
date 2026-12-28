import sys
_M, _S, _P, _L = {}, {}, {}, {}

def clear():
    for d in (_M, _S, _P, _L):
        d.clear()

def mask(e):
    q = _M.get(id(e))
    if q is not None:
        return q[1]
    t = e[0]
    m = 0 if t == 'cst' else 1 << e[1] if t == 'var' else mask(e[1]) if len(e) == 2 else mask(e[1]) | mask(e[2])
    _M[id(e)] = (e, m)
    return m

def install():
    GA = sys.modules['gk_aa_v1']
    SC = GA.SC
    Z = ('cst', 0, 0)
    ONE = ('cst', SC, 0)

    def occ(j, e):
        return bool(mask(e) >> j & 1)

    def shift(e, N):
        t = e[0]
        if t == 'cst':
            return e
        k = (id(e), N)
        q = _S.get(k)
        if q is not None:
            return q[1]
        r = ('var', e[1] + N) if t == 'var' else (t, shift(e[1], N)) if len(e) == 2 else (t, shift(e[1], N), shift(e[2], N))
        _S[k] = (e, r)
        return r

    def slope3(e, j, N):
        t = e[0]
        if t == 'cst':
            return Z
        if t == 'var':
            return ONE if e[1] == j else Z
        if t == 'conj':
            return Z
        if not mask(e) >> j & 1:
            return Z
        k = (id(e), j, N)
        q = _P.get(k)
        if q is not None:
            return q[1]
        if t in ('add', 'sub'):
            r = (t, slope3(e[1], j, N), slope3(e[2], j, N))
        elif t == 'neg':
            r = ('neg', slope3(e[1], j, N))
        elif t == 'mul':
            a, b = e[1], e[2]
            if mask(a) >> j & 1:
                r = ('add', ('mul', slope3(a, j, N), b), ('mul', shift(a, N), slope3(b, j, N))) if mask(b) >> j & 1 else ('mul', slope3(a, j, N), b)
            else:
                r = ('mul', shift(a, N), slope3(b, j, N))
        else:
            raise ValueError(t)
        _P[k] = (e, r)
        return r
    GA.occ, GA.shift, GA.slope3 = occ, shift, slope3
    KC = sys.modules.get('npa_kt4_core_v1')
    if KC is not None:
        def to_list(e):
            if e[0] in ('cst', 'var'):
                return list(e)
            q = _L.get(id(e))
            if q is None:
                q = _L[id(e)] = (e, [e[0]] + [to_list(x) for x in e[1:]])
            return q[1]
        KC.to_list = to_list
