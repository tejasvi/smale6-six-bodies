_LAY = {}


def install(T, check=False):
    old = getattr(T, '_digits_original', None) or T.digits
    T._digits_original = old
    tonat, oin, monos, pexp = T.tonat, T.oin, T.monos, T.pexp

    def digits(K, x):
        L = K.L; w = L.w
        e = _LAY.get(id(L))
        if e is None or e[0] is not L:
            lst = [(t, pexp(L, t)) for t in monos(L.D)]
            e = _LAY[id(L)] = (L, w, L.D, lst, max(p for _, p in lst) + 1)
        if w & 7 or e[1] != w or e[2] != L.D:
            return old(K, x)
        wb = w >> 3; z = tonat(x.v + oin(K)); off = 1 << (w - 1); fb = int.from_bytes
        b = z.to_bytes(max((z.bit_length() + 7) >> 3, e[4] * wb), 'little')
        r = {t: fb(b[p * wb:p * wb + wb], 'little') - off for t, p in e[3]}
        if check:
            digits.n += 1
            if r != old(K, x) or list(r) != list(old(K, x)): raise AssertionError('fastdigits differs from the original')
        return r
    digits.n = 0
    T.digits = digits
    return digits
