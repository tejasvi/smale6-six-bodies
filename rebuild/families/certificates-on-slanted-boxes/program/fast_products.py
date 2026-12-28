"""Puts the compiled products of fast_products.c in the place of cmulC, cmulS, n1 (taylor_models.py) and c0 (enclosures.py). Outside of the safe range, and when no library is at hand, the Python code runs: the same integers, only slower."""
import ctypes, types
KIT, LIM, EL = {}, 1 << 180, 1 << 230; fb = int.from_bytes


def on(library, T, E):
    lib = ctypes.CDLL(library); f, g = lib.product, lib.size_of
    f.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; f.restype = ctypes.c_int; g.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; g.restype = ctypes.c_int

    def kit(K):
        W, D = K.L.w, K.L.D; nin = D * K.L.w3 + 1; ok = K.S == 64 and W % 8 == 0 and 144 <= W and 1 <= D <= 12; nb = (W // 8) * nin
        buf = ctypes.create_string_buffer(2 * nb + 160 if ok else 8); r = KIT[W, D, K.S] = (ok, D, W // 8, nb, T.oin(K), buf, memoryview(buf).cast('B'), min(LIM, 1 << (W - 2)), ctypes.addressof(buf)); return r

    def old(name, m):
        q = getattr(m, name); return types.FunctionType(q.__code__, m.__dict__, name + '_python')
    oldC, oldS, oldn, oldc = old('cmulC', T), old('cmulS', T), old('n1', T), old('c0', E)

    def mul(K, x, y, we, py):
        k = KIT.get((K.L.w, K.L.D, K.S)) or kit(K); a, b = x; c, d = y
        if k[0] and (a.bd + b.bd) * (c.bd + d.bd) < k[7] and all(0 <= p.e < EL for p in (a, b, c, d)):
            nb, o, mv = k[3], k[4], k[6]
            try: q = b''.join([(p.v + o).to_bytes(nb, 'little') for p in (a, b, c, d)] + [p.e.to_bytes(64, 'little') for p in (a, b, c, d)])
            except OverflowError: q = None
            if q is not None and f(k[1], k[2], we, q, k[8]) == 0:
                n2 = 2 * nb; return (T.PM(fb(mv[:nb], 'little') - o, fb(mv[n2:n2 + 64], 'little'), fb(mv[n2 + 128:n2 + 144], 'little')), T.PM(fb(mv[nb:n2], 'little') - o, fb(mv[n2 + 64:n2 + 128], 'little'), fb(mv[n2 + 144:n2 + 160], 'little')))
        return py(K, x, y)

    def size(K, x):
        k = KIT.get((K.L.w, K.L.D, K.S)) or kit(K)
        if k[0]:
            try: q = (x.v + k[4]).to_bytes(k[3], 'little')
            except OverflowError: return oldn(K, x)
            if g(k[1], k[2], q, k[8]) == 0: return fb(k[6][:16], 'little')
        return oldn(K, x)

    def first(K, x):
        k = KIT.get((K.L.w, K.L.D, K.S)) or kit(K); v = x.v + k[4]; return (v & ((1 << K.L.w) - 1)) - (1 << (K.L.w - 1)) if v >= 0 else oldc(K, x)

    def put(m, name, fast):      # every reference to the old function runs the new one: its code is replaced in place
        q = getattr(m, name); m.__dict__['fast_' + name] = fast; n = q.__code__.co_argcount; v = ', '.join('abc'[:n]); d = {}; exec('def %s(%s):\n    return fast_%s(%s)\n' % (name, v, name, v), d); q.__code__ = d[name].__code__
    put(T, 'cmulC', lambda K, x, y: mul(K, x, y, 1, oldC)); put(T, 'cmulS', lambda K, x, y: mul(K, x, y, 0, oldS)); put(T, 'n1', size); put(E, 'c0', first)
