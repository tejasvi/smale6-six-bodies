""
import ctypes, os, sys, types
HERE = os.path.dirname(os.path.abspath(__file__)); _lib = ctypes.CDLL(os.path.join(HERE, 'tmfast_core_v3.so')); _f = _lib.tm_cmul; _f.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _f.restype = ctypes.c_int; _g = _lib.tm_l1; _g.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _g.restype = ctypes.c_int
_lib2 = ctypes.CDLL(os.path.join(HERE, 'tmgen_core_v2.so')); _f2 = _lib2.tmg_cmul; _f2.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _f2.restype = ctypes.c_int
_g2 = _lib2.tmg_l1; _g2.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _g2.restype = ctypes.c_int
_KIT2, _EL2 = {}, 1 << 460
_KIT, _LIM, _EL = {}, 1 << 180, 1 << 230; stat = {'fast': 0, 'slow': 0}
_fb = int.from_bytes


def _kit(K, T):
    W, D = K.L.w, K.L.D; nin = D * K.L.w3 + 1; oin = T.oin(K); nb = (W // 8) * nin; ok = K.S == 64 and W % 8 == 0 and W >= 144 and 1 <= D <= 12
    buf = ctypes.create_string_buffer(2 * nb + 160); r = _KIT[(W, D, K.S)] = (ok, D, W // 8, nb, oin, buf, memoryview(buf).cast('B'), min(_LIM, 1 << (W - 2)), T.PM, ctypes.addressof(buf)); return r


def _kit2(K, T):
    W, D = K.L.w, K.L.D; nin = D * K.L.w3 + 1; nb = (W // 8) * nin; ok = W % 8 == 0 and 264 <= W <= 2048 and 8 <= K.S <= 192 and 1 <= D <= 12
    buf = ctypes.create_string_buffer(2 * nb + 320 if ok else 8); r = _KIT2[(W, D, K.S)] = (ok, D, W // 8, nb, T.oin(K), K.S, memoryview(buf).cast('B'), min(1 << 440, 1 << (K.S + 221), 1 << (W - 2)), T.PM, ctypes.addressof(buf), buf); return r


def _mul2(K, x, y, we, T, old):
    L = K.L; k = _KIT2.get((L.w, L.D, K.S)) or _kit2(K, T); a, b = x; c, d = y
    if k[0] and (a.bd + b.bd) * (c.bd + d.bd) < k[7] and 0 <= a.e < _EL2 and 0 <= b.e < _EL2 and 0 <= c.e < _EL2 and 0 <= d.e < _EL2:
        nb, o, mv = k[3], k[4], k[6]
        try:
            q = b''.join(((a.v + o).to_bytes(nb, 'little'), (b.v + o).to_bytes(nb, 'little'), (c.v + o).to_bytes(nb, 'little'), (d.v + o).to_bytes(nb, 'little'), a.e.to_bytes(128, 'little'), b.e.to_bytes(128, 'little'), c.e.to_bytes(128, 'little'), d.e.to_bytes(128, 'little')))
        except OverflowError:
            q = None
        if q is not None and _f2(k[1], k[2], k[5], we, q, k[9]) == 0:
            n2 = 2 * nb; PM = k[8]; stat['fast'] += 1
            return (PM(_fb(mv[:nb], 'little') - o, _fb(mv[n2:n2 + 128], 'little'), _fb(mv[n2 + 256:n2 + 288], 'little')), PM(_fb(mv[nb:n2], 'little') - o, _fb(mv[n2 + 128:n2 + 256], 'little'), _fb(mv[n2 + 288:n2 + 320], 'little')))
    stat['slow'] += 1
    return old(K, x, y)


def _mul(K, x, y, we, T, old):
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T); a, b = x; c, d = y
    if not k[0]: return _mul2(K, x, y, we, T, old)
    if k[0] and (a.bd + b.bd) * (c.bd + d.bd) < k[7] and a.e < _EL and b.e < _EL and c.e < _EL and d.e < _EL and a.e >= 0 and b.e >= 0 and c.e >= 0 and d.e >= 0:
        nb, o, mv = k[3], k[4], k[6]
        try:
            q = b''.join(((a.v + o).to_bytes(nb, 'little'), (b.v + o).to_bytes(nb, 'little'), (c.v + o).to_bytes(nb, 'little'), (d.v + o).to_bytes(nb, 'little'), a.e.to_bytes(64, 'little'), b.e.to_bytes(64, 'little'), c.e.to_bytes(64, 'little'), d.e.to_bytes(64, 'little')))
        except OverflowError:
            q = None
        if q is not None and _f(k[1], k[2], we, q, k[9]) == 0:
            n2 = 2 * nb; PM = k[8]; stat['fast'] += 1
            return (PM(_fb(mv[:nb], 'little') - o, _fb(mv[n2:n2 + 64], 'little'), _fb(mv[n2 + 128:n2 + 144], 'little')), PM(_fb(mv[nb:n2], 'little') - o, _fb(mv[n2 + 64:n2 + 128], 'little'), _fb(mv[n2 + 144:n2 + 160], 'little')))
    stat['slow'] += 1
    return old(K, x, y)


_h = _lib.tm_half; _h.argtypes = [ctypes.c_int] * 4 + [ctypes.c_char_p, ctypes.c_void_p]; _h.restype = ctypes.c_int; _h2 = _lib2.tmg_half; _h2.argtypes = _h.argtypes; _h2.restype = ctypes.c_int
_v = _lib.tm_vec; _v.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _v.restype = ctypes.c_int


def _pres(K, a, hi, x, T, old):
    if x.v == 0: return x
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T); D = L.D; e = D * T.nmon(D)
    if k[0]:
        if x.bd + e < 1 << 115 and a in (0, 1, 2):
            nb = k[3]
            try: q = (x.v + k[4]).to_bytes(nb, 'little')
            except OverflowError: return old(K, a, hi, x)
            if _h(D, k[2], a, 1 if hi else 0, q, k[9]) == 0: return k[8](_fb(k[6][:nb], 'little') - k[4], x.e + e, _fb(k[6][nb:nb + 16], 'little'))
        return old(K, a, hi, x)
    k = _KIT2.get((L.w, D, K.S)) or _kit2(K, T)
    if k[0] and x.bd + e < 1 << 220 and a in (0, 1, 2):
        nb = k[3]
        try: q = (x.v + k[4]).to_bytes(nb, 'little')
        except OverflowError: return old(K, a, hi, x)
        if _h2(D, k[2], a, 1 if hi else 0, q, k[9]) == 0: return k[8](_fb(k[6][:nb], 'little') - k[4], x.e + e, _fb(k[6][nb:nb + 32], 'little'))
    return old(K, a, hi, x)


def vec(K, v, T, np):
    """digits / 2^64 of a packed polynomial of a kit with S = 64 as a float array in the order monos(D); None outside the safe range"""
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T)
    if not k[0]: return None
    o = np.empty(T.nmon(L.D))
    try: q = (v + k[4]).to_bytes(k[3], 'little')
    except OverflowError: return None
    return o if _v(k[1], k[2], q, o.ctypes.data) == 0 else None


def _n1(K, x, T, old):
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T)
    if k[0]:
        try: q = (x.v + k[4]).to_bytes(k[3], 'little')
        except OverflowError: return old(K, x)
        if _g(k[1], k[2], q, k[9]) == 0: return _fb(k[6][:16], 'little')
        return old(K, x)
    k = _KIT2.get((L.w, L.D, K.S)) or _kit2(K, T)
    if k[0]:
        try: q = (x.v + k[4]).to_bytes(k[3], 'little')
        except OverflowError: return old(K, x)
        if _g2(k[1], k[2], q, k[9]) == 0: return _fb(k[6][:32], 'little')
    return old(K, x)


def _c0(K, x, T, old):
    k = _KIT.get((K.L.w, K.L.D, K.S)) or _kit(K, T); v = x.v + k[4]
    return (v & ((1 << K.L.w) - 1)) - (1 << (K.L.w - 1)) if v >= 0 else old(K, x)


def _swap(T, m, name, src, fast):
    f = getattr(m, name, None)
    if not isinstance(f, types.FunctionType) or f.__code__.co_filename.startswith('<tmfast') or f.__closure__ is not None or f.__globals__ is not m.__dict__: return
    m.__dict__['_tmfast_old_' + name] = types.FunctionType(f.__code__, m.__dict__, name + '_old'); m.__dict__['_tmfast_f_' + name] = fast; m.__dict__['_tmfast_mod'] = T; ns = {}
    exec(compile(src, '<tmfast_v5>', 'exec'), ns); f.__code__ = ns[name].__code__


def on2(T):
    _swap(T, T, 'n1', "def n1(K, x):\n    return _tmfast_f_n1(K, x, _tmfast_mod, _tmfast_old_n1)\n", _n1)
    m = sys.modules.get('restr_twin_v1')
    if m is not None and getattr(m, 'T', None) is T: _swap(T, m, 'presT', "def presT(K, a, hi, x):\n    return _tmfast_f_presT(K, a, hi, x, _tmfast_mod, _tmfast_old_presT)\n", _pres)
    for nm in ('mixcheckE_twin_v1', 'm9mixr_twin_v1'):
        m = sys.modules.get(nm)
        if m is not None and getattr(m, 'T', None) is T: _swap(T, m, 'c0', "def c0(K, x):\n    return _tmfast_f_c0(K, x, _tmfast_mod, _tmfast_old_c0)\n", _c0)


def on(T=None):
    ""
    if T is None:
        T = sys.modules.get('mixtm4_twin_v1')
        if T is None:
            sys.path.append('@KIT@/kb/src/s17/mixk/py'); import mixtm4_twin_v1 as T
    if getattr(T, '_tmfast_old', None): on2(T); return T
    T._tmfast_mul = _mul; T._tmfast_mod = T
    if T.cmulC.__closure__ is not None or T.cmulC.__globals__ is not T.__dict__:      
        o1, o2 = T.cmulC, T.cmulS; T._tmfast_old = (o1, o2)
        def cmulC(K, x, y): return _mul(K, x, y, 1, T, o1)
        def cmulS(K, x, y): return _mul(K, x, y, 0, T, o2)
        for m in list(sys.modules.values()):
            d = getattr(m, '__dict__', None)
            if isinstance(d, dict):
                for k, v in list(d.items()):
                    if v is o1: d[k] = cmulC
                    elif v is o2: d[k] = cmulS
        on2(T); return T
    T._tmfast_old = (types.FunctionType(T.cmulC.__code__, T.__dict__, 'cmulC_old'), types.FunctionType(T.cmulS.__code__, T.__dict__, 'cmulS_old'))
    ns = {}; exec("def cmulC(K, x, y):\n    return _tmfast_mul(K, x, y, 1, _tmfast_mod, _tmfast_old[0])\ndef cmulS(K, x, y):\n    return _tmfast_mul(K, x, y, 0, _tmfast_mod, _tmfast_old[1])\n", ns)
    T.cmulC.__code__ = ns['cmulC'].__code__; T.cmulS.__code__ = ns['cmulS'].__code__; on2(T); return T


def check(n=2000, seed=1):
    """n random products per kit against the old code; returns (compared, different)"""
    import random
    T = on(); R = random.Random(seed); bad = tot = 0; sys.path.append('@KIT@/kb/src/s38/py'); import restr_twin_v1 as RT, numpy as np; on2(T)
    for D, W, S in ((2, 192, 64), (3, 192, 64), (5, 192, 64), (5, 160, 64), (7, 192, 64), (12, 192, 64), (12, 224, 64), (3, 512, 128), (5, 512, 128), (7, 512, 128), (12, 512, 128), (5, 384, 128), (4, 320, 96), (7, 640, 160), (6, 512, 64 + 13)):
        K = T.mk_kit(D, S, W); ms = T.monos(D); up = S - 64

        def rp():
            top = R.choice((3, 20, 57, 58, 59, 64, 66, 70, 80, 90)) + (up if R.random() < .85 else 0); v = 0
            for t in ms:
                b = max(0, top - R.choice((0, 0, 3, 8, 15)) * sum(t)); m = R.randint(-(1 << b), 1 << b) if R.random() < .9 else R.choice((0, 1 << b, -(1 << b), (1 << b) - 1)); v += m << (W * T.pexp(K.L, t))
            return T.mkTM(K, v, R.randint(0, 1 << (R.choice((0, 5, 40, 64, 100)) + (up if R.random() < .7 else 0))))
        for _ in range(n // (1 + D * D // 12)):
            x, y = (rp(), rp()), (rp(), rp())
            for g, o in ((T.cmulC, T._tmfast_old[0]), (T.cmulS, T._tmfast_old[1])):
                tot += 1; bad += g(K, x, y) != o(K, x, y)
            for z in x + y + (T.padd(K, x[0], y[1]), T.psub(K, x[1], y[0])):
                tot += 1; bad += T.n1(K, z) != T.__dict__['_tmfast_old_n1'](K, z)
                for a in range(3):
                    for hi in (False, True): tot += 1; bad += RT.presT(K, a, hi, z) != RT.__dict__['_tmfast_old_presT'](K, a, hi, z)
                if S == 64:
                    q = vec(K, z.v, T, np); dg = T.digits(K, z); tot += 1; bad += q is not None and [float(x) for x in q] != [dg[t] / 2 ** 64 for t in T.monos(D)]
    return tot, bad


if __name__ == '__main__':
    import time
    t = time.time(); r = check(int(sys.argv[1]) if len(sys.argv) > 1 else 300); print('compared, different:', r, 'fast / slow calls', stat, '%.1f s' % (time.time() - t))
    T = on(); K = T.mk_kit(5, 64, 192); x = (T.plin(K, 1 << 63, 1 << 60, 0), T.plin(K, 1 << 62, 1 << 60, 1)); y = T._tmfast_old[0](K, x, x)
    for nm, g in (('old', T._tmfast_old[0]), ('new', T.cmulC)):
        t = time.time(); m = 200 if nm == 'old' else 5000
        for _ in range(m): g(K, y, y)
        print(nm, '%.1f microseconds per product (order 5)' % ((time.time() - t) / m * 1e6))
