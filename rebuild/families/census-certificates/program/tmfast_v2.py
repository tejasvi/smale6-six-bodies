"""The products of the packed Taylor polynomials in C (tmfast_v2.c), same whole numbers as in Python; what lies outside the safe range runs the Python code. on(T) switches it on for the module T."""
import ctypes, os, sys, types
HERE = os.path.dirname(os.path.abspath(__file__))


def _load():
    """the C routine: env TMFAST_SO = a compiled library, else tmfast_v2.c is compiled into a temporary folder (needs gcc 14 or later or clang; without one the import fails and the Python products stay)"""
    so = os.environ.get('TMFAST_SO')
    if so: return ctypes.CDLL(so)
    import subprocess, tempfile, shutil
    d = tempfile.mkdtemp()
    try:
        for cc in ('gcc', 'clang', 'cc'):
            if shutil.which(cc) and subprocess.run([cc, '-O2', '-std=gnu2x', '-shared', '-fPIC', '-o', d + '/t.so', HERE + '/tmfast_v2.c'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0: return ctypes.CDLL(d + '/t.so')
        raise ImportError('no C compiler for tmfast_v2.c')
    finally: shutil.rmtree(d, ignore_errors=True)


_lib = _load(); _f = _lib.tm_cmul; _f.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _f.restype = ctypes.c_int; _g = _lib.tm_l1; _g.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]; _g.restype = ctypes.c_int
_KIT, _LIM, _EL = {}, 1 << 180, 1 << 230; stat = {'fast': 0, 'slow': 0}
_fb = int.from_bytes


def _kit(K, T):
    W, D = K.L.w, K.L.D; nin = D * K.L.w3 + 1; oin = T.oin(K); nb = (W // 8) * nin; ok = K.S == 64 and W % 8 == 0 and W >= 144 and 1 <= D <= 12
    buf = ctypes.create_string_buffer(2 * nb + 160); r = _KIT[(W, D, K.S)] = (ok, D, W // 8, nb, oin, buf, memoryview(buf).cast('B'), min(_LIM, 1 << (W - 2)), T.PM, ctypes.addressof(buf)); return r


def _mul(K, x, y, we, T, old):
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T); a, b = x; c, d = y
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


def _n1(K, x, T, old):
    L = K.L; k = _KIT.get((L.w, L.D, K.S)) or _kit(K, T)
    if k[0]:
        try: q = (x.v + k[4]).to_bytes(k[3], 'little')
        except OverflowError: return old(K, x)
        if _g(k[1], k[2], q, k[9]) == 0: return _fb(k[6][:16], 'little')
    return old(K, x)


def _c0(K, x, T, old):
    k = _KIT.get((K.L.w, K.L.D, K.S)) or _kit(K, T); v = x.v + k[4]
    return (v & ((1 << K.L.w) - 1)) - (1 << (K.L.w - 1)) if v >= 0 else old(K, x)


def _swap(T, m, name, src, fast):
    f = getattr(m, name, None)
    if not isinstance(f, types.FunctionType) or f.__code__.co_filename.startswith('<tmfast'): return
    m.__dict__['_tmfast_old_' + name] = types.FunctionType(f.__code__, m.__dict__, name + '_old'); m.__dict__['_tmfast_f_' + name] = fast; m.__dict__['_tmfast_mod'] = T; ns = {}
    exec(compile(src, '<tmfast_v2>', 'exec'), ns); f.__code__ = ns[name].__code__


def on2(T):
    _swap(T, T, 'n1', "def n1(K, x):\n    return _tmfast_f_n1(K, x, _tmfast_mod, _tmfast_old_n1)\n", _n1)
    for nm in ('mixcheckE_twin_v1', 'm9mixr_twin_v1'):
        m = sys.modules.get(nm)
        if m is not None and getattr(m, 'T', None) is T: _swap(T, m, 'c0', "def c0(K, x):\n    return _tmfast_f_c0(K, x, _tmfast_mod, _tmfast_old_c0)\n", _c0)


def on(T=None):
    """switch on for the module T (default: mixtm4_twin_v1)"""
    if T is None:
        T = sys.modules.get('mixtm4_twin_v1')
        if T is None: import mixtm4_twin_v1 as T
    if getattr(T, '_tmfast_old', None): on2(T); return T
    T._tmfast_old = (types.FunctionType(T.cmulC.__code__, T.__dict__, 'cmulC_old'), types.FunctionType(T.cmulS.__code__, T.__dict__, 'cmulS_old')); T._tmfast_mul = _mul; T._tmfast_mod = T
    ns = {}; exec("def cmulC(K, x, y):\n    return _tmfast_mul(K, x, y, 1, _tmfast_mod, _tmfast_old[0])\ndef cmulS(K, x, y):\n    return _tmfast_mul(K, x, y, 0, _tmfast_mod, _tmfast_old[1])\n", ns)
    T.cmulC.__code__ = ns['cmulC'].__code__; T.cmulS.__code__ = ns['cmulS'].__code__; on2(T); return T
