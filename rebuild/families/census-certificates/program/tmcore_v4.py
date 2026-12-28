"""The Newton iteration for centre and preconditioner and the numbers of the box test in C (tmcore_v4.c), same whole numbers as mixcore_twin_v4.newton and checkCore; what lies outside the safe range runs the Python code. on(T, C) switches it on."""
import ctypes, os, struct
HERE = os.path.dirname(os.path.abspath(__file__)); OP = {'v': 0, 'c': 1, 'a': 2, 's': 3, 'm': 4, 'n': 5, 'k': 6, 'p': 7, 'd': 8}; _P = {}; stat = {'fast': 0, 'slow': 0}


def _load():
    """env TMCORE_SO = a compiled library, else tmcore_v4.c is compiled into a temporary folder (gcc 14 or later or clang)"""
    so = os.environ.get('TMCORE_SO')
    if so: return ctypes.CDLL(so)
    import subprocess, tempfile, shutil
    d = tempfile.mkdtemp()
    try:
        for cc in ('gcc', 'clang', 'cc'):
            if shutil.which(cc) and subprocess.run([cc, '-O2', '-std=gnu2x', '-shared', '-fPIC', '-o', d + '/c.so', HERE + '/tmcore_v4.c'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0: return ctypes.CDLL(d + '/c.so')
        raise ImportError('no C compiler for tmcore_v4.c')
    finally: shutil.rmtree(d, ignore_errors=True)


_L = _load(); _N, _C, _E, _V = _L.tc_newton, _L.tc_core, _L.tc_env, _L.tc_values; _N.restype = _C.restype = _E.restype = _V.restype = ctypes.c_int
raw16 = lambda v: v.to_bytes(16, 'little', signed=True); fb = int.from_bytes


def _prog(prog, out):
    k = (id(prog), id(out) if out else 0); r = _P.get(k)
    if r is None:
        f = []
        for i in prog: a = list(i[1:]) + [0, 0, 0]; f += [OP[i[0]], a[0], a[1], a[2]]
        r = _P[k] = ((ctypes.c_int64 * len(f))(*f), len(prog), (ctypes.c_int * len(out))(*out), prog, out)
    return r


def on(T, C, E=None):
    old_n, old_c = C.newton, C.checkCore; PM = T.PM
    nb = lambda K: (K.L.w // 8) * (K.L.D * K.L.w3 + 1)

    def fit(K): return K.S == 64 and K.L.w % 8 == 0 and K.L.w >= 144

    def put(K, p):
        n = nb(K); return (p.v + T.oin(K)).to_bytes(n, 'little') + p.e.to_bytes(64, 'little') + p.bd.to_bytes(16, 'little')

    last = {}

    def newton(Ks, k, nu, xdeg, ydeg, pc, h, x0, y0, prog, out):
        key = (Ks[xdeg].L.w, k, nu, xdeg, ydeg, tuple(pc), tuple(h), tuple(map(tuple, x0)), tuple(tuple(map(tuple, r)) for r in y0), id(prog)); r = last.get(key)
        if r is None:
            if len(last) > 11: last.pop(next(iter(last)))
            r = last[key] = newton1(Ks, k, nu, xdeg, ydeg, pc, h, x0, y0, prog, out)
        return r

    def newton1(Ks, k, nu, xdeg, ydeg, pc, h, x0, y0, prog, out):
        KX, KY = Ks[xdeg], Ks[ydeg]
        if fit(KX) and len(x0) == nu and len(y0) == nu and all(len(r) == nu for r in y0) and 1 <= ydeg <= 7 and 1 <= xdeg <= 12:
            try:
                q = b''.join([raw16(v) for v in pc] + [raw16(v) for v in h] + [raw16(v) for p in x0 for v in p] + [raw16(v) for r in y0 for p in r for v in p]); P = _prog(prog, out); lx, ly = nb(KX) + 80, nb(KY) + 80
                buf = ctypes.create_string_buffer(2 * nu * lx + 2 * nu * nu * ly)
                if _N(KX.L.w // 8, k, nu, len(pc), xdeg, ydeg, P[0], P[1], P[2], q, buf) == 0:
                    m = memoryview(buf).cast('B'); ox, oy = T.oin(KX), T.oin(KY); stat['fast'] += 1

                    def get(at, l, o): e = at + l - 80; return PM(fb(m[at:e], 'little') - o, fb(m[e:e + 64], 'little'), fb(m[e + 64:e + 80], 'little'))
                    X = [(get(2 * j * lx, lx, ox), get((2 * j + 1) * lx, lx, ox)) for j in range(nu)]; b = 2 * nu * lx
                    return X, [[(get(b + 2 * (i * nu + j) * ly, ly, oy), get(b + (2 * (i * nu + j) + 1) * ly, ly, oy)) for j in range(nu)] for i in range(nu)]
            except OverflowError: pass
        stat['slow'] += 1; return old_n(Ks, k, nu, xdeg, ydeg, pc, h, x0, y0, prog, out)

    def checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
        if fit(KR) and len(X) == nu and len(Y) == nu and all(len(r) == nu for r in Y) and len(rR) == nu and len(rI) == nu:
            try:
                q = b''.join([raw16(v) for v in pc] + [raw16(v) for v in h] + [raw16(v) for v in rR] + [raw16(v) for v in rI] + [put(KC, p) for z in X for p in z] + [put(KY, p) for r in Y for z in r for p in z]); P = _prog(prog, out)
                buf = ctypes.create_string_buffer(64 * (2 * nu + 2 * nu * nu))
                if _C(KR.L.w // 8, k, nu, len(pc), KR.L.D, KM.L.D, KC.L.D, KY.L.D, P[0], P[1], P[2], q, buf) == 0:
                    m = memoryview(buf).cast('B'); v = [fb(m[64 * i:64 * i + 64], 'little') for i in range(2 * nu + 2 * nu * nu)]; A = v[:2 * nu]; M = v[2 * nu:]; stat['fast'] += 1
                    re = [[M[2 * (a * nu + b)] for b in range(nu)] for a in range(nu)]; im = [[M[2 * (a * nu + b) + 1] for b in range(nu)] for a in range(nu)]
                    B = [re[a] + im[a] for a in range(nu)] + [im[a] + re[a] for a in range(nu)]; rad = list(rR) + list(rI); ok = all(r > 0 for r in rad); worst = 0.0; S = 1 << KR.S
                    for a in range(2 * nu):
                        l, r = A[a] * S + sum(x * y for x, y in zip(B[a], rad)), rad[a] * S
                        if not l < r: ok = False
                        if r > 0: worst = max(worst, l / r)
                    return (ok, worst, A, B) if detail else ok
            except OverflowError: pass
        stat['slow'] += 1; return old_c(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail)
    class Regs:
        """the values of a program, taken out of the C buffer when they are asked for"""
        def __init__(s, buf, n, l, o): s.b, s.n, s.l, s.o, s.d = memoryview(buf).cast('B'), n, l, o, {}

        def __len__(s): return s.n

        def __getitem__(s, i):
            if i not in s.d:
                z = []
                for at in (2 * i * s.l, (2 * i + 1) * s.l): e = at + s.l - 80; z.append(PM(fb(s.b[at:e], 'little') - s.o, fb(s.b[e:e + 64], 'little'), fb(s.b[e + 64:e + 80], 'little')))
                s.d[i] = tuple(z)
            return s.d[i]
    old_v, seen = C.tvalues, [None, None, None]

    def tvalues(O, env, prog):
        K = getattr(O, 'K', None)
        if K is not None and not O.series and fit(K) and K.L.D >= 1 and prog and len(env) <= 64:
            try:
                if seen[0] is not env or seen[1] is not K: seen[:] = [env, K, b''.join(put(K, p) for z in env for p in z)]
                P = _prog(prog, ()); l = nb(K) + 80; buf = ctypes.create_string_buffer(2 * len(prog) * l)
                if _V(K.L.w // 8, K.L.D, len(env), P[0], P[1], seen[2], buf) == 0: stat['fast'] += 1; return Regs(buf, len(prog), l, T.oin(K))
            except (OverflowError, KeyError): pass
        stat['slow'] += 1; return old_v(O, env, prog)
    C.newton, C.checkCore, C.tvalues = newton, checkCore, tvalues
    if E is None: return
    old_x, old_e = E.xR, E.envMof

    def xR(KR, KC, X): return ('X', KC, X)          # only the environment below reads it

    def envMof(KR, KM, nu, pc, h, rR, rI, XR):
        KC, X = XR[1], XR[2]
        if fit(KM) and KC.L.w == KM.L.w == KR.L.w and KC.L.D <= KR.L.D and len(X) == nu:
            try:
                q = b''.join([raw16(v) for v in rR] + [raw16(v) for v in rI] + [put(KC, p) for z in X for p in z]); l = nb(KM) + 80; buf = ctypes.create_string_buffer(2 * nu * l)
                if _E(KM.L.w // 8, nu, KC.L.D, KM.L.D, q, buf) == 0:
                    m = memoryview(buf).cast('B'); o = T.oin(KM); stat['fast'] += 1; V = []
                    for j in range(2 * nu): e = (j + 1) * l - 80; V.append(PM(fb(m[j * l:e], 'little') - o, fb(m[e:e + 64], 'little'), fb(m[e + 64:e + 80], 'little')))
                    return C.parEnv(KM, pc, h) + [(V[2 * j], V[2 * j + 1]) for j in range(nu)]
            except OverflowError: pass
        stat['slow'] += 1; return old_e(KR, KM, nu, pc, h, rR, rI, old_x(KR, KC, X))
    E.xR, E.envMof = xR, envMof
