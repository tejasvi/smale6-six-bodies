""
import ctypes, os, sys, inspect
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(os.path.join(HERE, 'mkcore_v2.so' if os.path.exists(os.path.join(HERE, 'mkcore_v2.so')) else 'mkcore_v1.so')); P = ctypes.c_void_p; I = ctypes.c_int
stat = {'fcheck': 0, 'fcheck_old': 0, 'newton': 0, 'newton_old': 0, 'coreA': 0, 'coreM': 0, 'core_old': 0}
_fb = int.from_bytes


def as_16_bytes(vals): return b''.join(int(v).to_bytes(16, 'little', signed=True) for v in vals)


def _i32(l): return (ctypes.c_int * len(l))(*l)


def _f64(l): return (ctypes.c_double * len(l))(*l)


_FP = {}


def fprog(pr):
    r = _FP.get(id(pr))
    if r is None:
        op, a, b, cr, ci = [], [], [], [], []; code = {'c': 0, 'v': 1, 'a': 2, 'm': 3, 'n': 4}
        for ins in pr.ins:
            op.append(code[ins[0]]); c = ins[1] if ins[0] == 'c' else 0; cr.append(complex(c).real); ci.append(complex(c).imag); a.append(0 if ins[0] == 'c' else ins[1]); b.append(ins[2] if ins[0] in 'am' else 0)
        r = _FP[id(pr)] = (len(op), _i32(op), _i32(a), _i32(b), _f64(cr), _f64(ci), _i32(pr.out), pr)
    return r


def fcheck(eng, x0, pc, h, cfg):
    cd, yd, gR, gM = cfg; n = eng.n
    if n > 16 or eng.k != 3 or max(cfg) > 12: stat['fcheck_old'] += 1; return _old['fcheck'](eng, x0, pc, h, cfg)
    try:
        x0 = [complex(z) for z in x0]; J0 = np.array(eng.fJ(*pc, *x0), dtype=complex); Y0 = np.linalg.inv(J0)
    except Exception:  # noqa: BLE001
        return False, float('nan')
    R, J = fprog(eng.rows), fprog(eng.jac); Yr, Yi = np.ascontiguousarray(Y0.real), np.ascontiguousarray(Y0.imag); res = (ctypes.c_double * 2)()
    rc = L.mk_fcheck(I(n), I(R[0]), R[1], R[2], R[3], R[4], R[5], R[6], I(J[0]), J[1], J[2], J[3], J[4], J[5], J[6], _f64([v for z in x0 for v in (z.real, z.imag)]), Yr.ctypes.data_as(P), Yi.ctypes.data_as(P), _f64([float(v) for v in pc]), _f64([float(v) for v in h]), I(cd), I(yd), I(gR), I(gM), res)
    stat['fcheck'] += 1
    if rc == 0: return bool(res[0]), float(res[1])
    if rc == 2: return _old['fcheck'](eng, x0, pc, h, cfg)
    return False, float('nan')


_XP = {}


def xprog(prog, out):
    r = _XP.get(id(prog))
    if r is None or r[-2] is not prog:
        op, a, b, kr, ki = [], [], [], [], []; code = {'v': 0, 'c': 1, 'a': 2, 's': 3, 'm': 4, 'n': 5, 'k': 6, 'p': 7}
        for q in prog:
            t = q[0]; op.append(code[t]); a.append(0 if t == 'c' else q[1]); b.append(q[2] if t in 'asmp' else 0); kr.append(q[1] if t == 'c' else q[2] if t == 'k' else 0); ki.append(q[2] if t == 'c' else q[3] if t == 'k' else 0)
        good = all(-(1 << 40) < v < 1 << 40 for v in kr + ki) and all(0 <= x < k for k, (o, x) in enumerate(zip(op, a)) if o > 1) and all(0 <= y < k for k, (o, y) in enumerate(zip(op, b)) if o in (2, 3, 4)) and all(y >= 2 for o, y in zip(op, b) if o == 7)
        r = _XP[id(prog)] = (good, len(op), _i32(op), _i32(a), _i32(b), (ctypes.c_int64 * len(kr))(*kr), (ctypes.c_int64 * len(ki))(*ki), _i32(out), max([x for o, x in zip(op, a) if o == 0] + [0]), prog, list(out))
    return r


class YH(list):
    """the preconditioner that lies in the C library; args = what the old code needs"""
    __slots__ = ('args', 'X', 'A', 'old')


_cur = [None]


def small(vals): return all(-(1 << 115) < v < 1 << 115 for v in vals)


def newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prog, out):
    T = _old['T']; Q = xprog(prog, out); K = Ks[cdeg] if cdeg < len(Ks) else None; f0 = [v for z in x0 for v in z]; f1 = [v for r in y0 for z in r for v in z]
    if K is not None and Q[0] and k == 3 and len(pc) == 3 and nu <= 16 and Q[8] < 3 + nu and 1 <= cdeg <= 12 and 1 <= ydeg <= 12 and K.S == 64 and K.L.w >= 160 and K.L.w % 8 == 0 and len(out) == nu and small(list(pc) + list(h) + f0 + f1):
        rc = L.mk_newton(I(nu), I(Q[1]), Q[2], Q[3], Q[4], Q[5], Q[6], Q[7], as_16_bytes(pc), as_16_bytes(h), as_16_bytes(f0), as_16_bytes(f1), I(cdeg), I(ydeg))
        if rc == 0:
            wb = K.L.w // 8; nin = K.L.D * K.L.w3 + 1; buf = ctypes.create_string_buffer(nin * wb); eb = ctypes.create_string_buffer(32); oi = T.oin(K); X = []; mv = memoryview(buf)
            for i in range(nu):
                z = []
                for p in (0, 1): L.mk_getX(I(i), I(p), I(K.L.w2), I(K.L.w3), I(wb), buf, eb); z.append(T.PM(_fb(mv, 'little') - oi, _fb(eb.raw[:16], 'little'), _fb(eb.raw[16:], 'little')))
                X.append((z[0], z[1]))
            Y = YH(); Y.args = (Ks, k, nu, cdeg, ydeg, list(pc), list(h), x0, y0, prog, out); Y.X = X; Y.A = {}; Y.old = None; _cur[0] = Y; stat['newton'] += 1
            if CHECK: check_newton(Y)
            return X, Y
    stat['newton_old'] += 1; _cur[0] = None
    return _old['newton'](Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prog, out)


def oldXY(Y):
    if Y.old is None: Y.old = _old['newton'](*Y.args)
    return Y.old


def coreA(KR, k, nu, prog, out, pc, h, Y):
    key = (KR.L.D, KR.L.w); r = Y.A.get(key)
    if r is None:
        Q = xprog(prog, out); A = ctypes.create_string_buffer(32 * nu); rc = L.mk_coreA(I(nu), I(Q[1]), Q[2], Q[3], Q[4], Q[5], Q[6], Q[7], as_16_bytes(pc), as_16_bytes(h), I(KR.L.D), A)
        r = Y.A[key] = None if rc else [_fb(A.raw[16 * i:16 * i + 16], 'little') for i in range(2 * nu)]; stat['coreA'] += 1
    return r


def _fits(KR, KM, k, nu, prog, out, pc, h, X, Y): return isinstance(Y, YH) and _cur[0] is Y and Y.X is X and Y.args[9] is prog and list(out) == list(Y.args[10]) and list(pc) == Y.args[5] and list(h) == Y.args[6] and KR.S == 64 and KM.S == 64 and KR.L.w >= 160 and KM.L.w >= 160 and max(KR.L.D, KM.L.D) <= 12


def checkA(KR, KM, KC, KY, k, nu, prog, out, pc, h, X, Y):
    """the residual part of checkCore (it does not depend on the radii)"""
    if _fits(KR, KM, k, nu, prog, out, pc, h, X, Y):
        A = coreA(KR, k, nu, prog, out, pc, h, Y)
        if A is not None: return A
    return checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, [1] * nu, [1] * nu, X, Y, detail=True)[2]


def checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
    if _fits(KR, KM, k, nu, prog, out, pc, h, X, Y) and small(list(rR) + list(rI)) and min(list(rR) + list(rI)) >= 0:
        A = coreA(KR, k, nu, prog, out, pc, h, Y)
        if A is not None:
            Q = xprog(prog, out); M = ctypes.create_string_buffer(32 * nu * nu); rc = L.mk_coreM(I(nu), I(Q[1]), Q[2], Q[3], Q[4], Q[5], Q[6], Q[7], as_16_bytes(pc), as_16_bytes(h), as_16_bytes(rR), as_16_bytes(rI), I(KM.L.D), M)
            if rc == 0:
                stat['coreM'] += 1; raw = M.raw; m = [_fb(raw[16 * i:16 * i + 16], 'little') for i in range(2 * nu * nu)]; re = [m[2 * nu * a:2 * nu * (a + 1):2] for a in range(nu)]; im = [m[2 * nu * a + 1:2 * nu * (a + 1):2] for a in range(nu)]
                Bm = [re[a] + im[a] for a in range(nu)] + [im[a] + re[a] for a in range(nu)]; rad = list(rR) + list(rI); ok = all(r > 0 for r in rad); worst = 0.0; S = 2 ** KR.S
                for a in range(2 * nu):
                    lhs = A[a] * S + sum(x * y for x, y in zip(Bm[a], rad)); rhs = rad[a] * S
                    if not lhs < rhs: ok = False
                    if rhs > 0: worst = max(worst, lhs / rhs)
                if CHECK:
                    q = _old['checkCore'](KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, *oldXY(Y), detail=True); assert q == (ok, worst, A, Bm), 'checkCore differs'
                return (ok, worst, A, Bm) if detail else ok
    stat['core_old'] += 1
    if isinstance(Y, YH): X, Y = oldXY(Y)
    return _old['checkCore'](KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=detail)


def check_newton(Y): assert oldXY(Y)[0] == Y.X, 'newton differs'


# ------------------------------------------------ the engine of the float test, one step late: centre_series and y_series only note their arguments, check runs all three in C
class LX(list):
    """centre of Engine.centre_series; computed by the old code only when somebody looks into it"""
    __slots__ = ('eng', 'args', 'm')

    def mat(self):
        if self.m is None: self.m = _old['centre'](self.eng, *self.args)[1]
        return self.m

    def __iter__(self): return iter(self.mat())
    def __getitem__(self, i): return self.mat()[i]
    def __len__(self): return self.eng.n
    def __bool__(self): return True


class LY(list):
    __slots__ = ('X', 'args', 'm')

    def mat(self):
        if self.m is None: self.m = _old['yser'](self.X.eng, self.X.mat(), *self.args)[1]
        return self.m

    def __iter__(self): return iter(self.mat())
    def __getitem__(self, i): return self.mat()[i]
    def __len__(self): return self.X.eng.n
    def __bool__(self): return True


class LR(tuple):
    """(ok, ratio, r, A, Bm); the last three by the old code when somebody looks at them"""
    def __new__(cls, two, more):
        s = tuple.__new__(cls, two); s.more = more; return s

    def full(self): return self.more()

    def __getitem__(self, i):
        if isinstance(i, slice):
            if i.start in (None, 0) and i.stop is not None and 0 <= i.stop <= 2 and i.step in (None, 1): return tuple.__getitem__(self, i)
            return tuple(self.full())[i]
        return tuple.__getitem__(self, i) if 0 <= i < 2 else self.full()[i]

    def __iter__(self): return iter(self.full())
    def __len__(self): return 5


def e_centre(self, x0, pc, h, cdeg, iters=None):
    if iters is not None or self.n > 16 or self.k != 3 or not 0 < cdeg <= 12: return _old['centre'](self, x0, pc, h, cdeg, iters)
    X = LX(); X.eng = self; X.args = (list(x0), list(pc), list(h), cdeg); X.m = None; return _old['HP'].Basis(self.k, cdeg), X


def e_yser(self, X, pc, h, ydeg, iters=5):
    if isinstance(X, LX) and X.eng is self and iters == 5 and list(pc) == X.args[1] and list(h) == X.args[2] and 0 < ydeg <= 12: Y = LY(); Y.X = X; Y.args = (list(pc), list(h), ydeg); Y.m = None; return _old['HP'].Basis(self.k, ydeg), Y
    return _old['yser'](self, X.mat() if isinstance(X, LX) else X, pc, h, ydeg, iters)


def e_check(self, X, Y, pc, h, gR, gM, exact_hi=False, rinit=None, iters=6, verbose=False):
    old = lambda: _old['check'](self, X.mat() if isinstance(X, LX) else X, Y.mat() if isinstance(Y, LY) else Y, pc, h, gR, gM, exact_hi, rinit, iters, verbose)
    if not (isinstance(X, LX) and isinstance(Y, LY) and Y.X is X and X.eng is self and not exact_hi and rinit is None and iters == 6 and list(pc) == X.args[1] and list(h) == X.args[2] and max(gR, gM) <= 12): return old()
    x0 = [complex(z) for z in X.args[0]]; J0 = np.array(self.fJ(*pc, *x0), dtype=complex); Y0 = np.linalg.inv(J0); rc, ok, ratio = _fc(self, x0, Y0, pc, h, (X.args[3], Y.args[2], gR, gM))
    if rc == 1: raise np.linalg.LinAlgError('singular')
    if rc == 2: return old()
    return LR((ok, ratio) if rc == 0 else (False, float('nan')), old)


def _fc(eng, x0, Y0, pc, h, cfg):
    cd, yd, gR, gM = cfg; n = eng.n; R, J = fprog(eng.rows), fprog(eng.jac); Yr, Yi = np.ascontiguousarray(Y0.real), np.ascontiguousarray(Y0.imag); res = (ctypes.c_double * 2)(); stat['fcheck'] += 1
    rc = L.mk_fcheck(I(n), I(R[0]), R[1], R[2], R[3], R[4], R[5], R[6], I(J[0]), J[1], J[2], J[3], J[4], J[5], J[6], _f64([v for z in x0 for v in (z.real, z.imag)]), Yr.ctypes.data_as(P), Yi.ctypes.data_as(P), _f64([float(v) for v in pc]), _f64([float(v) for v in h]), I(cd), I(yd), I(gR), I(gM), res)
    return rc, bool(res[0]), float(res[1])


def checkE(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
    """mixcheckE_twin_v1.checkE; with all radii 1 only the residual part is computed when ONES_A is set (the callers that ask so use nothing else)"""
    CE = _old['CE']
    if _fits(KR, KM, k, nu, prog, out, pc, h, X, Y) and KC is Y.args[0][Y.args[3]] and len(rR) == nu and len(rI) == nu:
        if ONES_A and detail and all(r == 1 for r in rR) and all(r == 1 for r in rI):
            A = coreA(KR, k, nu, prog, out, pc, h, Y)
            if A is not None: return False, float('inf'), A, None, None
        r = checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=True)
        if not detail: return r[0]
        e = Y.A.get('XR')
        if e is None: e = Y.A['XR'] = CE.xR(KR, KC, X)
        q = (*r, CE.envMof(KR, KM, nu, pc, h, rR, rI, e))
        if CHECK: assert _old['checkE'](KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, *oldXY(Y), detail=True) == q, 'checkE differs'
        return q
    if isinstance(Y, YH): X, Y = oldXY(Y)
    return _old['checkE'](KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=detail)


ONES_A = False


def _basis(HP):
    keep = {}; binit = HP.Basis.__init__

    def init(self, k, g):
        d = keep.get((k, g))
        if d is None: binit(self, k, g); keep[(k, g)] = self.__dict__
        else: self.__dict__ = d
    HP.Basis.__init__ = init


def _digits(T):
    def oin(K):
        r = _oi.get(K.L)
        if r is None: r = _oi[K.L] = T.oin(K)
        return r

    def digits(K, x):
        w = K.L.w
        if w % 8: return _old['digits'](K, x)
        z = x.v + oin(K); z = z if z > 0 else 0; wb = w // 8; nb = max((z.bit_length() + 7) // 8, (K.L.D * K.L.w3 + 1) * wb); q = z.to_bytes(nb, 'little'); off = 1 << (w - 1)
        return {t: _fb(q[(p := T.pexp(K.L, t) * wb):p + wb], 'little') - off for t in T.monos(K.L.D)}
    _old['digits'] = T.digits; T.digits = digits


def on_gen(T, C, CE, HP):
    """for the generator of single certificates (hotm_gen_v4f): engine, newton, checkE"""
    global ONES_A
    if _old: return
    _old.update(T=T, HP=HP, CE=CE, newton=C.newton, checkCore=C.checkCore, checkE=CE.checkE, centre=HP.Engine.centre_series, yser=HP.Engine.y_series, check=HP.Engine.check); ONES_A = True
    _basis(HP); _digits(T); HP.Engine.centre_series = e_centre; HP.Engine.y_series = e_yser; HP.Engine.check = e_check; C.newton = newton; C.checkCore = checkCore; CE.checkE = checkE


def on_core(C, T):
    """only the exact twin (newton, checkCore) of a mixcore_twin module, for programs without the float engine (member test)"""
    if _old: return
    _old.update(T=T, newton=C.newton, checkCore=C.checkCore); C.newton = newton; C.checkCore = checkCore; C.checkA = checkA


CHECK = os.environ.get('MKFAST_CHECK') == '1'
_old = {}; _oi = {}


def on(PG):
    T, C, HP = PG.T, PG.C, PG.HP
    if _old: return
    _old.update(T=T, fcheck=PG.fcheck, newton=C.newton, checkCore=C.checkCore, digits=T.digits, c0_rest=PG.c0_rest, twin=PG.twin, basis=HP.Basis.__init__); keep = {}; binit = HP.Basis.__init__

    def init(self, k, g):
        d = keep.get((k, g))
        if d is None: binit(self, k, g); keep[(k, g)] = self.__dict__
        else: self.__dict__ = d
    HP.Basis.__init__ = init

    def oin(K):
        r = _oi.get(K.L)
        if r is None: r = _oi[K.L] = T.oin(K)
        return r

    def c0_rest(K, x):
        z = x.v + oin(K); c0 = ((z & ((1 << K.L.w) - 1)) if z > 0 else 0) - (1 << (K.L.w - 1)); return c0, T.mag1(K, x) - abs(c0)

    def digits(K, x):
        w = K.L.w
        if w % 8: return _old['digits'](K, x)
        z = x.v + oin(K); z = z if z > 0 else 0; wb = w // 8; nb = max((z.bit_length() + 7) // 8, (K.L.D * K.L.w3 + 1) * wb); q = z.to_bytes(nb, 'little'); off = 1 << (w - 1)
        return {t: _fb(q[(p := T.pexp(K.L, t) * wb):p + wb], 'little') - off for t in T.monos(K.L.D)}
    T.digits = digits; PG.c0_rest = c0_rest; PG.fcheck = fcheck; C.newton = newton; C.checkCore = checkCore; C.checkA = checkA
    s = inspect.getsource(PG.twin); a = "    ok, worst, A, Bm = C.checkCore(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 3, n, pp, po, pc, h, [1] * n, [1] * n, X, Y, detail=True)\n    rR = [max(1, 3 * A[i])"
    assert s.count(a) == 1, 'twin has another text'
    s = s.replace(a, "    A = C.checkA(Ks[gR], Ks[gM], Ks[cd], Ks[yd], 3, n, pp, po, pc, h, X, Y)\n    rR = [max(1, 3 * A[i])"); exec(compile(s, '<mkfast twin>', 'exec'), PG.__dict__)
