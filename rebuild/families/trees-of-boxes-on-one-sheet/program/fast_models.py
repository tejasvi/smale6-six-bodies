"""fast_models.py : for speed only.  The operations of models.py by the C program fast_models.c, with the same whole numbers.  A value lives in C; its parts become Python numbers only
when somebody looks at them.  Where a number does not fit there, a second copy of models.py, as it stands, does this one operation.  FAST_MODELS=<compiled fast_models.c> switches it on.
At the start every operation is tried on a few values in C and in Python; if a number differs, Python does everything."""
import ctypes
import importlib.util
import os
import sys
FIT, WEIGHT, PLACE = 1 << 59, 1 << 40, {}


class Value(ctypes.c_int64 * 25):
    """a value: real parts, imaginary parts, three sizes, remainder, state (0 failed, 1 a value, 2 kept as a Python value in self.large)"""
    ok = True
    R = property(lambda a: Half(a, 0))
    I = property(lambda a: Half(a, 10))
    n0 = property(lambda a: a[20] if a[24] != 2 else a.large.n0)
    n1 = property(lambda a: a[21] if a[24] != 2 else a.large.n1)
    n2 = property(lambda a: a[22] if a[24] != 2 else a.large.n2)
    rem = property(lambda a: a[23] if a[24] != 2 else a.large.rem)


class Failed(Value):
    ok = False


class Half:
    """the real or the imaginary parts of a value, for getSlot and slotAbs"""
    __slots__ = ('a', 'q')

    def __init__(self, a, q):
        self.a, self.q = a, q


def install(M, path):
    """puts the C program in the place of the operations of the module M (models.py)"""
    L = ctypes.CDLL(os.path.abspath(path))
    spec = importlib.util.spec_from_file_location('models_plain', M.__file__)
    S = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(S)
    N, V = ctypes.c_int64, ctypes.c_void_p
    assert L.t_words() == 25
    PLACE.update((sh, k) for k, sh in enumerate(S.SH_LIST))
    bias, halves = S.PB, list(enumerate(S.SH_LIST))

    def plain(a):
        """the value as models.py has it"""
        if a[24] == 2:
            return a.large
        return S.TM2P(sum((a[k] + bias) << sh for k, sh in halves), sum((a[10 + k] + bias) << sh for k, sh in halves), a[20], a[21], a[22], a[23], a.ok)

    def back(t):
        """a value of models.py as one that lives in C"""
        n = [S.getSlot(t.R, sh) for sh in S.SH_LIST] + [S.getSlot(t.I, sh) for sh in S.SH_LIST] + [t.n0, t.n1, t.n2, t.rem]
        fits = all(-FIT < x < FIT for x in n) and t.n0 + t.n1 + t.n2 < FIT
        if not t.ok:
            assert fits, 'a value that failed, with a large number'
            return Failed(*n, 0)
        if fits:
            return Value(*n, 1)
        o = Value()
        o[24], o.large = 2, t
        return o
    FAIL, ZERO = back(S.P_FAIL), back(S.P_ZERO)

    def two(f, slow):
        def g(a, b):
            o = Value()
            s = f(a, b, o)
            return o if s > 0 else FAIL if s == 0 else back(slow(plain(a), plain(b)))
        return g

    def one(f, slow):
        def g(a):
            o = Value()
            s = f(a, o)
            return o if s > 0 else FAIL if s == 0 else back(slow(plain(a)))
        return g

    def number(f, slow):
        f.restype = N

        def g(a):
            s = f(a)
            return s if s != -1 << 63 else slow(plain(a))
        return g

    def sq(a):
        o = Value()
        s = L.t_mul(a, a, o)
        return o if s > 0 else FAIL if s == 0 else back(S.pSq(plain(a)))
    L.t_const.argtypes, L.t_var.argtypes, L.t_scale.argtypes, L.t_scalec.argtypes, L.t_turn.argtypes, L.t_precond.argtypes = (N, N, V), (N, N, N, N, V), (N, V, V), (N, N, V, V), (N, V, V), (V, V, N, N, N, N)

    def const(r, i):
        if -FIT < r < FIT and -FIT < i < FIT:
            o = Value()
            if L.t_const(r, i, o) > 0:
                return o
        return back(S.pConst(r, i))

    def var(r, i, rad, which):
        if -FIT < r < FIT and -FIT < i < FIT and -FIT < rad < FIT:
            o = Value()
            if L.t_var(r, i, rad, which, o) > 0:
                return o
        return back(S.pVar1(r, rad) if which == 1 else S.pVar2(r, rad) if which == 2 else S.pVar3(r, i, rad))

    def scale(n, a):
        if n == 0:
            return ZERO if a.ok else FAIL
        if 0 < n < 1 << 31:
            o = Value()
            s = L.t_scale(n, a, o)
            if s >= 0:
                return o if s else FAIL
        return back(S.pScaleNat(n, plain(a)))

    def scalec(cr, ci, a):
        if -FIT < cr < FIT and -FIT < ci < FIT:
            o = Value()
            s = L.t_scalec(cr, ci, a, o)
            if s >= 0:
                return o if s else FAIL
        return back(S.pScaleC(cr, ci, plain(a)))

    def turn(i, slow):
        def g(a):
            o = Value()
            return o if L.t_turn(i, a, o) > 0 else back(slow(plain(a)))
        return g

    def addrem(a, d):
        if a[24] == 1 and -FIT < a[23] + d < FIT:
            o = Value.from_buffer_copy(a)
            o[23] += d
            return o
        return back(S.pAddRem(plain(a), d))

    def nz(a):
        s = L.t_nz(a)
        return s == 1 if s >= 0 else S.pNz(plain(a))

    def precond(F, G, w0, w1, w2, w3):
        if -WEIGHT < w0 < WEIGHT and -WEIGHT < w1 < WEIGHT and -WEIGHT < w2 < WEIGHT and -WEIGHT < w3 < WEIGHT:
            s = L.t_precond(F, G, w0, w1, w2, w3)
            if s >= 0:
                return s == 1
        return S.pPrecond4D(plain(F), plain(G), w0, w1, w2, w3)

    def slot(X, sh):
        a = X.a
        return a[X.q + PLACE[sh]] if a[24] != 2 else S.getSlot(a.large.I if X.q else a.large.R, sh)

    def trial():
        """every operation on a few values, both ways"""
        unit, values, numbers = S.SCALE, [], lambda a: (a.R, a.I, a.n0, a.n1, a.n2, a.rem, a.ok)
        for j in range(6):
            n = [(7 ** (11 + 3 * k + j) % (unit >> k % 3)) - (unit >> 1 + k % 3) for k in range(20)]
            values.append(S.pTighten(S.TM2P(sum((v + bias) << sh for v, sh in zip(n, S.SH_LIST)), sum((v + bias) << sh for v, sh in zip(n[10:], S.SH_LIST)), 0, 0, 0, j * 12345678901, True)))
        values += [S.pMul(values[0], S.pConst(1 << 57, -(1 << 56))), S.P_FAIL, S.pConst(-unit, 3)]
        T, fast = S.pTighten, [back(v) for v in values]
        two_ = ((L.t_mul, S.pMul), (L.t_add, S.pAdd), (L.t_sub, S.pSub), (L.t_mult, lambda a, b: T(S.pMul(a, b))), (L.t_addt, lambda a, b: T(S.pAdd(a, b))), (L.t_subt, lambda a, b: T(S.pSub(a, b))))
        ones = ((L.t_tighten, S.pTighten), (L.t_neg, S.pNeg), (L.t_poly, S.pPolyPart))
        looks = ((L.t_tail, S.pTailExact), (L.t_hi, S.pHi), (L.t_lo, S.pLo), (L.t_relo, S.pReLo), (L.t_rehi, S.pReHi), (L.t_imlo, S.pImLo), (L.t_imhi, S.pImHi))
        good = all(numbers(plain(back(v))) == numbers(v) for v in values)
        for a, x in zip(values, fast):
            good &= all(numbers(plain(one(f, slow)(x))) == numbers(slow(a)) for f, slow in ones) and all(number(f, slow)(x) == slow(a) for f, slow in looks) and nz(x) == S.pNz(a)
            good &= numbers(plain(turn(S.W3_IM, S.pMulW3)(x))) == numbers(S.pMulW3(a)) and numbers(plain(turn(-S.W3_IM, S.pMulW3Sq)(x))) == numbers(S.pMulW3Sq(a))
            good &= numbers(plain(scale(5, x))) == numbers(S.pScaleNat(5, a)) and numbers(plain(scalec(unit // 3, -unit // 7, x))) == numbers(S.pScaleC(unit // 3, -unit // 7, a)) and numbers(plain(addrem(x, 77))) == numbers(S.pAddRem(a, 77))
            for b, y in zip(values, fast):
                good &= all(numbers(plain(two(f, slow)(x, y))) == numbers(slow(a, b)) for f, slow in two_) and precond(x, y, 3, -10000, 7777, 1) == S.pPrecond4D(a, b, 3, -10000, 7777, 1)
        return good and all(numbers(plain(var(5 * unit, i, unit >> 4, w))) == numbers(v) for i, w, v in ((0, 1, S.pVar1(5 * unit, unit >> 4)), (0, 2, S.pVar2(5 * unit, unit >> 4)), (-unit, 3, S.pVar3(5 * unit, -unit, unit >> 4))))
    if not trial():
        print('fast_models.c gives other numbers with this compiler: Python does the work', file=sys.stderr)
        return
    M.P_FAIL, M.P_ZERO, M.P_ONE = FAIL, ZERO, back(S.P_ONE)
    M.pMul, M.pAdd, M.pSub, M.pSq = two(L.t_mul, S.pMul), two(L.t_add, S.pAdd), two(L.t_sub, S.pSub), sq
    M.pTighten, M.pNeg, M.pPolyPart = one(L.t_tighten, S.pTighten), one(L.t_neg, S.pNeg), one(L.t_poly, S.pPolyPart)
    M.pTailExact, M.pHi, M.pLo, M.pReLo, M.pReHi, M.pImLo, M.pImHi = (number(f, slow) for f, slow in (
        (L.t_tail, S.pTailExact), (L.t_hi, S.pHi), (L.t_lo, S.pLo), (L.t_relo, S.pReLo), (L.t_rehi, S.pReHi), (L.t_imlo, S.pImLo), (L.t_imhi, S.pImHi)))
    M.pConst, M.pScaleNat, M.pScaleC, M.pAddRem, M.pNz, M.pPrecond4D = const, scale, scalec, addrem, nz, precond
    M.pVar1, M.pVar2, M.pVar3 = (lambda mid, rad: var(mid, 0, rad, 1)), (lambda mid, rad: var(mid, 0, rad, 2)), (lambda r, i, rad: var(r, i, rad, 3))
    M.pMulW3, M.pMulW3Sq = turn(S.W3_IM, S.pMulW3), turn(-S.W3_IM, S.pMulW3Sq)
    M.getSlot, M.slotAbs = slot, lambda X, sh: abs(slot(X, sh))
    T = S.pTighten
    M.one_step = (two(L.t_addt, lambda a, b: T(S.pAdd(a, b))), two(L.t_subt, lambda a, b: T(S.pSub(a, b))), two(L.t_mult, lambda a, b: T(S.pMul(a, b))))   # an operation and pTighten
    M.plain_value = plain
