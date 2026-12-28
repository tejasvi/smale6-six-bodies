"""fast_windows.py : for speed only.  The operations of the class AffOps of symtm_exact_v1.py, and the products and square roots beside them, by the C program fast_windows.c with the same whole numbers.
The values stay in C and become Python numbers only when somebody looks at them.  Where a number does not fit, the Python functions do this one operation."""
import ctypes, os
import mixtm4_twin_v1 as T
import m9mixr_twin_v1 as RR
L = None; NB = 128; NV = 77 * NB; PMB = 22 * NB; CTB = 2 * PMB; HEAD = 32; TOP = 1 << 1000
buf = ctypes.create_string_buffer; at = ctypes.byref


def out_ct(b, off):
    o = []
    for q in (0, 1):
        v, e, d = buf(NV), buf(NB), buf(NB); L.out_pm(at(b, off + q * PMB), v, e, d)
        o.append(T.PM(int.from_bytes(v.raw, 'little', signed=True), int.from_bytes(e.raw, 'little'), int.from_bytes(d.raw, 'little')))
    return tuple(o)


def in_ct(x, b, off):
    """a pair of Python polynomials into C; False if a number does not fit"""
    for q in (0, 1):
        v, e, d = x[q]
        if not (0 <= e < TOP and 0 <= d < 1 << 1023): return False
        try: s = v.to_bytes(NV, 'little', signed=True)
        except OverflowError: return False
        if L.in_pm(s, e.to_bytes(NB, 'little'), d.to_bytes(NB, 'little'), at(b, off + q * PMB)): return False
    return True


class Value:
    """an affine form (centre, coefficients, remainder) that lives in C"""
    __slots__ = ('b',)

    def __init__(self): self.b = buf(L.sizes(0))

    def py(self):
        h = ctypes.cast(self.b, ctypes.POINTER(ctypes.c_int32)); n = h[0]
        return (out_ct(self.b, HEAD), [out_ct(self.b, HEAD + (1 + j) * CTB) if h[1 + j] else None for j in range(n)], int.from_bytes(self.b[HEAD + 7 * CTB:HEAD + 7 * CTB + NB], 'little'))

    def __iter__(self): return iter(self.py())

    def __getitem__(self, i): return self.py()[i]

    def __len__(self): return 3


def value(x):
    c, a, r = x
    if len(a) > 6 or not 0 <= r < TOP: return None
    o = Value(); h = ctypes.cast(o.b, ctypes.POINTER(ctypes.c_int32)); h[0] = len(a)
    if not in_ct(c, o.b, HEAD): return None
    for j, t in enumerate(a):
        h[1 + j] = t is not None
        if t is not None and not in_ct(t, o.b, HEAD + (1 + j) * CTB): return None
    ctypes.memmove(at(o.b, HEAD + 7 * CTB), r.to_bytes(NB, 'little'), NB); return o


def fits(K): return K.L.D == 3 and K.L.w == 1024 and K.S <= 256


def install(X, path):
    """puts the C program in the place of X.AffOps, T.cmulC, T.cmulS, RR.csqrt and RR.sqrtOK"""
    global L
    L = ctypes.CDLL(os.path.abspath(path)); assert L.sizes(1) == CTB and L.sizes(0) == HEAD + 7 * CTB + NB, 'sizes in fast_windows.c'
    Slow = X.AffOps

    class Fast(Slow):
        def __init__(self, K, rs):
            Slow.__init__(self, K, rs); self.fast = fits(K) and len(self.rs) == 6 and all(0 <= r < TOP for r in self.rs); self.R = b''.join(r.to_bytes(NB, 'little') for r in self.rs) if self.fast else b''; self.seen = {}

        def c(self, x):
            if type(x) is Value: return x
            if not self.fast: return None
            k = self.seen.get(id(x))
            if k is None: k = self.seen[id(x)] = (x, value(x))
            return k[1]

        def two(self, f, slow, x, y):
            a, b = self.c(x), self.c(y)
            if a is not None and b is not None:
                o = Value()
                if f(self.S, self.R, a.b, b.b, o.b) == 0: return o
            return slow(self, tuple(x), tuple(y))

        def one(self, f, slow, x):
            a = self.c(x)
            if a is not None:
                o = Value()
                if f(self.S, self.R, a.b, o.b) == 0: return o
            return slow(self, tuple(x))

        def add(self, x, y): return self.two(L.a_add, Slow.add, x, y)
        def sub(self, x, y): return self.two(L.a_sub, Slow.sub, x, y)
        def mul(self, x, y): return self.two(L.a_mul, Slow.mul, x, y)
        def inv(self, x): return self.one(L.a_inv, Slow.inv, x)
        def cnj(self, x): return self.one(L.a_cnj, Slow.cnj, x)
        def sqrt(self, x): return self.one(L.a_sqrt, Slow.sqrt, x)

        def neg(self, x):
            a = self.c(x)
            if a is not None:
                o = Value()
                if L.a_neg(self.S, a.b, o.b) == 0: return o
            return Slow.neg(self, tuple(x))

        def kmul(self, x, kr, ki):
            a = self.c(x)
            if a is not None and abs(kr) < TOP and abs(ki) < TOP:
                o = Value()
                if L.a_kmul(self.S, a.b, kr.to_bytes(NB, 'little', signed=True) + ki.to_bytes(NB, 'little', signed=True), o.b) == 0: return o
            return Slow.kmul(self, tuple(x), kr, ki)

        def invOK(self, x):
            a = self.c(x); r = L.a_invok(self.S, self.R, a.b) if a is not None else -1
            return bool(r) if r >= 0 else Slow.invOK(self, tuple(x))

        def sqrtOK(self, x):
            a = self.c(x); r = L.a_sqrtok(self.S, self.R, a.b) if a is not None else -1
            return bool(r) if r >= 0 else Slow.sqrtOK(self, tuple(x))

        def collapse(self, x):
            a = self.c(x)
            if a is not None:
                o = buf(CTB)
                if L.a_collapse(self.S, self.R, a.b, o) == 0: return out_ct(o, 0)
            return Slow.collapse(self, tuple(x))
    X.AffOps = Fast
    mulC, mulS, root, rootOK = T.cmulC, T.cmulS, RR.csqrt, RR.sqrtOK

    def pair(K, x, y, errors, slow):
        if fits(K):
            a, b, o = buf(CTB), buf(CTB), buf(CTB)
            if in_ct(x, a, 0) and in_ct(y, b, 0) and L.c_mul(K.S, a, b, o, errors) == 0: return out_ct(o, 0)
        return slow(K, x, y)

    def csqrt(K, z):
        if fits(K):
            a, o = buf(CTB), buf(CTB)
            if in_ct(z, a, 0) and L.c_sqrt(K.S, a, o) == 0: return out_ct(o, 0)
        return root(K, z)

    def sqrtOK(K, z):
        if fits(K):
            a = buf(CTB)
            if in_ct(z, a, 0):
                r = L.c_sqrtok(K.S, a)
                if r >= 0: return bool(r)
        return rootOK(K, z)
    T.cmulC = lambda K, x, y: pair(K, x, y, 1, mulC); T.cmulS = lambda K, x, y: pair(K, x, y, 0, mulS); RR.csqrt = csqrt; RR.sqrtOK = sqrtOK
    return Slow, Fast
