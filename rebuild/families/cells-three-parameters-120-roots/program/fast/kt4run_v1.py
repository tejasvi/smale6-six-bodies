#!/usr/bin/env python3
"""kt4run_v1.py SCRIPT ARGS..: runs a program of this folder unchanged, with the slow integer parts done by two small C programs.
  gk_tm2_v1.parts                                      by gk_tm2_v3.py and cb_tm2k_v1.c
  the order-4 models of pk4_proto_v1, kt43c_twin_v2, kt43c_order_v6, and whole trees                 by tm4k_v2.c
Each module is loaded as usual; right after loading only these functions are replaced. The C programs compute the same integers, and where they
decline (a value outside 2^249, a fourth real parameter, a negative half-width) the original function runs. KT4RUN=0 switches all of it off."""
import ctypes
import importlib.machinery
import importlib.util
import os
import sys
import types
HERE = os.path.dirname(os.path.abspath(__file__))
SC = 1 << 80
NW, OC, OD, OE = 83, 10, 28, 82
P3 = [(s, t) for t in range(3) for s in range(t + 1)]
PK = {k: [(s, t) for t in range(k) for s in range(t + 1)] for k in (3, 4)}
CK = {k: [(u, s, t) for u in range(k) for (s, t) in PK[k]] for k in (3, 4)}
DK = {k: [(u, v, s, t) for u in range(k) for v in range(k) for (s, t) in PK[k]] for k in (3, 4)}
IQ = {p: 4 + i for i, p in enumerate(P3)}
IC = {(u,) + p: OC + 6 * u + i for u in range(3) for i, p in enumerate(P3)}
ID = {(u, v) + p: OD + 6 * (3 * u + v) + i for u in range(3) for v in range(3) for i, p in enumerate(P3)}
Z32 = bytes(32)
CNT = {'tree': 0, 'tree_py': 0, 'op': 0, 'op_py': 0}
F3 = None
_L = None


def lib():
    global _L
    if _L is None:
        _L = ctypes.CDLL(os.path.join(HERE, 'tm4k_v2.so'))
    return _L


def b32(v):
    return int(v).to_bytes(32, 'little', signed=True)


def cdiv(a, b):
    return -((-a) // b)


def tail(h, k):
    qs = sum(cdiv(h[s] * h[t], SC * SC) + 1 for (s, t) in PK[k])
    return 1 + sum(cdiv(h[t], SC) + 1 for t in range(k)) + qs + cdiv(sum(h[:k]) * qs, SC) + cdiv(sum(h[:k]) * sum(h[:k]) * qs, SC * SC)


_CTX = {}


def ctx(h, k):
    key = (k,) + tuple(h[:k])
    c = _CTX.get(key)
    if c is None:
        if len(_CTX) > 64:
            _CTX.clear()
        c = False
        if all(0 <= x < SC for x in key[1:]) and (k == 3 or key[4] == 0):
            buf = ctypes.create_string_buffer(lib().t4w_size())
            if lib().t4w_ctx(buf, b''.join([b32(x) for x in key[1:4]]), b32(tail(key[1:], k))) == 0:
                c = buf
        _CTX[key] = c
    return c


class T4F:
    """order-4 Taylor model held as 83 packed integers; same attributes as the reference class T4"""
    __slots__ = ('w', 'k', '_d', '_m')

    def __init__(self, w, k):
        self.w, self.k, self._d, self._m = w, k, None, None

    def _dec(self):
        if self._d is None:
            w, k, f = self.w, self.k, int.from_bytes
            v = [f(w[32 * i:32 * i + 32], 'little', signed=True) for i in range(NW)]
            self._d = (v[1:4] + [0] * (k - 3), {p: v[IQ[p]] if p in IQ else 0 for p in PK[k]}, {p: v[IC[p]] if p in IC else 0 for p in CK[k]},
                       {p: v[ID[p]] if p in ID else 0 for p in DK[k]})
        return self._d
    c = property(lambda s: int.from_bytes(s.w[:32], 'little', signed=True))
    e = property(lambda s: int.from_bytes(s.w[32 * OE:32 * OE + 32], 'little', signed=True))
    l = property(lambda s: s._dec()[0])
    Q = property(lambda s: s._dec()[1])
    C = property(lambda s: s._dec()[2])
    D = property(lambda s: s._dec()[3])


class No(Exception):
    pass


def wire(a, k):
    """packed form of a T4 / T4F, or No (a fourth parameter really occurs, a value is too large)"""
    if type(a) is T4F:
        return a.w
    try:
        if k == 4 and (a.l[3] or any(v for p, v in a.Q.items() if p[1] == 3) or any(v for p, v in a.C.items() if p not in IC) or
                       any(v for p, v in a.D.items() if p not in ID)):
            raise No
        return b''.join([b32(a.c)] + [b32(a.l[t]) for t in range(3)] + [b32(a.Q[p]) for p in P3] + [b32(a.C[p]) for p in IC] + [b32(a.D[p]) for p in ID] + [b32(a.e)])
    except OverflowError:
        raise No


def patch_t4(M, k):
    """replace the T4 arithmetic of a reference module (k parameters) by the kernel"""
    old = types.SimpleNamespace(**{n: getattr(M, n) for n in ('t4const', 't4ofTM2', 't4add', 't4neg', 't4mul', 't4la', 't4qa', 't4ca', 't4da', 't4M', 't4mag')})
    canon = getattr(M, 't4canon', None)
    L, buf = lib(), ctypes.create_string_buffer
    ZC = bytes(32 * (OE - OC))

    def t4const(x):
        try:
            return T4F(b32(x) + bytes(32 * (NW - 1)), k)
        except OverflowError:
            return old.t4const(x)

    def t4ofTM2(c, l, Q, e):
        try:
            if k == 4 and (l[3] or any(Q[p] for p in PK[4][6:])):
                return old.t4ofTM2(c, l, Q, e)
            return T4F(b''.join([b32(c), b32(l[0]), b32(l[1]), b32(l[2])] + [b32(Q[p]) if Q[p] else Z32 for p in P3] + [ZC, b32(e)]), k)
        except OverflowError:
            return old.t4ofTM2(c, l, Q, e)

    def op(f, fo, a, b, h=None):
        try:
            c = ctx(h, k) if h is not None else ctx([0] * k, k)
            if c:
                r = buf(32 * NW)
                if f(c, wire(a, k), wire(b, k), r) == 0:
                    CNT['op'] += 1
                    return T4F(r.raw, k)
        except No:
            pass
        CNT['op_py'] += 1
        return fo()

    def t4add(a, b):
        return op(lambda c, x, y, r: L.t4w_add(c, x, y, 0, r), lambda: old.t4add(a, b), a, b)

    def t4neg(a):
        return op(lambda c, x, y, r: L.t4w_neg(c, x, r), lambda: old.t4neg(a), a, a)

    def t4mul(a, b, h):
        return op(L.t4w_mul, lambda: old.t4mul(a, b, h), a, b, h)

    def t4canon(a):
        return op(lambda c, x, y, r: L.t4w_canon(c, x, r), lambda: canon(a), a, a)

    def mg(a, h):
        if type(a) is not T4F:
            return None
        key = tuple(h[:k])
        if a._m is None or a._m[0] != key:
            c, r = ctx(h, k), buf(128)
            if not c or L.t4w_mags(c, a.w, r) != 0:
                return None
            a._m = (key,) + tuple(int.from_bytes(r.raw[32 * i:32 * i + 32], 'little', signed=True) for i in range(4))
        return a._m

    def one(i, fo):
        def f(a, h):
            m = mg(a, h)
            return fo(a, h) if m is None else m[i]
        return f

    def t4M(a, h):
        m = mg(a, h)
        return old.t4M(a, h) if m is None else m[1] + m[2] + m[3] + m[4]

    def t4mag(a, h):
        m = mg(a, h)
        return old.t4mag(a, h) if m is None else abs(a.c) + m[1] + m[2] + m[3] + m[4] + a.e
    M.t4const, M.t4ofTM2, M.t4add, M.t4neg, M.t4mul, M.t4M, M.t4mag = t4const, t4ofTM2, t4add, t4neg, t4mul, t4M, t4mag
    M.t4la, M.t4qa, M.t4ca, M.t4da = one(1, old.t4la), one(2, old.t4qa), one(3, old.t4ca), one(4, old.t4da)
    if canon is not None:
        M.t4canon = t4canon


_FC = {}


def flat(e):
    r = _FC.get(id(e))
    if r is None:
        if len(_FC) > 400:
            _FC.clear()
        nn, op, A, B, cst, root = F3.flat([e])
        import array
        a = array.array('i')
        a.frombytes(A)
        ids, p = [], op.find(1)
        while p >= 0:
            ids.append(a[p])
            a[p] = len(ids) - 1
            p = op.find(1, p + 1)
        r = _FC[id(e)] = (e, nn, op, a.tobytes(), B, cst, root, ids)
    return r


def tree(e, env, h, k, canon):
    """(re, im) of the tree e in one kernel call, or None"""
    c = ctx(h, k)
    if not c or F3 is None:
        return None
    try:
        _, nn, op, A, B, cst, root, ids = flat(e)
        ws = []
        for i in ids:
            x, y = env(i)
            ws.append(wire(x, k)); ws.append(wire(y, k))
        r = ctypes.create_string_buffer(64 * NW)
        if lib().t4w_dag(c, 1 if canon else 0, len(ids), b''.join(ws) or Z32, nn, op, A, B, cst, 1, root, r) != 0:
            return None
    except (No, OverflowError):
        return None
    w = r.raw
    return T4F(w[:32 * NW], k), T4F(w[32 * NW:], k)


def mk_eval(old, k, envf, canonarg):
    """evaluator f(e, X, h, memo[, canon]) with the memo protocol {id(e): (e, value)} of the reference code"""
    st = [False]

    def f(e, X, h, memo, *a):
        q = memo.get(id(e))
        if q is not None:
            return q[1]
        if not st[0]:
            r = tree(e, envf(X), h, k, a[0] if canonarg else False)
            if r is not None:
                CNT['tree'] += 1
                memo[id(e)] = (e, r)
                return r
            CNT['tree_py'] += 1
            st[0] = True
            try:
                return old(e, X, h, memo, *a)
            finally:
                st[0] = False
        return old(e, X, h, memo, *a)
    return f


def patch_tm2(T1):
    global F3
    keep = list(sys.path)
    spec = importlib.util.spec_from_file_location('gk_tm2_v3', os.path.join(HERE, 'gk_tm2_v3.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules['gk_tm2_v3'] = m
    spec.loader.exec_module(m)
    sys.path[:] = keep
    m.T1 = types.SimpleNamespace(**{n: getattr(T1, n) for n in dir(T1)})      # the fallback must reach the ORIGINAL routine
    T1.parts = m.parts
    F3 = m


def patch_c3(M):
    patch_t4(M, 3)
    M.c4eval = mk_eval(M.c4eval, 3, lambda env: env, True)


PATCH = {'gk_tm2_v1': patch_tm2,
         'pk4_proto_v1': lambda M: patch_t4(M, 4),
         'kt4_twin_v1': lambda M: setattr(M, 'c4eval', mk_eval(M.c4eval, 4, lambda D: (lambda t: M.env4(D, t)), False)),
         'npa_kt4_killdiag_v1': lambda M: setattr(M, 'c4evalk', mk_eval(M.c4evalk, 4, lambda D: (lambda t: M.env4k(D, t)), False)),
         'kt4_ct4p_v1': lambda M: setattr(M, '_ev', mk_eval(M._ev, 4, lambda env: (lambda t: tuple(M._lift(x) for x in env(t))), False)),
         'kt43c_twin_v2': patch_c3, 'kt43c_twin_v1': patch_c3, 'kt43c_order_v6': patch_c3}


class Finder:
    @staticmethod
    def find_spec(name, path=None, target=None):
        if name not in PATCH:
            return None
        spec = importlib.machinery.PathFinder.find_spec(name, path)
        if spec is None or spec.loader is None:
            return None
        ex = spec.loader.exec_module

        def exec_module(mod):
            ex(mod)
            PATCH[name](mod)
        spec.loader.exec_module = exec_module
        return spec


def on():
    if os.environ.get('KT4RUN', '1') != '0' and not any(f is Finder for f in sys.meta_path):
        assert not [m for m in PATCH if m in sys.modules], 'kt4run_v1.on() must run before the first import of ' + ', '.join(PATCH)
        sys.meta_path.insert(0, Finder)


def report():
    print('KT4RUN order-2 calls %s order-4 trees %d (python %d) single ops %d (python %d)' % (
        '%d (python %d)' % tuple(F3.NCALL) if F3 else '-', CNT['tree'], CNT['tree_py'], CNT['op'], CNT['op_py']), file=sys.stderr)


if __name__ == '__main__':
    import atexit
    import runpy
    script = os.path.abspath(sys.argv[1])
    sys.argv = sys.argv[1:]
    sys.modules['kt4run_v1'] = sys.modules['__main__']
    if not sys.flags.isolated:
        sys.path[0] = os.path.dirname(script)
    on()
    atexit.register(report)
    runpy.run_path(script, run_name='__main__')
