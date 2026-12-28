#!/usr/bin/env python3
"""= pk2_xg_twin_v2 with the inner operations (MixTM5 values) in C (pk2k_v3.so): the same integers, any kernel-coordinate degree. Use: 'import pk2_xg_twin_v4c as XT' in place of
'import pk2_xg_twin_v2 as XT' in a pair-kit generator (pk2_gen_v5 .. v17, pair_tube_gen, exclusion / kill generators); everything else stays.  A value outside the C range (2^118) raises RangeC: run that box with the old twin.
Inner values are flat buffers (class El); El.pm(K) gives the twin's packed pair (PM re, PM im) back, e.g. for M.c0 / M.n1 in private code."""
import ctypes, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path: sys.path.append(HERE)
import pk2_mixtm5_twin_v1 as M
import pk2_exact_v1 as E
import pk2_xg_twin_v1 as T1
import pk2_xg_twin_v2 as T2
from pk2_xg_twin_v2 import *  # noqa: F401,F403
from pk2_xg_twin_v1 import XG, XOpsG, gmagN, gexclT  # noqa: F401
sys.set_int_max_str_digits(0)
_l = ctypes.CDLL(HERE + '/pk2k_v3.so'); _new = ctypes.create_string_buffer; _f = int.from_bytes
_idx = {}


class RangeC(Exception): pass


def _ix(D):
    if D not in _idx: _idx[D] = {t: i for i, t in enumerate(M.monos(D))}
    return _idx[D]


class El:
    __slots__ = ('b', 'm')

    def __init__(s, b): s.b = b; s.m = None

    def pm(s, K):
        """the twin's value (PM, PM)"""
        n = M.nmon(K.L.D); r = s.b.raw; o = []; ms = M.monos(K.L.D)
        for p in (0, 1):
            v = 0
            for i, t in enumerate(ms): v += _f(r[16 * (p * n + i):16 * (p * n + i) + 16], 'little', signed=True) << (K.L.w * M.pexp(K.L, t))
            q = 32 * n; o.append(M.PM(v, _f(r[q + 16 * p:q + 16 * p + 16], 'little'), _f(r[q + 32 + 16 * p:q + 48 + 16 * p], 'little')))
        return tuple(o)


def _mk(D, re, im, er=0, ei=0, br=None, bi=None):
    """element from sparse coefficient dicts {index: int}"""
    n = M.nmon(D); b = bytearray(32 * n + 64)
    for p, d in ((0, re), (1, im)):
        for i, v in d.items():
            if abs(v) >> 117: raise RangeC('data')
            if v: b[16 * (p * n + i):16 * (p * n + i) + 16] = v.to_bytes(16, 'little', signed=True)
    br = sum(map(abs, re.values())) if br is None else br; bi = sum(map(abs, im.values())) if bi is None else bi
    for j, v in enumerate((er, ei, br, bi)):
        if v >> 118: raise RangeC('data')
        b[32 * n + 16 * j:32 * n + 16 * j + 16] = v.to_bytes(16, 'little')
    return El(_new(bytes(b), len(b)))


class MixI:
    """inner op set over El buffers (C)"""

    def __init__(s, K):
        assert K.S == 64 and K.L.w == 192 and K.L.D <= 12; s.K = K; s.S = 64; s.D = K.L.D; s.n = _l.el_size(s.D); s.z0 = _mk(s.D, {}, {}); s.cc = {}

    def zero(s): return s.z0

    def cst(s, kr, ki):
        if (kr, ki, 0) not in s.cc: s.cc[(kr, ki, 0)] = _mk(s.D, {0: kr << 64}, {0: ki << 64})
        return s.cc[(kr, ki, 0)]

    def cstD(s, kr, ki, e):
        if e > 64: raise RangeC('cstD')
        return _mk(s.D, {0: kr << (64 - e)}, {0: ki << (64 - e)})

    def _c(s, r):
        if r: raise RangeC('rc %d' % r)

    def add(s, a, b):
        if a is s.z0: return b
        if b is s.z0: return a
        o = _new(s.n); s._c(_l.el_add(s.D, a.b, b.b, o, 1)); return El(o)

    def sub(s, a, b): o = _new(s.n); s._c(_l.el_add(s.D, a.b, b.b, o, -1)); return El(o)

    def mul(s, a, b): o = _new(s.n); s._c(_l.el_mul(s.D, a.b, b.b, o)); return El(o)

    def neg(s, a): o = _new(s.n); s._c(_l.el_neg(s.D, a.b, o)); return El(o)

    def kmul(s, a, kr, ki): o = _new(s.n); s._c(_l.el_kmul(s.D, a.b, ctypes.c_int64(kr), ctypes.c_int64(ki), o)); return El(o)

    def mag3(s, z):
        if z.m is None: o = _new(48); _l.el_mag(s.D, z.b, o); r = o.raw; z.m = (_f(r[:16], 'little'), _f(r[16:32], 'little'), _f(r[32:], 'little'))
        return z.m

    def magN(s, z): return s.mag3(z)[2]

    def c0(s, z): return _f(z.b.raw[:16], 'little', signed=True)

    def rePos(s, z): n = 32 * M.nmon(s.D); return s.mag3(z)[0] + _f(z.b.raw[n:n + 16], 'little') < 2 * s.c0(z)


def _dec(wd, ts, p, D):
    ix = _ix(D); m = (1 << wd) - 1; o = {}
    for t in ts:
        f = p & m; p >>= wd
        if f: v = -(f >> 1) if f & 1 else f >> 1; o[ix[t]] = o.get(ix[t], 0) + v
    return o


def _cast(D, DM, re, im):
    if DM >= D: return _mk(DM, re, im)
    n = M.nmon(DM); k = [{i: v for i, v in d.items() if i < n} for d in (re, im)]; e = [sum(abs(v) for i, v in d.items() if i >= n) for d in (re, im)]; return _mk(DM, k[0], k[1], e[0], e[1], sum(map(abs, re.values())), sum(map(abs, im.values())))


def gdataX(K, wd, ts, st): return XG([_mk(K.L.D, _dec(wd, ts, p[0], K.L.D), _dec(wd, ts, p[1], K.L.D)) for p in st], 0)


def gdataXM(K, KM, wd, ts, st): return XG([_cast(K.L.D, KM.L.D, _dec(wd, ts, p[0], K.L.D), _dec(wd, ts, p[1], K.L.D)) for p in st], 0)


def _pcs(K, cs):
    ix = _ix(K.L.D); o = {}
    for t, c in cs: o[ix[tuple(t)]] = o.get(ix[tuple(t)], 0) + c
    return o


def gparX(K, cs): return XG([_mk(K.L.D, _pcs(K, cs), {}, br=sum(abs(c) for _, c in cs))], 0)


def gparXM(K, KM, cs): x = _cast(K.L.D, KM.L.D, _pcs(K, cs), {}); return XG([x], 0)


def excl_testG(I, G, diag=None):
    if len(G.cs) < 3: return False
    T = gexclT(I, G); d = I.sub(G.cs[2], I.cstD(T, 0, 64)) if T >> 117 == 0 else None
    if d is None: raise RangeC('excl')
    if diag is not None: diag['T'] = T; diag['c0'] = I.c0(d); diag['n1e'] = I.mag3(d)[0] + _f(d.b.raw[32 * M.nmon(I.D):32 * M.nmon(I.D) + 16], 'little')
    return I.rePos(d)


def selftest(n=60, seed=1):
    """random values through both op sets, every field compared; then XG products with kernel-coordinate lists"""
    import random, time; rnd = random.Random(seed); bad = 0; tc = tp = 0.
    for DD in (6, 8, 10, 12):
        K = M.mk_kit(DD, 64, 192); IC, IP = MixI(K), T1.MixI(K); ts = M.monos(min(DD, 6))
        def one():
            st = [T1.enc_stream(96, ts, {t: int(rnd.gauss(0, 1) * 2 ** 64 * .4 ** sum(t)) for t in ts}) for _ in (0, 1)]; return st
        for _ in range(n):
            a, b = [one() for _ in range(3)], [one() for _ in range(3)]; xc, yc, xp, yp = gdataX(K, 96, ts, a), gdataX(K, 96, ts, b), T1.gdataX(K, 96, ts, a), T1.gdataX(K, 96, ts, b); w = rnd.getrandbits(60); xc, xp = T1.gwiden(xc, w), T1.gwiden(xp, w)
            t0 = time.time(); zc = T1.gmul(IC, 10, xc, yc); zc = T1.gsub(IC, T1.gkmul(IC, zc, 3, -2), T1.gmul(IC, 3, zc, xc)); t1 = time.time(); zp = T1.gmul(IP, 10, xp, yp); zp = T1.gsub(IP, T1.gkmul(IP, zp, 3, -2), T1.gmul(IP, 3, zp, xp)); t2 = time.time(); tc += t1 - t0; tp += t2 - t1
            same = zc.er == zp.er and len(zc.cs) == len(zp.cs) and all(tuple(u.pm(K)) == tuple(v) for u, v in zip(zc.cs, zp.cs)) and gmagN(IC, zc) == gmagN(IP, zp); bad += not same
            KM = M.mk_kit(4, 64, 192); u, v = gdataXM(K, KM, 96, ts, a), T1.gdataXM(K, KM, 96, ts, a); bad += not all(tuple(p.pm(KM)) == tuple(q) for p, q in zip(u.cs, v.cs)); d1, d2 = {}, {}; r1, r2 = excl_testG(IC, zc, d1), T1.excl_testG(IP, zp, d2); bad += r1 != r2 or d1 != d2
    print('selftest: bad', bad, 'C %.2f s, Python %.2f s, factor %.0f' % (tc, tp, tp / tc))


if __name__ == '__main__': selftest()
