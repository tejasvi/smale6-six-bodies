"""The slowest operations on Taylor models (product, halving, norms) in C++: the same whole numbers, about ten times faster; and the search loop of leaf.rng.
Optional.  switch_on() compiles fast_products.cpp with the first C++ compiler that it finds, into a temporary folder that is removed at once;
without a compiler the Python functions of taylor.py, halving.py, record.py and leaf.py are used, with the same results.
Environment: FAST=0 never compiles; FAST_LIBRARY=<path> loads a library that is compiled already."""
import ctypes
import os
import shutil
import subprocess
import sys
import tempfile

import halving as H
import labels as A
import leaf
import record as E
import taylor as T


def library():
    if os.environ.get('FAST') == '0': return None
    p = os.environ.get('FAST_LIBRARY')
    if p: return ctypes.CDLL(p)
    cc = next((c for c in ('g++', 'clang++', 'c++') if shutil.which(c)), None)
    if not cc: return None
    d = tempfile.mkdtemp(); f = os.path.join(d, 'fast_products.so')
    try:
        r = subprocess.run([cc, '-O2', '-std=c++17', '-ffp-contract=off', '-shared', '-fPIC', '-o', f, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fast_products.cpp')], stdin=subprocess.DEVNULL, capture_output=True)
        return ctypes.CDLL(f) if r.returncode == 0 else None
    except OSError: return None
    finally: shutil.rmtree(d, ignore_errors=True)


def switch_on():
    """-> True when the fast functions are in use"""
    L_ = library()
    if L_ is None:
        print('(no C++ compiler: plain Python, the same results, much slower)', file=sys.stderr); return False
    ch, i, p = ctypes.c_char_p, ctypes.c_int, ctypes.c_void_p; L_.pm_cmul.argtypes = [i] * 5 + [ch] * 4 + [p] * 4; L_.pm_halve.argtypes = [i] * 6 + [ch, p, p]; L_.pm_norm.argtypes = [i] * 4 + [ch, p]
    L_.best_range.argtypes = [i] + [p] * 5; leaf.RANGE = L_.best_range; PM, info, whole = T.PM, {}, int.from_bytes; room = ctypes.create_string_buffer

    def kit(K):
        r = info.get(K.L)
        if r is None:
            L = K.L.w // 64; assert K.L.w == 64 * L and L in (3, 8); D = K.L.D; nb = (D * K.L.w3 + 1) * L * 8
            r = info[K.L] = (nb, T.oin(K), L, D, K.L.w2, K.L.w3, room(nb), room(nb), room(4 * (D + 1) * L * 8), room(2 * L * 8), [T.pexp(K.L, t) for t in T.monos(D)], T.monos(D))
        return r

    def raw(K, nb, off, x):
        """the digits of a model, each raised by 2^(w - 1), as bytes; made once"""
        r = x.raw
        if r is None or r[0] is not K.L: r = x.raw = K.L, (x.v + off).to_bytes(nb, 'little')
        return r[1]

    def made(K, off, b, e, bd): r = PM(whole(b, 'little') - off, e, bd); r.raw = K.L, b; return r

    def total(K, b):
        nb, off, L, D, w2, w3, o1, o2, no = kit(K)[:9]; L_.pm_norm(D, w2, w3, L, b, no); q, b = L * 8, no.raw
        return sum(whole(b[i * q:(i + 1) * q], 'little') for i in range(D + 1)) % T.digit1(K.L)

    def product(K, a, b, c, d):
        nb, off, L, D, w2, w3, o1, o2, no, bd = kit(K)[:10]
        r = L_.pm_cmul(D, w2, w3, L, K.S, raw(K, nb, off, a), raw(K, nb, off, b), raw(K, nb, off, c), raw(K, nb, off, d), o1, o2, no, bd); assert r == 0; q, s = L * 8, bd.raw
        return off, o1.raw, o2.raw, whole(s[:q], 'little'), whole(s[q:], 'little'), no.raw, q, D

    def cmulC(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if T.guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))):
            off, re, im, br, bi, no, q, D = product(K, a, b, c, d); N = [[whole(no[(k * (D + 1) + i) * q:(k * (D + 1) + i + 1) * q], 'little') for i in range(D + 1)] for k in range(4)]; TL = []
            for n in N:
                t, s = [0] * (D + 2), 0
                for m in range(D, -1, -1): s += n[m]; t[m] = s
                TL.append(t)
            na, nb, nc, nd = (t[0] for t in TL); hi = lambda p_, r_: sum(N[p_][i + 1] * TL[r_][D - i] for i in range(D))
            ere = T.ceilS(K, na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + hi(0, 2) + hi(1, 3)) + 2 * T.nmon(D)
            eim = T.ceilS(K, na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + hi(0, 3) + hi(1, 2)) + 2 * T.nmon(D)
            return (made(K, off, re, ere, br), made(K, off, im, eim, bi))
        e = T.ceilS(K, (T.mag1(K, a) + T.mag1(K, b)) * (T.mag1(K, c) + T.mag1(K, d))); return (T.pfail(e), T.pfail(e))

    def cmulS(K, x, y):
        a, b, c, d = x[0], x[1], y[0], y[1]
        if T.guard(K.L, 2 * ((a.bd + b.bd) * (c.bd + d.bd))): off, re, im, br, bi = product(K, a, b, c, d)[:5]; return (made(K, off, re, 0, br), made(K, off, im, 0, bi))
        return (T.pfail(0), T.pfail(0))

    def digits(K, x):
        r = kit(K); b, q, h = raw(K, r[0], r[1], x), r[2] * 8, 1 << (K.L.w - 1); return {t: whole(b[s * q:(s + 1) * q], 'little') - h for t, s in zip(r[11], r[10])}

    def presT(K, a, hi, x):
        D = K.L.D
        if x.v == 0: return x
        if T.guard(K.L, 2 * (x.bd + D * T.nmon(D))):
            nb, off, L, D, w2, w3, o1, o2, no, bd = kit(K)[:10]; L_.pm_halve(D, w2, w3, L, a, 1 if hi else 0, raw(K, nb, off, x), o1, bd)
            return made(K, off, o1.raw, x.e + D * T.nmon(D), whole(bd.raw[:L * 8], 'little'))
        return T.pfail(T.mag1(K, x))

    def c0(K, x): h = 1 << (K.L.w - 1); return ((x.v + h) & ((1 << K.L.w) - 1)) - h
    T.cmulC, T.cmulS, T.digits, H.presT, E.c0 = cmulC, cmulS, digits, presT, c0; T.n1 = lambda K, x: total(K, raw(K, *kit(K)[:2], x)); T.mkTM = lambda K, v, e: PM(v, e, total(K, (v + kit(K)[1]).to_bytes(kit(K)[0], 'little'))); return True
