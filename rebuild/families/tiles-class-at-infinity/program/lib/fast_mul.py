"""fast_mul.py: the arithmetic of ptm_ref_v1.py for polynomials in three variables (60 binary places, slots of 184 bits, degree 6 and 8) by polynomials.c, the same whole numbers some ten times faster: cm_mul, cm_norm, cm_mk and whole programs of steps (eval_prog).
The libraries are named by POLYNOMIALS (degree 6; the one for degree 8 stands beside it with 8 in front of .so); without them, for other layouts and for numbers that are too long, Python does the work."""
import ctypes
import os

SLOT, MASK = 23, (1 << 60) - 1


class Lib:
    def __init__(s, path, d):
        s.lib, s.places, s.terms = ctypes.CDLL(path), d * (2 * d + 1) ** 2 + 1, (d + 1) * (d + 2) * (d + 3) // 6
        s.pack, s.poly = SLOT * s.places, 32 * s.terms
        s.two, s.steps, s.sums, s.sizes, s.out = ctypes.create_string_buffer(2 * s.poly), ctypes.create_string_buffer(3 * s.poly), (ctypes.c_uint64 * 18)(), (ctypes.c_uint64 * 4)(), ctypes.create_string_buffer(2 * s.pack)
        s.last, s.known = ctypes.byref(s.steps, 2 * s.poly), {}


OP, X, Y = (ctypes.c_int * 3)(0, 0, 4), (ctypes.c_int * 3)(0, 1, 0), (ctypes.c_int * 3)(-1, -1, 1)


def plan(prog, nf, np, ns, K):
    """a program as steps of polynomials.c: its inputs are the unknowns, the parameters, the start values, then constants; what is needed for the sizes stands in notes"""
    op, x, y, cst, notes, at = [], [], [], [(1 << 60, 0)], [], []

    def add(o, a, b=-1):
        op.append(o); x.append(a); y.append(b); return len(op) - 1
    first = nf + np + ns
    for i, t in enumerate(prog):
        o = t[0]
        r = [i - q for q in t[1:]] if o in ('add', 'sub', 'mul', 'neg', 'norm') else None
        if r and min(r) < 0:
            return None
        if o == 'bv':
            cst.append(('bv', t[1])); at.append(add(0, first + len(cst) - 1)); notes.append((o,))
        elif o in ('fv', 'pv'):
            k = t[1] if o == 'fv' else nf + t[1]
            at.append(add(0, k)); notes.append(('in', k))
        elif o == 'cst':
            cst.append((t[1], t[2])); at.append(add(0, first + len(cst) - 1)); notes.append((o, abs(t[1]) + abs(t[2])))
        elif o in ('add', 'sub'):
            at.append(add(1 if o == 'add' else 2, at[r[0]], at[r[1]])); notes.append(('add', r[0], r[1]))
        elif o == 'neg':
            at.append(add(3, at[r[0]])); notes.append((o, r[0]))
        elif o == 'mul':
            at.append(add(4, at[r[0]], at[r[1]])); notes.append((o, r[0], r[1], at[-1]))
        elif o == 'smul':
            if abs(t[1]) >= 1 << 31 or i - t[2] < 0:
                return None
            at.append(add(5, at[i - t[2]], t[1])); notes.append((o, abs(t[1]), i - t[2]))
        elif o == 'norm':
            at.append(at[r[0]]); notes.append((o, r[0], at[-1]))
        elif o == 'rcp':
            a, k = i - t[1], nf + np + t[2]; s = add(0, k); one = add(0, first); m = add(4, at[a], s); at.append(s); notes.append((o, a, k, m, add(2, one, m)))
        else:
            return None
    I = lambda v: (ctypes.c_int * len(v))(*v)
    return len(op), I(op), I(x), I(y), cst, notes, at


class Nodes:
    """the results of a program, the last one first; the packed integers are made when a result is asked for"""
    def __init__(s, L, z, V, at, M, E):
        s.L, s.z, s.V, s.at, s.M, s.E, s.made = L, z, V, at, M, E, {}

    def __len__(s):
        return len(s.at)

    def __getitem__(s, i):
        n = len(s.at); i = n - 1 - i if i >= 0 else -i - 1
        if not 0 <= i < n:
            raise IndexError(i)
        q = s.made.get(s.at[i])
        if q is None:
            s.L.lib.pack(ctypes.byref(s.V, s.at[i] * s.L.poly), s.L.out); r = s.L.out.raw; k = s.L.pack
            q = s.made[s.at[i]] = (int.from_bytes(r[:k], 'little') - s.z, int.from_bytes(r[k:], 'little') - s.z)
        return q[0], q[1], s.M[i], s.E[i]


def install(R):
    path = os.environ.get('POLYNOMIALS')
    if not path or not os.path.exists(path):
        return
    libs = {6: Lib(path, 6)}; p8 = path[:-3] + '8.so'
    if os.path.exists(p8):
        libs[8] = Lib(p8, 8)
    old_mul, old_norm, old_mk, old_eval, old_pack = R.cm_mul, R.cm_norm, R.cm_mk, R.eval_prog, R.Lay.pack
    of = lambda ly: libs.get(ly.d) if ly.s == 184 and ly.n == 3 and ly.SC == 60 else None

    def cm_mul(ly, a, b):
        L = of(ly)
        if L is None:
            return old_mul(ly, a, b)
        z, P = ly.BIASKF, L.pack
        try:
            t = b''.join([int(a[0] + z).to_bytes(P, 'little'), int(a[1] + z).to_bytes(P, 'little'), int(b[0] + z).to_bytes(P, 'little'), int(b[1] + z).to_bytes(P, 'little')])
        except OverflowError:
            return old_mul(ly, a, b)
        sums = L.sums
        if L.lib.unpack(2, t, L.two, L.sizes) or L.lib.evaluate(3, OP, X, Y, L.two, L.steps, sums):
            return old_mul(ly, a, b)
        L.lib.pack(L.last, L.out); r = L.out.raw
        La, ea, Lb, eb = a[2], a[3], b[2], b[3]
        kept, dropped, nk = sums[12] + (sums[13] << 64) + (sums[14] << 128), sums[15] + (sums[16] << 64) + (sums[17] << 128), 2 * ly.NK
        return ((int.from_bytes(r[:P], 'little') - z, int.from_bytes(r[P:], 'little') - z, ((kept + MASK) >> 60) + nk, ((dropped + ea * (Lb + eb) + eb * La + MASK) >> 60) + nk), (La + 1) * (Lb + 1) < ly.HALF)

    def size(L, ly, re, im):
        """the sum of the absolute values of all coefficients, or None"""
        try:
            t = int(re + ly.BIASKF).to_bytes(L.pack, 'little') + int(im + ly.BIASKF).to_bytes(L.pack, 'little')
        except OverflowError:
            return None
        return None if L.lib.unpack(1, t, L.two, L.sizes) else L.sizes[0] + (L.sizes[1] << 64)

    def cm_norm(ly, x):
        L = of(ly); s = size(L, ly, x[0], x[1]) if L else None
        return old_norm(ly, x) if s is None else ((x[0], x[1], s, x[3]), x[2] < ly.HALF)

    def cm_mk(ly, re, im):
        L = of(ly); s = size(L, ly, re, im) if L else None
        return old_mk(ly, re, im) if s is None else ((re, im, s, 0), True)

    def eval_prog(ly, prog, fins, pins, seeds):
        L = of(ly)
        if L is None or not prog:
            return old_eval(ly, prog, fins, pins, seeds)
        key = (tuple(prog), len(fins), len(pins), len(seeds)); q = L.known.get(key)
        if q is None:
            q = L.known[key] = plan(prog, len(fins), len(pins), len(seeds), ly.K) or 0
            if q:
                L.known[key] = q = q[:4] + ([(ly.ONE << ly.s * ly.D ** c[1], 0) if c[0] == 'bv' else c for c in q[4]],) + q[5:]
        if not q:
            return old_eval(ly, prog, fins, pins, seeds)
        n, op, x, y, cst, notes, at = q; z, P, I = ly.BIASKF, L.pack, list(fins) + list(pins) + list(seeds); lib = L.lib
        try:
            t = b''.join([int(v + z).to_bytes(P, 'little') for c in I + cst for v in c[:2]])
        except OverflowError:
            return old_eval(ly, prog, fins, pins, seeds)
        m = len(I) + len(cst); A, V, sums, sz = ctypes.create_string_buffer(m * L.poly), ctypes.create_string_buffer(n * L.poly), (ctypes.c_uint64 * (6 * n))(), (ctypes.c_uint64 * (2 * m))()
        if lib.unpack(m, t, A, sz) or lib.evaluate(n, op, x, y, A, V, sums):
            return old_eval(ly, prog, fins, pins, seeds)
        S = list(sums); M, E, ok, HALF, ONE, nk = [], [], True, ly.HALF, ly.ONE, 2 * ly.NK

        def whole(k):
            lib.pack(ctypes.byref(V, k * L.poly), L.out); lib.unpack(1, L.out, L.two, L.sizes); return L.sizes[0] + (L.sizes[1] << 64)

        def product(k, La, ea, Lb, eb):
            k *= 6; return ((S[k] + (S[k + 1] << 64) + (S[k + 2] << 128) + MASK) >> 60) + nk, ((S[k + 3] + (S[k + 4] << 64) + (S[k + 5] << 128) + ea * (Lb + eb) + eb * La + MASK) >> 60) + nk
        for w in notes:
            o = w[0]
            if o == 'mul':
                La, ea, Lb, eb = M[w[1]], E[w[1]], M[w[2]], E[w[2]]; ok = ok and (La + 1) * (Lb + 1) < HALF; a, e = product(w[3], La, ea, Lb, eb)
            elif o == 'add':
                a, e = M[w[1]] + M[w[2]], E[w[1]] + E[w[2]]
            elif o == 'in':
                a, e = I[w[1]][2], I[w[1]][3]
            elif o == 'smul':
                a, e = w[1] * M[w[2]], w[1] * E[w[2]]
            elif o == 'neg':
                a, e = M[w[1]], E[w[1]]
            elif o == 'cst':
                a, e = w[1], 0
            elif o == 'bv':
                a, e = ONE, 0
            elif o == 'norm':
                ok = ok and M[w[1]] < HALF; a, e = whole(w[2]), E[w[1]]
            else:
                La, ea, r = M[w[1]], E[w[1]], I[w[2]]; okm = (La + 1) * (r[2] + 1) < HALF; b, e = product(w[3], La, ea, r[2], r[3])
                okn, sig = ONE + b < HALF, whole(w[4]) + e; ok = ok and okm and okn and sig < ONE and r[3] == 0; den = ONE - sig if sig < ONE else 0; a, e = r[2], (r[2] * sig + den - 1) // den if den > 0 else 0
            M.append(a); E.append(e)
        return Nodes(L, z, V, at, M, E), ok

    def pack(ly, coefs):
        L = of(ly)
        if L is None:
            return old_pack(ly, coefs)
        if not hasattr(ly, 'slots'):
            ly.slots = [ly.HALF.to_bytes(SLOT, 'little')] * ly.NKpos
        s = list(ly.slots); h = ly.HALF
        try:
            for a, c in coefs.items():
                s[ly.idx(a)] = int(c + h).to_bytes(SLOT, 'little')
        except (OverflowError, IndexError):
            return old_pack(ly, coefs)
        return int.from_bytes(b''.join(s), 'little') - ly.BIASKF
    R.cm_mul, R.cm_norm, R.cm_mk, R.eval_prog, R.Lay.pack = cm_mul, cm_norm, cm_mk, eval_prog, pack
