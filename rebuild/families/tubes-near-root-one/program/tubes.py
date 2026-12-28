"""tubes.py: the numbers of one tube (record "kind, centres, radii, inverse, atoms, keys") from its box, a rough root at the centre of the box and a short list of corrections.

A tube is a box of three real parameters p_i = c_i + h_i t_i with |t_i| <= 1 and, for the m unknowns of a polynomial system F(z, p) = 0, polynomials in t (the centres) and radii such that a
Krawczyk test proves exactly one solution near the centres for every p of the box. The Lean files hold the record, Lean's kernel makes the test. All numbers are whole numbers over 2^60.
 * centres: Taylor coefficients of the solution up to degree d (6 or 8), rounded to 52 bits;   * inverse: the same for the inverse Jacobian up to degree 3 or 4, 32 bits;
 * keys: values of some polynomials of the unknowns on the tube, exact arithmetic with bounds for everything that is dropped.
The first two are found again in double precision (tubes.c, strict IEEE arithmetic, the same bits everywhere); the corrections are the few last units in which the first calculation differs."""
import array, ctypes, os, shutil, subprocess, sys, tempfile

SC = 60
ONE = 1 << SC
S3 = float.fromhex('0x1.bb67ae8584caap-1')          # sqrt(3) / 2, cos(pi / 8), sin(pi / 8), sqrt(1 / 2)
C8, S8, R2 = float.fromhex('0x1.d906bcf328d46p-1'), float.fromhex('0x1.87de2a6aea963p-2'), float.fromhex('0x1.6a09e667f3bcdp-1')
CIRCLE = {12: [(1., 0.), (S3, .5), (.5, S3), (0., 1.), (-.5, S3), (-S3, .5), (-1., 0.), (-S3, -.5), (-.5, -S3), (0., -1.), (.5, -S3), (S3, -.5)],
          16: [(1., 0.), (C8, S8), (R2, R2), (S8, C8), (0., 1.), (-S8, C8), (-R2, R2), (-C8, S8), (-1., 0.), (-C8, -S8), (-R2, -R2), (-S8, -C8), (0., -1.), (S8, -C8), (R2, -R2), (C8, -S8)]}


# ---------------------------------------------------------------- the C part
class _Prog(ctypes.Structure):
    _fields_ = [(n, ctypes.c_int32) for n in ('nslot', 'nin', 'nw', 'np', 'nconst', 'nins')] + [(n, ctypes.c_void_p) for n in ('op', 'd', 'a', 'b', 'r', 'con', 'fo', 'jo')]


_LIB, _TMP = None, None


def lib():
    """tubes.c, compiled when first needed: with $CC, cc, gcc, clang or the clang that comes with Lean; $TUBES_LIB = a library compiled before"""
    global _LIB, _TMP
    if _LIB is None:
        so = os.environ.get('TUBES_LIB')
        if not so:
            _TMP = tempfile.TemporaryDirectory(prefix='tubes'); so = os.path.join(_TMP.name, 'tubes.so'); src = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tubes.c'); why = []
            cand = [os.environ.get('CC')] + [shutil.which(x) for x in ('cc', 'gcc', 'clang')]
            if shutil.which('lean'):
                q = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True); cand.append(os.path.join(q.stdout.strip(), 'bin', 'clang'))
            for cc in cand:
                if not cc: continue
                for more in ([], ['-nostdinc', '-isystem', os.path.join(os.path.dirname(os.path.dirname(cc)), 'include', 'clang')]):
                    q = subprocess.run([cc, '-O2', '-ffp-contract=off', '-fPIC', '-shared', '-nostdlib'] + more + ['-o', so, src], capture_output=True, text=True)
                    if q.returncode == 0 and os.path.exists(so): break
                    why.append('%s: %s' % (cc, q.stderr[-300:]))
                if os.path.exists(so): break
            else: sys.exit('no C compiler works (set CC, or TUBES_LIB to a compiled tubes.c)\n' + '\n'.join(why))
        L = ctypes.CDLL(so); P, I = ctypes.c_void_p, ctypes.c_int
        L.tube_work.argtypes = [I, I, I, I]; L.tube_work.restype = ctypes.c_int64
        L.tube_fit.argtypes = [P, I, P, I, I, I, P, P, P, I, I, P, P, P, P, P, P]; L.tube_fit.restype = I
        L.poly_eval.argtypes = [I, I, P, P, I, I] + [P] * 11; L.poly_eval.restype = I; _LIB = L
    return _LIB


def _a(a): return a.buffer_info()[0]


# ---------------------------------------------------------------- polynomials of total degree <= d in three variables, in the order of the records
class Layout:
    def __init__(s, d):
        s.d = d; s.mon = [(a, b, c) for a in range(d + 1) for b in range(d + 1 - a) for c in range(d + 1 - a - b)]; s.nk = len(s.mon); s.pos = {m: i for i, m in enumerate(s.mon)}
        s.lin = [s.pos[(1, 0, 0)], s.pos[(0, 1, 0)], s.pos[(0, 0, 1)]]; s.sub = {}
        P = sorted({tuple(x + y for x, y in zip(a, b)) for a in s.mon for b in s.mon}); ix = {m: i for i, m in enumerate(P)}; s.np = len(P)
        s.px = array.array('h', [ix[tuple(x + y for x, y in zip(a, b))] for a in s.mon for b in s.mon]); s.keep = array.array('h', [s.pos.get(m, -1) for m in P])

    def low(s, g):
        """places of the monomials of degree <= g"""
        if g not in s.sub: s.sub[g] = [s.pos[m] for m in ((a, b, c) for a in range(g + 1) for b in range(g + 1 - a) for c in range(g + 1 - a - b))]
        return s.sub[g]


def encode(co):
    """one polynomial as a number: 7 bits digit width w, number n of digits, then n digits of w bits with offset 2^(w-1)"""
    n = len(co)
    while n and co[n - 1] == 0: n -= 1
    w = max([x.bit_length() for x in co[:n]] + [0]); w = w + 1 if w else 1; off = 1 << (w - 1); x = 0
    for v in reversed(co[:n]): x = x << w | (v + off)
    b = n.bit_length(); return w | b << 7 | n << 14 | x << (14 + b)


def decode(x, nk):
    w = x & 127; b = x >> 7 & 127; n = x >> 14 & ((1 << b) - 1); x >>= 14 + b; off = 1 << (w - 1); k = (1 << w) - 1; out = [0] * nk
    for i in range(n): out[i] = (x & k) - off; x >>= w
    return out


# ---------------------------------------------------------------- derivative of a straight-line program
# nodes: (fv i) unknown i, (pv i) parameter i, (cst a b) = (a + i b) / 2^60, (add x y), (sub x y), (neg x), (mul x y), (smul k x); x, y count back from the node itself (1 = the node before)
class Dag:
    """nodes (op, a, b, r) without repetition: 'i' input a, 'c' constant r, 0 add, 1 sub, 2 neg, 3 mul, 5 times the real number r; None = 0"""
    def __init__(s): s.n = []; s.ix = {}
    def mk(s, k):
        i = s.ix.get(k)
        if i is None: i = s.ix[k] = len(s.n); s.n.append(k)
        return i
    def inp(s, i): return s.mk(('i', i, -1, 0.0))
    def con(s, c): return s.mk(('c', -1, -1, complex(c)))
    def isc(s, i): return s.n[i][0] == 'c'
    def add(s, a, b):
        if a is None: return b
        if b is None: return a
        if s.isc(a) and s.isc(b): return s.con(s.n[a][3] + s.n[b][3])
        if s.isc(a) and s.n[a][3] == 0: return b
        if s.isc(b) and s.n[b][3] == 0: return a
        return s.mk((0, min(a, b), max(a, b), 0.0))
    def neg(s, a): return None if a is None else (s.con(-s.n[a][3]) if s.isc(a) else s.mk((2, a, -1, 0.0)))
    def sub(s, a, b):
        if b is None: return a
        if a is None: return s.neg(b)
        if s.isc(a) and s.isc(b): return s.con(s.n[a][3] - s.n[b][3])
        if s.isc(b) and s.n[b][3] == 0: return a
        return s.mk((1, a, b, 0.0))
    def mul(s, a, b):
        if a is None or b is None: return None
        if s.isc(b): a, b = b, a
        if s.isc(a):
            c = s.n[a][3]
            if s.isc(b): d = s.n[b][3]; return s.con(complex(c.real * d.real, c.real * d.imag + c.imag * d.real)) if c.imag == 0 or d.imag == 0 else s.con(c * d)
            if c == 1: return b
            if c == -1: return s.neg(b)
            if c.imag == 0: return s.mk((5, b, -1, c.real))
            return s.mk((3, a, b, 0.0))
        return s.mk((3, min(a, b), max(a, b), 0.0))


class FloatProg:
    """F and dF/dz as one program for tubes.c, results in reused slots"""
    def __init__(s, m, FP, FO):
        g = Dag(); one = float(ONE); v, dv = [], []
        for i, nd in enumerate(FP):
            t = nd[0]; ref = lambda x: i - max(1, x)
            if t == 'fv': v.append(g.inp(nd[1])); dv.append({nd[1]: g.con(1.0)})
            elif t == 'pv': v.append(g.inp(m + nd[1])); dv.append({})
            elif t == 'cst': v.append(g.con(complex(nd[1] / one, nd[2] / one))); dv.append({})
            elif t == 'neg': a = ref(nd[1]); v.append(g.neg(v[a])); dv.append({j: g.neg(x) for j, x in dv[a].items()})
            elif t == 'smul': a = ref(nd[2]); k = g.con(float(nd[1])); v.append(g.mul(k, v[a])); dv.append({j: g.mul(k, x) for j, x in dv[a].items()})
            elif t in ('add', 'sub'): a, b = ref(nd[1]), ref(nd[2]); o = g.add if t == 'add' else g.sub; v.append(o(v[a], v[b])); dv.append({j: o(dv[a].get(j), dv[b].get(j)) for j in sorted(set(dv[a]) | set(dv[b]))})
            elif t == 'mul': a, b = ref(nd[1]), ref(nd[2]); v.append(g.mul(v[a], v[b])); dv.append({j: g.add(g.mul(dv[a].get(j), v[b]), g.mul(v[a], dv[b].get(j))) for j in sorted(set(dv[a]) | set(dv[b]))})
            else: raise ValueError(nd)
        F, J = [v[k] for k in FO], [[dv[k].get(j) for j in range(m)] for k in FO]; outs = [x for x in F if x is not None] + [x for r in J for x in r if x is not None]; use, st = set(), list(outs)
        while st:
            i = st.pop()
            if i in use: continue
            use.add(i); k = g.n[i]
            if k[0] not in ('i', 'c'): st += [x for x in k[1:3] if x >= 0]
        order = sorted(use); nin = m + 3; cons = [i for i in order if g.n[i][0] == 'c']; ops = [i for i in order if g.n[i][0] not in ('i', 'c')]; sl = {i: g.n[i][1] for i in order if g.n[i][0] == 'i'}
        for j, i in enumerate(cons): sl[i] = nin + j
        last = {i: i for i in ops}
        for i in ops:
            for x in g.n[i][1:3]:
                if x in last: last[x] = max(last[x], i)
        keep, free, top, dead = set(outs), [], nin + len(cons), {}
        for i in ops:
            if i not in keep: dead.setdefault(last[i], []).append(i)
        O, D, A, B, R = [], [], [], [], []
        for i in ops:
            k = g.n[i]; a = sl[k[1]]; b = sl[k[2]] if k[2] >= 0 else 0
            if free: d = free.pop()
            else: d = top; top += 1
            for x in dead.get(i, ()):
                if x != i: free.append(sl[x])
            sl[i] = d; O.append(4 if k[0] == 3 and k[1] == k[2] else k[0]); D.append(d); A.append(a); B.append(b); R.append(k[3] if k[0] == 5 else 0.0)
        i4 = lambda v: array.array('i', v or [0]); f8 = lambda v: array.array('d', v or [0.0])
        s.keepalive = [i4(O), i4(D), i4(A), i4(B), f8(R), f8([x for i in cons for x in (g.n[i][3].real, g.n[i][3].imag)]), i4([-1 if x is None else sl[x] for x in F]), i4([-1 if x is None else sl[x] for r in J for x in r])]
        s.nslot = top; s.c = _Prog(top, nin, m, 3, len(cons), len(ops), *[_a(a) for a in s.keepalive])


class KeyProg:
    """the key polynomials: exact program for poly_eval and the bounds that go with it"""
    def __init__(s, YP, YO):
        s.n = len(YP); s.YO = [min(k, s.n - 1) for k in YO]; op, xa, ya, ca, cb, s.sc = [], [], [], [], [], []
        for i, nd in enumerate(YP):
            t = nd[0]; ref = lambda x: i - max(1, x); a = b = x = y = 0
            if t == 'fv': o, y = 1, nd[1]; q = (1, nd[1], 0)
            elif t == 'pv': o, x, y = 1, 1, nd[1]; q = (2, nd[1], 0)
            elif t == 'cst': o, a, b = 2, nd[1], nd[2]; q = (0, abs(a) + abs(b), 0)
            elif t in ('add', 'sub', 'mul'): o, x, y = {'add': 4, 'sub': 5, 'mul': 7}[t], ref(nd[1]), ref(nd[2]); q = (4 if t == 'mul' else 3, x, y)
            elif t == 'neg': o, x = 6, ref(nd[1]); q = (5, x, 1)
            elif t == 'smul': o, a, x = 8, nd[1], ref(nd[2]); q = (5, x, abs(nd[1]))
            else: raise ValueError(nd)
            op.append(o); xa.append(x); ya.append(y); ca.append(a); cb.append(b); s.sc.append(q)
        s.op, s.xa, s.ya = (array.array('i', v) for v in (op, xa, ya)); s.ca, s.cb = (array.array('Q', [w for v in L for w in (v & 0xffffffffffffffff, v >> 64 & 0xffffffffffffffff)]) for L in (ca, cb))


def _wide(ps):
    """list of coefficient lists as 128-bit numbers"""
    return b''.join(v.to_bytes(16, 'little', signed=True) for p in ps for v in p)


class Kind:
    def __init__(s, J): s.m, s.index, s.nkeys = J['m'], J['kind_index'], len(J['YO']); s.J = J; s.f = s.y = None
    def floats(s):
        if s.f is None: s.f = FloatProg(s.m, s.J['FP'], s.J['FO'])
        return s.f
    def keys(s):
        if s.y is None: s.y = KeyProg(s.J['YP'], s.J['YO'])
        return s.y


_LAY, _WK = {}, {}


def layout(d):
    if d not in _LAY: _LAY[d] = Layout(d)
    return _LAY[d]


def fit(kind, form, cs, hs, z0):
    """(root at the centre, units and dropped bits of the centres [unknown][re / im][nk], the same of the inverse [row][column][re / im][nky], polynomial of unknown 0 as doubles); form = (d, degree of the inverse, N, steps)"""
    d, dy, N, steps = form; L = lib(); P = kind.floats(); m = kind.m; nk = (d + 1) * (d + 2) * (d + 3) // 6; ny = (dy + 1) * (dy + 2) * (dy + 3) // 6; key = (P.nslot, m, N, d); G = d + 1
    if key not in _WK: _WK[key] = ctypes.create_string_buffer(8 * L.tube_work(P.nslot, m, N, d) + 64)
    w = array.array('d', [x for p in CIRCLE[N] for x in p]); c, h = array.array('d', [x / ONE for x in cs]), array.array('d', [x / ONE for x in hs]); z = array.array('d', [x for v in z0 for x in (v.real, v.imag)])
    cu, yu = array.array('q', bytes(16 * m * nk)), array.array('q', bytes(16 * m * m * ny)); cd, yd = array.array('i', bytes(4 * m)), array.array('i', bytes(4 * m * m)); raw = array.array('d', bytes(16 * G ** 3)); wk = ctypes.addressof(_WK[key]); wk += -wk % 64
    e = L.tube_fit(ctypes.addressof(P.c), N, _a(w), d, dy, steps, _a(c), _a(h), _a(z), 52, 32, wk, _a(cu), _a(cd), _a(yu), _a(yd), _a(raw))
    if e: raise ArithmeticError('no convergence (%d)' % e)
    return [complex(z[2 * i], z[2 * i + 1]) for i in range(m)], cu, cd, yu, yd, raw


def key_polys(kind, lay, cs, hs, cen, rad):
    """exact key polynomials: list of (re, im, bound of the coefficients, bound of the rest)"""
    y, nk, L = kind.keys(), lay.nk, lib(); n = y.n; un = _wide(p for q in cen for p in q); pp, pb = [], []
    for c, h, k in zip(cs, hs, lay.lin): v = [0] * nk; v[0] = c; v[k] = h; pp += [v, [0] * nk]; pb.append((abs(c) + abs(h), 0))
    out = ctypes.create_string_buffer(32 * n * nk + 16); K, D = (array.array('Q', bytes(32 * n)) for _ in range(2)); wk = ctypes.create_string_buffer(96 * lay.np + 16); al = lambda b: ctypes.addressof(b) + -ctypes.addressof(b) % 16
    ub, pw = ctypes.create_string_buffer(len(un) + 16), _wide(pp); pc = ctypes.create_string_buffer(len(pw) + 16); ctypes.memmove(al(ub), un, len(un)); ctypes.memmove(al(pc), pw, len(pw))
    ca, cb = ctypes.create_string_buffer(16 * n + 16), ctypes.create_string_buffer(16 * n + 16); ctypes.memmove(al(ca), y.ca.tobytes(), 16 * n); ctypes.memmove(al(cb), y.cb.tobytes(), 16 * n)
    e = L.poly_eval(nk, lay.np, _a(lay.px), _a(lay.keep), SC, n, _a(y.op), _a(y.xa), _a(y.ya), al(ca), al(cb), al(ub), al(pc), al(out), _a(K), _a(D), al(wk))
    if e: raise ArithmeticError('key polynomial out of range')
    ub = [(sum(abs(v) for p in q for v in p), r) for q, r in zip(cen, rad)]; r = []; up = lambda x: (x + ONE - 1) >> SC; two = 2 * nk; big = lambda a, i: a[4 * i] | a[4 * i + 1] << 64 | a[4 * i + 2] << 128 | a[4 * i + 3] << 192
    for i, (k, a, b) in enumerate(y.sc):
        if k == 0: r.append((a, 0))
        elif k == 1: r.append(ub[a])
        elif k == 2: r.append(pb[a])
        elif k == 3: r.append((r[a][0] + r[b][0], r[a][1] + r[b][1]))
        elif k == 5: r.append((b * r[a][0], b * r[a][1]))
        else:
            (l1, e1), (l2, e2) = r[a], r[b]; assert (l1 + 1) * (l2 + 1) < 1 << 183
            r.append((up(big(K, i)) + two, up(big(D, i) + e1 * (l2 + e2) + e2 * l1) + two))
    base, res = al(out), []
    for k in y.YO:
        b = ctypes.string_at(base + 32 * k * nk, 32 * nk); v = [int.from_bytes(b[16 * i:16 * i + 16], 'little', signed=True) for i in range(2 * nk)]; res.append((v[:nk], v[nk:], r[k][0], r[k][1]))
    return res


def key_range(q):
    """value of a key on its tube: centre (re, im) and range"""
    a, b = q[0][0], q[1][0]; return (a, b, sum(map(abs, q[0])) - abs(a) + sum(map(abs, q[1])) - abs(b) + q[3])
