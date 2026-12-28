""
import os, sys, struct, types, ctypes as ct
HERE = os.path.dirname(os.path.abspath(__file__)); SO = os.environ.get('MIXTM4C') or next(p for p in (os.path.join(HERE, 'mixtm4c_v3.so'), os.path.join(os.path.dirname(HERE), 'c', 'mixtm4c_v3.so')) if os.path.exists(p))
L = ct.CDLL(SO); vp = ct.c_void_p; ci = ct.c_int; fb = int.from_bytes
LIM = 1 << 117; LIM2 = 1 << 126; ELIM = 1 << 158; PLIM = 1 << 182; OUT = (ct.c_char * 128)(); O16 = (ct.c_char * 16)(); ZE = bytes(128)
O = {}; OR = {}; OL = {}; T = None; KD = {}; SH = {}
class KI:
    """what one kit (degree, width, weights) needs"""
    __slots__ = ('D', 'w', 'N', 'BUF', 'ZERO', 'Q', 'POS', 'NB', 'ZB', 'OFFS', 'H', 'G', 'MON', 'IX', 'DEG', 'cmul', 'add', 'neg', 'scale', 'n1', 'split', 'keep')
    def __init__(s, D, w, w2, w3):
        s.D, s.w = D, w; s.MON = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]; s.N = len(s.MON); s.IX = {t: k for k, t in enumerate(s.MON)}; s.DEG = [sum(t) for t in s.MON]; s.BUF = ct.c_char * (16 * s.N); s.ZERO = s.BUF(); s.Q = struct.Struct('<' + 'Qq' * s.N)
        s.NB = w // 8; s.H = 1 << (w - 1); s.G = 1 << (w - 2); s.POS = [s.NB * (t[0] + w2 * t[1] + w3 * t[2]) for t in s.MON]; z = bytearray(max(s.POS) + s.NB)
        for o in s.POS: z[o:o + s.NB] = s.H.to_bytes(s.NB, 'little')
        s.ZB = bytes(z); s.OFFS = fb(z, 'little')
        for n, a in (('cmul', [vp, vp, vp, vp, ct.c_char_p, vp, vp, vp, ci]), ('add', [vp, vp, vp, ci]), ('neg', [vp, vp]), ('scale', [vp, ct.c_char_p, vp]), ('n1', [vp, vp]), ('split', [vp, ci, ci, vp, vp]), ('keep', [vp, ci, ci, vp])):
            f = getattr(L, 'mt%d_%s' % (D, n)); f.argtypes = a; f.restype = ci if n == 'cmul' else None; setattr(s, n, f)
class PMc:
    __slots__ = ('b', 'e', 'bd', '_v', '_n', 'k')
    def __init__(s, k, b, e, bd, n=None): s.k = k; s.b = b; s.e = e; s.bd = bd; s._v = None; s._n = n
    @property
    def v(s):
        if s._v is None:
            k = s.k; z = bytearray(k.ZB); q = k.Q.unpack(s.b); H, NB, P = k.H, k.NB, k.POS
            for i in range(k.N):
                x = (q[2 * i + 1] << 64) + q[2 * i]
                if x: o = P[i]; z[o:o + NB] = (x + H).to_bytes(NB, 'little')
            s._v = fb(z, 'little') - k.OFFS
        return s._v
    def __iter__(s): return iter((s.v, s.e, s.bd))
    def __getitem__(s, i): return (s.v, s.e, s.bd)[i]
    def __len__(s): return 3
    def __eq__(s, o): return tuple(s) == tuple(o)
    def __ne__(s, o): return tuple(s) != tuple(o)
    __hash__ = None
    def __repr__(s): return 'PM(v=%d, e=%d, bd=%d)' % (s.v, s.e, s.bd)
def ki(K):
    """the data of the kit K, or None where the C path does not know it"""
    r = KD.get(id(K))
    if r is None:
        l = K.L; key = (l.D, l.w, l.w2, l.w3); k = None
        if K.S == 64 and 1 <= l.D <= 12 and 136 <= l.w <= 256 and l.w % 8 == 0:
            if key not in SH: SH[key] = KI(*key) if T.layout_ok(l) and T.monos(l.D) == [(d - i, i - j, j) for d in range(l.D + 1) for i in range(d + 1) for j in range(i + 1)] else None
            k = SH[key]
        r = KD[id(K)] = (k, K)
    return r[0]
def ok(K): return ki(K) is not None
def full(k, b): q = k.Q.unpack(b); return [(q[2 * i + 1] << 64) + q[2 * i] for i in range(k.N)]
def pack(k, l): b = k.BUF(); k.Q.pack_into(b, 0, *[y for x in l for y in (x & 0xffffffffffffffff, x >> 64)]); return b
def asc(k, x):
    """the model as object of this module (kit data k), or None where a digit is too large"""
    if type(x) is PMc: return x if x.k is k else asc(k, T.PM(x.v, x.e, x.bd))
    if x.bd == 0: return PMc(k, k.ZERO, x.e, 0, 0) if x.v == 0 else None
    if x.bd >= LIM2: return None
    NB, H = k.NB, k.H; z = (x.v + k.OFFS).to_bytes(len(k.ZB) + NB, 'little'); return PMc(k, pack(k, [fb(z[o:o + NB], 'little') - H for o in k.POS]), x.e, x.bd)
def old(x): return x if type(x) is not PMc else T.PM(x.v, x.e, x.bd)
def n1_(x):
    if x._n is None: x.k.n1(x.b, O16); x._n = fb(O16.raw, 'little')
    return x._n
def n1(K, x): return n1_(x) if type(x) is PMc else O['n1'](K, x)
def pconst(K, v):
    k = ki(K)
    if k is None or not -LIM2 < v < LIM2: return O['pconst'](K, v)
    b = k.BUF(); b[0:16] = int(v).to_bytes(16, 'little', signed=True); return PMc(k, b, 0, abs(v), abs(v))
def plin(K, c, h, i):
    k = ki(K)
    if k is None or abs(c) + abs(h) >= LIM2: return O['plin'](K, c, h, i)
    b = k.BUF(); b[0:16] = int(c).to_bytes(16, 'little', signed=True); b[16 * (i + 1):16 * (i + 2)] = int(h).to_bytes(16, 'little', signed=True); return PMc(k, b, 0, abs(c) + abs(h))
def padd_(K, x, y, sub):
    bd = x.bd + y.bd; k = ki(K)
    if k is not None and bd < LIM2:
        x, y = asc(k, x), asc(k, y); e = x.e + y.e
        if y.bd == 0: return PMc(k, x.b, e, bd, x._n)
        if x.bd == 0 and not sub: return PMc(k, y.b, e, bd, y._n)
        r = k.BUF(); k.add(x.b, y.b, r, sub); return PMc(k, r, e, bd)
    return O['psub' if sub else 'padd'](K, old(x), old(y))
def padd(K, x, y): return padd_(K, x, y, 0)
def psub(K, x, y): return padd_(K, x, y, 1)
def pneg(x):
    if type(x) is not PMc: return O['pneg'](x)
    if x.bd == 0: return x
    r = x.k.BUF(); x.k.neg(x.b, r); return PMc(x.k, r, x.e, x.bd, x._n)
def pscale(K, v, x):
    w = abs(v); k = ki(K)
    if k is not None and w < LIM2 and x.bd * w < LIM2:
        x = asc(k, x); r = k.BUF(); k.scale(x.b, int(v).to_bytes(16, 'little', signed=True), r); return PMc(k, r, x.e * w, x.bd * w)
    return O['pscale'](K, v, old(x))
def cm(K, x, y, ser):
    k = ki(K); a, b = x; c, d = y
    if k is None: return O['cmulS' if ser else 'cmulC'](K, (old(a), old(b)), (old(c), old(d)))
    A, B = a.bd + b.bd, c.bd + d.bd; P = A * B
    if P >= k.G:
        if ser: return PMc(k, k.ZERO, 0, 0, 0), PMc(k, k.ZERO, 0, 0, 0)
        E = T.ceilS(K, (T.mag1(K, a) + T.mag1(K, b)) * (T.mag1(K, c) + T.mag1(K, d))); return PMc(k, k.ZERO, E, 0, 0), PMc(k, k.ZERO, E, 0, 0)
    if A < LIM and B < LIM and P < PLIM:
        if type(a) is not PMc or a.k is not k: a = asc(k, a)
        if type(b) is not PMc or b.k is not k: b = asc(k, b)
        if type(c) is not PMc or c.k is not k: c = asc(k, c)
        if type(d) is not PMc or d.k is not k: d = asc(k, d)
        if ser: e = ZE
        elif max(a.e, b.e, c.e, d.e) < ELIM: e = a.e.to_bytes(32, 'little') + b.e.to_bytes(32, 'little') + c.e.to_bytes(32, 'little') + d.e.to_bytes(32, 'little')
        else: e = None
        if e is not None:
            r, i = k.BUF(), k.BUF(); k.cmul(a.b, b.b, c.b, d.b, e, r, i, OUT, ser); o = OUT.raw; u, v = fb(o[32:64], 'little'), fb(o[96:128], 'little'); return PMc(k, r, fb(o[0:32], 'little'), u, u), PMc(k, i, fb(o[64:96], 'little'), v, v)
    return O['cmulS' if ser else 'cmulC'](K, (old(a), old(b)), (old(c), old(d)))
def cmulC(K, x, y): return cm(K, x, y, 0)
def cmulS(K, x, y): return cm(K, x, y, 1)
def digits(K, x):
    if type(x) is not PMc:
        k = ki(K); y = asc(k, x) if k is not None else None
        if y is None: return O['digits'](K, x)
        x = y
    return dict(zip(x.k.MON, full(x.k, x.b)))
def caddErr(x, er, ei):
    a, b = x; return (PMc(a.k, a.b, a.e + er, a.bd, a._n) if type(a) is PMc else T.PM(a.v, a.e + er, a.bd)), (PMc(b.k, b.b, b.e + ei, b.bd, b._n) if type(b) is PMc else T.PM(b.v, b.e + ei, b.bd))
def pcast(Ks, Kd, x):
    s, d = ki(Ks), ki(Kd)
    if s is not None and d is not None and s.w == d.w and x.bd < LIM2:
        x = asc(s, x)
        if s is d: return x
        r = d.BUF(); n = 16 * min(s.N, d.N); ct.memmove(r, x.b, n)
        if d.D >= s.D: return PMc(d, r, x.e, x.bd, x._n)
        d.n1(r, O16); m = fb(O16.raw, 'little'); return PMc(d, r, x.e + n1_(x) - m, x.bd, m)
    return O['pcast'](Ks, Kd, old(x))
def c0(K, x): return fb(x.b[0:16], 'little', signed=True) if type(x) is PMc else OR['c0'](K, x)
def pcstD(K, k, e):
    """MixTM5.pcstD: exact k / 2^e at the scale of the kit for e <= S; else floored with error 1"""
    if e <= K.S: return T.pconst(K, k * 2 ** (K.S - e))
    r = T.pconst(K, (k * 2 ** K.S) // 2 ** e); return PMc(r.k, r.b, r.e + 1, r.bd, r._n) if type(r) is PMc else T.PM(r.v, r.e + 1, r.bd)
def poly(x): return PMc(x.k, x.b, 0, x.bd, x._n) if type(x) is PMc else T.PM(x.v, 0, x.bd)
def exact(K, ct_, md):
    """_exact_ct of the engine: the parts of degree <= md, no error"""
    o = []; k = ki(K)
    for x in ct_:
        y = asc(k, x); r = k.BUF(); k.keep(y.b, md, 0, r); k.n1(r, O16); n = fb(O16.raw, 'little'); o.append(PMc(k, r, 0, n, n))
    return o[0], o[1]
def dig(x, md, nocst=False):
    k = x.k; q = full(k, x.b); return [(k.MON[i], q[i]) for i in range(1 if nocst else 0, k.N) if q[i] and k.DEG[i] <= md]

def presT(K, a, hi, x):
    k = ki(K)
    if k is None or x.bd >= LIM: return OR['presT'](K, a, hi, old(x))
    if x.bd == 0: return x if type(x) is PMc or x.v == 0 else OR['presT'](K, a, hi, x)
    m = k.D * k.N
    if x.bd + m >= k.G: return OR['presT'](K, a, hi, old(x))
    if type(x) is not PMc or x.k is not k: x = asc(k, x)
    r = k.BUF(); k.split(x.b, a, 1 if hi else -1, r, O16); s = fb(O16.raw, 'little'); return PMc(k, r, x.e + m, s, s)
# ---- the engine's own parts
def presAffT(K, a, cn, wn, k_, x):
    k = ki(K)
    if k_ == 1 and wn == 1 and cn in (1, -1) and k is not None and x.bd < LIM:
        if x.bd == 0: return x if type(x) is PMc else asc(k, x)
        x = asc(k, x); r = k.BUF(); k.split(x.b, a, cn, r, O16); s = fb(O16.raw, 'little'); return PMc(k, r, x.e + k.D * k.N, s, s)
    return OL['presAffT'](K, a, cn, wn, k_, old(x))
def digToPMFast(K, cs):
    k = ki(K)
    if k is None: return OL['digToPMFast'](K, cs)
    l = [0] * k.N; e = bd = 0; IX = k.IX
    for m, v in cs:
        v = int(v); i = IX.get((m[0], m[1], m[2]))
        if i is None: e += abs(v)
        else: l[i] += v; bd += abs(v)
    if bd >= LIM2: return OL['digToPMFast'](K, cs)
    return PMc(k, pack(k, l), e, bd) if bd else PMc(k, k.ZERO, e, 0, 0)
def make_inv_hint_fast(K, A, max_deg=5):
    """the engine's function, same numbers"""
    k = ki(K)
    if k is None or k.D != 5 or A[0].bd >= LIM or A[1].bd >= LIM: return OL['make_inv_hint_fast'](K, A, max_deg)
    A = (asc(k, A[0]), asc(k, A[1])); r0, i0 = c0(K, A[0]), c0(K, A[1])
    if r0 == 0 and i0 == 0: return None
    E = sys.modules['light_bridge_fast_engine']; mp, mpf, mpc = E.mp, E.mpf, E.mpc; mp.dps = 50; S = mpf(1 << K.S); inv0 = 1 / mpc(mpf(r0) / S, mpf(i0) / S); B = (T.pconst(K, int(mp.nint(inv0.real * S))), T.pconst(K, int(mp.nint(inv0.imag * S)))); P = (poly(A[0]), poly(A[1])); two = T.ccst(K, 2, 0)
    for dlim in (1, 2, max_deg, max_deg): B = exact(K, T.cmulC(K, B, T.csub(K, two, T.cmulC(K, P, B))), min(dlim, max_deg))
    D = T.csub(K, T.ccst(K, 1, 0), T.cmulC(K, A, B)); q = T.mag1(K, D[0]) + T.mag1(K, D[1]); twoS = 1 << K.S
    if q >= twoS: return None
    bbd = T.mag1(K, B[0]) + T.mag1(K, B[1]); den = twoS - q; err = (bbd * q + den - 1) // den + 1; assert bbd * q <= err * den; return dig(B[0], max_deg), dig(B[1], max_deg), err
def install(engine=None, log=False):
    """patches the modules that are loaded (call it again after further imports)"""
    global T
    import mixtm4_twin_v1 as T_
    if T is None:
        T = T_; own = T.__dict__
        for n in ('n1', 'pconst', 'plin', 'padd', 'psub', 'pneg', 'pscale', 'cmulC', 'cmulS', 'digits', 'caddErr', 'pcast'): O[n] = own[n]
        # the older functions call each other by module names: give them the older ones; functions of an older speed patch (closures, other modules) stay as they are
        ns = dict(own); mine = lambda f: isinstance(f, types.FunctionType) and f.__closure__ is None and f.__globals__ is own
        cp = lambda f: types.FunctionType(f.__code__, ns, f.__name__, f.__defaults__)
        for n, f in list(ns.items()):
            if mine(f): ns[n] = cp(f)
        for n in O: O[n] = ns[n]
        for n in O: setattr(T, n, globals()[n])
    R = sys.modules.get('m9mixr_twin_v1')
    if R is not None and 'c0' not in OR: OR['c0'] = R.c0; R.c0 = c0
    M = sys.modules.get('mixcore_twin_v4')
    if M is not None and 'pcstD' not in OR: OR['pcstD'] = M.pcstD; M.pcstD = pcstD
    M = sys.modules.get('mixcheckE_twin_v1')
    if M is not None and 'Ec0' not in OR and hasattr(M, 'c0'): OR['Ec0'] = M.c0; M.c0 = lambda K, x: c0(K, x) if type(x) is PMc else OR['Ec0'](K, x)
    M = sys.modules.get('restr_twin_v1')
    if M is not None and 'presT' not in OR: OR['presT'] = M.presT; M.presT = presT; OR['Rc0'] = M.c0; M.c0 = lambda K, x: c0(K, x) if type(x) is PMc else OR['Rc0'](K, x)
    M = sys.modules.get('p0_twin_v1')
    if M is not None and 'p0' not in OR: OR['p0'] = (M.cnj, M.pn); M.cnj = lambda T_, x: (x[0], T.pneg(x[1])); M.pn = lambda T_, x: T.pneg(x)
    M = sys.modules.get('gr_emit_v1')
    if log and M is not None and 'l2' not in OR:
        OR['l2'] = M.l2; import math
        def l2(v):
            a = float(abs(v)); return math.log2(a) if 1e-290 < a < 1e290 else OR['l2'](v)
        M.l2 = l2
    E = sys.modules.get('light_bridge_fast_engine')
    if E is not None and 'presAffT' not in OL: OL['presAffT'] = E.presAffT; OL['digToPMFast'] = E.digToPMFast; OL['make_inv_hint_fast'] = E.make_inv_hint_fast; E.presAffT = presAffT; E.digToPMFast = digToPMFast; E.make_inv_hint_fast = make_inv_hint_fast
    return T
