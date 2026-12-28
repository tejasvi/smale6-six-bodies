""
import ctypes, os, sys, inspect
import numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(os.path.join(HERE, 'vkins_v2.so')); LW = ctypes.CDLL(os.path.join(HERE, 'wkins_v1.so')); I = ctypes.c_int; P = ctypes.c_void_p
CHECK = os.environ.get('VFAST_CHECK') == '1'; stat = dict(run=0, refused=0, old=0, differ=0, run9=0, run11=0, plain=0, wide=0, wide_twice=0, wide_old=0); SC = 2 ** 80; N0 = 14; _fb = int.from_bytes; LIM = 1 << 116
OPS = dict(cst=0, var=1, add=2, sub=3, mul=4, neg=5, conj=6)
_ci = {}; _cv = bytearray(); _cd = bytearray(); _cw = bytearray(); _st = {}; _ev = {}; _kit = {}; _pr = {}


class Range(Exception): pass


def const(x):
    re, im = (x[1] * SC, 0) if len(x) == 2 else (x[1], x[2]); k = _ci.get((re, im))
    if k is None:
        a, b = re >> 16, im >> 16
        if abs(a) >= LIM or abs(b) >= LIM: raise Range
        if len(_ci) > 100000: raise Range
        k = _ci[(re, im)] = len(_ci); _cv.extend(a.to_bytes(16, 'little', signed=True) + b.to_bytes(16, 'little', signed=True)); _cd.extend(np.array([re / SC, im / SC]).tobytes()); _cw.extend(re.to_bytes(32, 'little', signed=True) + im.to_bytes(32, 'little', signed=True))
    return k


def flat(x, op, ar):
    o = x[0]
    if o == 'var': op.append(1); ar.append(x[1])
    elif o == 'cst': op.append(0); ar.append(const(x))
    elif o in ('neg', 'conj'): flat(x[1], op, ar); op.append(OPS[o]); ar.append(0)
    else: flat(x[1], op, ar); flat(x[2], op, ar); op.append(OPS[o]); ar.append(0)


def step(st):
    r = _st.get(id(st))
    if r is None or r[0] is not st:
        if len(_st) > 200000: _st.clear(); _pr.clear()
        if st['kind'] == 'rcp': r = (st, 1, st['x'], b'', b'', 0)
        elif st['kind'] == 'ce': op, ar = [], []; flat(st['x'], op, ar); r = (st, 0, 0, np.array(op, np.int32).tobytes(), np.array(ar, np.int32).tobytes(), len(op))
        else: raise Range
        _st[id(st)] = r
    return r


def prog(st, n0):
    """a whole program for the C code; programs made of the same step objects are kept"""
    key = tuple(map(id, st)); r = _pr.get(key)
    if r is None:
        if any(q['slot'] != n0 + i for i, q in enumerate(st)): raise Range
        S = [step(q) for q in st]; n = len(S); kind = np.fromiter((q[1] for q in S), np.int32, n); x = np.fromiter((q[2] for q in S), np.int32, n); beg = np.zeros(n + 1, np.int32); np.cumsum(np.fromiter((q[5] for q in S), np.int32, n), out=beg[1:])
        if len(_pr) > 3000: _pr.clear()
        r = _pr[key] = (n, kind, x, beg, b''.join(q[3] for q in S), b''.join(q[4] for q in S), list(st), n0)
    if r[7] != n0: raise Range
    return r


class Kit:
    def __init__(s, K, T):
        s.K, s.T, s.g, s.w, s.w2, s.w3 = K, T, K.L.D, K.L.w, K.L.w2, K.L.w3; s.wb = s.w // 8; s.ok = s.w % 8 == 0 and K.S == 64 and s.g <= 12 and s.w >= 160; s.oin = T.oin(K); s.nb = (s.g * s.w3 + 1) * s.wb; s.sz = L.mk_sz(I(s.g)); s.nm = (s.sz - 4) // 2
        t = (ctypes.c_int * (3 * s.nm))(); L.mk_perm(I(s.g), t); ix = {(t[3 * k], t[3 * k + 1], t[3 * k + 2]): k for k in range(s.nm)}; s.perm = np.array([ix[tuple(m)] for m in T.monos(s.g)])

    def row(s, z):
        """a complex number of the twin as a row of 128 bit numbers"""
        r = _ev.get(id(z))
        if r is not None and r[0] is z and r[2] is s: return r[1]
        h = b''; c = b''
        for x in z:
            if x.e >= 1 << 119 or x.bd >= LIM or x.e < 0: raise Range
            try: q = (x.v + s.oin).to_bytes(s.nb, 'little')
            except OverflowError: raise Range
            o = ctypes.create_string_buffer(16 * s.nm)
            if L.mk_unpack(I(s.g), I(s.w2), I(s.w3), I(s.wb), q, o): raise Range
            h += x.e.to_bytes(16, 'little') + x.bd.to_bytes(16, 'little'); c += o.raw
        if len(_ev) > 5000: _ev.clear()
        _ev[id(z)] = (z, h + c, s); return h + c


def kit(K, T):
    k = _kit.get(id(K))
    if k is None or k.K is not K: k = _kit[id(K)] = Kit(K, T)
    if not k.ok: raise Range
    return k


class Regs:
    """the registers of a run; only those of slots are kept, made into packed numbers when somebody asks"""
    def __init__(s, kt, V, n, env, reg, nreg, done, old, n0): s.k, s.V, s.n, s.env, s.nreg, s.done, s.old, s.n0 = kt, V, n, env, nreg, done, old, n0; s.at = {}; [s.at.setdefault(r, k) for k, r in enumerate(reg)]; s.c = {}; s.H = None; s.full = None

    def __len__(s): return s.nreg

    def __getitem__(s, r):
        z = s.c.get(r)
        if z is not None: return z
        k = s.at.get(r)
        if k is None or k - s.n0 >= s.done:
            if s.full is None: s.full = s.old()
            return s.full[r]
        if k < s.n0: z = s.env[k]
        else:
            q = s.k; b = (k - s.n0) * q.sz * 16; h = s.V.raw[b:b + 64]; o = ctypes.create_string_buffer(q.nb); p = []
            for j in (0, 1): L.mk_pack(I(q.g), I(q.w2), I(q.w3), I(q.wb), P(ctypes.addressof(s.V) + b + 64 + j * q.nm * 16), o); p.append(q.T.PM(_fb(o.raw, 'little') - q.oin, _fb(h[32 * j:32 * j + 16], 'little'), _fb(h[32 * j + 16:32 * j + 32], 'little')))
            z = tuple(p)
        s.c[r] = z; return z

    def hull(s):
        if s.H is None: q = s.k; s.H = ctypes.create_string_buffer(64 * s.done + 64); s.Pd = np.empty((s.done, 2, q.nm)); s.E = np.empty(s.done); L.mk_hull(I(q.g), I(s.done), s.V, s.H, P(s.Pd.ctypes.data), P(s.E.ctypes.data)); s.hb = s.H.raw
        return s.hb

    def hd(s, r):
        """hull_data of the register r, or None"""
        k = s.at.get(r)
        if k is None or k < s.n0 or k - s.n0 >= s.done: return None
        h = s.hull(); o = 64 * (k - s.n0); c = [_fb(h[o + 16 * j:o + 16 * j + 16], 'little', signed=True) for j in range(4)]; return c[0], c[1], s.k.K.S, c[2], c[3]


class WRegs:
    """hulls of the slots of a wide run"""
    def __init__(s, H, nreg, S, old): s.H, s.nreg, s.S, s.old, s.full = H, nreg, S, old, None

    def __len__(s): return s.nreg

    def __getitem__(s, r):
        if s.full is None: s.full = s.old()
        return s.full[r]

    def hd(s, r): h = s.H.get(r); return None if h is None else (h[0], h[1], s.S, h[2], h[3])


def fr(n, q):
    """n / 2^q"""
    if q <= 0 or n == 0: return Fr(n << -q if q < 0 else n)
    t = min(q, (n & -n).bit_length() - 1); return Fr._from_coprime_ints(n >> t, 1 << (q - t))


def run(T, K, env, st, n0, mode, T0, T1, old):
    """(exponents, shifts, registers of the slots, Regs, code, failing step); raises Range when the old code has to run"""
    kt = kit(K, T); pr = prog(st, n0); n = pr[0]; E = b''.join(kt.row(z) for z in env)
    V = ctypes.create_string_buffer(n * kt.sz * 16); ex, sh, reg, info = (I * (n0 + n))(), (I * n)(), (I * (n0 + n))(), (I * 2)()
    rc = L.mk_vrun2(I(mode), I(T0), I(T1), I(kt.g), I(n0), I(n), P(pr[1].ctypes.data), P(pr[2].ctypes.data), P(pr[3].ctypes.data), pr[4], pr[5], bytes(_cv), bytes(_cd), E, V, ex, sh, reg, info)
    if rc == 1: raise Range
    reg = list(reg); return list(ex), list(sh), reg, Regs(kt, V, n, env, reg, info[0], n if rc == 0 else info[1], old, n0), rc, info[1]


def same(o, r, n0):
    """old (gr or None, regof, regs, flag, first) against new (ex, sh, reg, Regs, ok, ff)"""
    g0, m0, r0, f0, h0 = o; ex, sh, reg, R, ok, ff = r
    bad = [a for a, b in (('ex', g0 is None or g0['exlist'] == ex), ('sh', g0 is None or g0['shs'] == sh), ('reg', m0 == dict(enumerate(reg))), ('flag', bool(f0) == ok), ('first', h0 is None and ff is None or h0 is not None and ff is not None and tuple(h0) == ff), ('n', len(r0) == R.nreg)) if not b]
    if not bad:
        for i in range(n0 + R.done):
            if r0[reg[i]] != R[reg[i]]: bad = ['value %d' % i]; break
    if bad: stat['differ'] += 1; print('VFAST DIFFER', n0, bad, file=sys.stderr)


def vrun(D, s, st):
    env = list(s.e14)

    def old():
        ref = {i: D.SZ.cen(D.K, z) for i, z in enumerate(env)}; D.EL.run_pt(st, ref); gr = D.GR.grade_lean(st, N0, ref, ix={i: 0 for i in range(N0)}); kins, regof = D.KC.compile_prog(gr['gsteps'], N0); rgs, f, ff = D.TW.run_kins(D.K, D.O, list(env), [tuple(x) for x in kins]); return gr, regof, rgs, f, ff
    try:
        if len(env) != N0: raise Range
        ex, sh, reg, R, rc, k = run(D.T, D.K, env, st, N0, 0, 0, 0, lambda: old()[2])
    except Range: stat['old'] += 1; return old()
    stat['run'] += 1; stat['refused'] += rc == 2; ff = None if rc == 0 else (reg[N0 + k], 'i', reg[st[k]['x']])
    if CHECK: same(old(), (ex, sh, reg, R, rc == 0, ff), N0)
    return dict(exlist=ex, shs=sh, ex=ex), dict(enumerate(reg)), R, rc == 0, ff


class WideEnv(list):
    """the wide environment, made only when the old code asks; narrow = the environment it comes from"""
    def __init__(s, f, KM, KW, env): list.__init__(s); s.f, s.a, s.narrow = f, (KM, KW, env), env

    def real(s): return s.f(*s.a)


_wide = {}; NW = [0]


def wrun(G, KW, OW, envw, steps):
    """run9 on the wide kit"""
    KM, _, env = envw.a; f = G.GR.grade_lean; mode, T0, T1 = 0, 0, 0
    if f.__name__ == 'grade': c = dict(zip(f.__code__.co_freevars, (q.cell_contents for q in f.__closure__))); mode, T0, T1 = 1, c['T0'], c['T']
    elif f is not NARROW[0]: raise Range
    if KW.S != 128 or KW.L.w != 512 or KW.L.D > 7 or KW.L.D != KM.L.D: raise Range
    kt = kit(KM, G.T); key = (tuple(map(id, env[:9])), tuple(map(id, steps)), mode, T0, T1); w = _wide.get(key)
    if w is not None and all(a is b for a, b in zip(w[0], env)): stat['wide_twice'] += 1; return w[1]
    pr = prog(steps, 9); n = pr[0]; E_ = b''.join(kt.row(z) for z in env[:9]); ex, sh, reg, info = (I * (9 + n))(), (I * n)(), (I * (9 + n))(), (I * 2)(); want = list(range(9, 9 + n)); H = ctypes.create_string_buffer(192 * n)
    rc = LW.mk_wrun(I(mode), I(T0), I(T1), I(KW.L.D), I(9), I(n), P(pr[1].ctypes.data), P(pr[2].ctypes.data), P(pr[3].ctypes.data), pr[4], pr[5], bytes(_cw), E_, ex, sh, reg, info, I(n), (I * n)(*want), H)
    if rc == 1: raise Range
    stat['wide'] += 1

    def old(): return _old9(KW, OW, envw.real(), steps)
    if rc == 2: r = None
    else:
        reg = list(reg); h = H.raw; hs = {}
        for i in range(n): o = 192 * i; hs.setdefault(reg[9 + i], tuple(_fb(h[o + 48 * j:o + 48 * j + 48], 'little', signed=True) for j in range(4)))
        r = (dict(exlist=list(ex), shs=list(sh), ex=list(ex)), dict(enumerate(reg)), WRegs(hs, info[0], KW.S, lambda: old()[2]))
    if CHECK:
        o = old(); bad = []
        if (o is None) != (r is None): bad = ['flag']
        elif o is not None:
            bad = [a for a, b in (('ex', o[0]['exlist'] == r[0]['exlist']), ('sh', o[0]['shs'] == r[0]['shs']), ('reg', o[1] == r[1])) if not b]
            if not bad:
                for i in range(9, 9 + n):
                    if _oldhd(KW, OW, o[2], o[1], i) != r[2].hd(r[1][i]): bad = ['hull %d' % i]; break
        if bad:
            stat['differ'] += 1; d = [(i, a, b) for i, (a, b) in enumerate(zip(o[0]['exlist'], r[0]['exlist'])) if a != b][:4] if o and r else None
            print('VFAST WIDE DIFFER', bad, (mode, T0, T1), d, None if not d else (steps[d[0][0] - 9] if d[0][0] > 8 else 'input'), file=sys.stderr)
    if len(_wide) > 8: _wide.clear()
    _wide[key] = (env[:9], r); return r


NARROW = [None]; _old9 = _oldhd = None


def on_kroot(G):
    """G = module kroot_gen_v3"""
    global _old9, _oldhd
    if hasattr(G, '_vfast'): return
    G._vfast = sys.modules[__name__]; NARROW[0] = G.GR.grade_lean; _old9, _oldhd = G.run9, G.hd_of; dfm = G.dfm_steps; keep = {}

    def dfm_steps(sgn):
        if sgn not in keep: keep[sgn] = dfm(sgn)
        return list(keep[sgn])

    def run9(KM, O, env, steps):
        if _todo: late(G)
        try:
            if isinstance(env, WideEnv): return wrun(G, KM, O, env, steps)
            if G.GR.grade_lean is not NARROW[0]: raise Range
            e9 = list(env[:9]); old = lambda: _old9(KM, O, env, steps)[2]; ex, sh, reg, R, rc, k = run(G.T, KM, e9, steps, 9, 0, 0, 0, old)
        except Range:
            if isinstance(env, WideEnv): stat['wide_old'] += 1; return _old9(KM, O, env.real(), steps)
            stat['old'] += 1; return _old9(KM, O, env, steps)
        stat['run9'] += 1; stat['refused'] += rc == 2; r = (dict(exlist=ex, shs=sh, ex=ex), dict(enumerate(reg)), R) if rc == 0 else None
        if CHECK:
            o = _old9(KM, O, env, steps)
            if (o is None) != (r is None): stat['differ'] += 1; print('VFAST RUN9 DIFFER flag', file=sys.stderr)
            elif o is not None: same((o[0], o[1], o[2], True, None), (ex, sh, reg, R, True, None), 9)
        return r

    def hd_of(KM, O, regs, regof, sl):
        if isinstance(regs, (Regs, WRegs)):
            h = regs.hd(regof[sl])
            if h is not None: return h
        return _oldhd(KM, O, regs, regof, sl)
    G.dfm_steps, G.run9, G.hd_of = dfm_steps, run9, hd_of


_todo = {'k1_ang_v3', 'kroot_ph_v2'}


def late(G):
    """modules that are loaded after the switch: patched at the first run that finds them"""
    for n in list(_todo):
        m = sys.modules.get(n)
        if m is None or not hasattr(m, 'run11' if n == 'k1_ang_v3' else 'env_wide'): continue
        _todo.discard(n)
        if m.G is G: (on_ang if n == 'k1_ang_v3' else on_ph)(m)


def on_ang(A):
    """A = module k1_ang_v3: run11"""
    if hasattr(A, '_vfast'): return
    A._vfast = sys.modules[__name__]; old11 = A.run11; G = A.G

    def run11(KM, O, e11, steps):
        try:
            if G.GR.grade_lean is not NARROW[0]: raise Range
            ex, sh, reg, R, rc, k = run(G.T, KM, list(e11), steps, 11, 0, 0, 0, lambda: old11(KM, O, e11, steps)[2])
        except Range: stat['old'] += 1; return old11(KM, O, e11, steps)
        stat['run11'] += 1; stat['refused'] += rc == 2; r = (dict(exlist=ex, shs=sh, ex=ex), dict(enumerate(reg)), R) if rc == 0 else None
        if CHECK:
            o = old11(KM, O, e11, steps)
            if (o is None) != (r is None): stat['differ'] += 1; print('VFAST RUN11 DIFFER flag', file=sys.stderr)
            elif o is not None: same((o[0], o[1], o[2], True, None), (ex, sh, reg, R, True, None), 11)
        return r
    A.run11 = run11


def on_ph(PH):
    """PH = module kroot_ph_v2: the wide environment stays narrow until the old code asks"""
    if hasattr(PH, '_vfast'): return
    PH._vfast = sys.modules[__name__]; old = PH.env_wide; PH.env_wide = lambda KM, KW, env: WideEnv(old, KM, KW, env)


_ca = {}; _cr = {}; _ty = {}


def on_cast(T, RT):
    """pcast of a complex number between two kits of the same width through the rows; the half boxes of an environment are kept (boxes of a tree share their way from the root)"""
    if hasattr(T, '_vfast_cast'): return
    T._vfast_cast = old = T.ccast; cres0 = RT.cres

    def ccast(Ks, Kd, x):
        if Ks.S != 64 or Kd.S != 64 or Ks.L.w != Kd.L.w: return old(Ks, Kd, x)
        k = _ca.get(id(x))
        if k is not None and k[0] is x and k[1] is Kd: return k[2]
        try: a, b = kit(Ks, T), kit(Kd, T); r = a.row(x)
        except Range: return old(Ks, Kd, x)
        o = ctypes.create_string_buffer(16 * b.sz)
        if L.mk_cast(I(a.g), I(b.g), r, o): return old(Ks, Kd, x)
        z = unrow(b, o.raw); stat['cast'] = stat.get('cast', 0) + 1
        if CHECK and z != old(Ks, Kd, x): stat['differ'] += 1; print('VFAST CAST DIFFERS', file=sys.stderr)
        if len(_ca) > 3000: _ca.clear()
        _ca[id(x)] = (x, Kd, z); return z

    def cres(K, a, hi, z):
        k = (id(z), a, bool(hi)); r = _cr.get(k)
        if r is not None and r[0] is z and r[1] is K: return r[2]
        if len(_cr) > 2500: _cr.clear()
        w = cres0(K, a, hi, z); _cr[k] = (z, K, w); return w
    T.ccast = ccast; RT.cres = cres


def unrow(b, o):
    """a row as a complex number of the twin; the row is kept with it"""
    p = []; T = b.T
    for j in (0, 1): u = ctypes.create_string_buffer(b.nb); L.mk_pack(I(b.g), I(b.w2), I(b.w3), I(b.wb), o[64 + 16 * j * b.nm:64 + 16 * (j + 1) * b.nm], u); p.append(T.PM(_fb(u.raw, 'little') - b.oin, _fb(o[32 * j:32 * j + 16], 'little'), _fb(o[32 * j + 16:32 * j + 32], 'little')))
    z = tuple(p)
    if len(_ev) > 5000: _ev.clear()
    _ev[id(z)] = (z, o, b); return z


def tay(mp, s0, z):
    """Taylor coefficients 0 .. 5 of sqrt((1 + s^2)(1 + z s^2)) / s at s0 (kept by s0): series in place of numerical differentiation"""
    k = (s0._mpf_, z._mpc_, mp.mp.prec); r = _ty.get(k)
    if r is None:
        with mp.workprec(mp.mp.prec + 40):
            a = (1 + s0 * s0, 2 * s0, mp.mpf(1)); b = (1 + z * s0 * s0, 2 * z * s0, z); p = [sum((a[i] * b[n - i] for i in range(3) if 0 <= n - i < 3), mp.mpc(0)) for n in range(6)]; q = [mp.sqrt(p[0])]
            for n in range(1, 6): q.append((p[n] - sum((q[i] * q[n - i] for i in range(1, n)), mp.mpc(0))) / (2 * q[0]))
            r = [q[0] / s0]
            for n in range(1, 6): r.append((q[n] - r[n - 1]) / s0)
        r = [+mp.mpc(v) for v in r]
        if len(_ty) > 5000: _ty.clear()
        _ty[k] = r
    if CHECK:
        o = mp.taylor(lambda s: mp.sqrt((1 + s * s) * (1 + s * s * z)) / s, s0, 5)
        if any(int(mp.nint(getattr(u, w) * SC)) != int(mp.nint(getattr(v, w) * SC)) for u, v in zip(map(mp.mpc, o), r) for w in ('real', 'imag')): stat['differ'] += 1; print('VFAST TAYLOR DIFFERS', file=sys.stderr)
    return r


def on_sz(SZ):
    """SZ = module sz_exact_v1: the registers of the leaf (program without grading)"""
    if hasattr(SZ, '_vfast'): return
    SZ._vfast = sys.modules[__name__]; src = inspect.getsource(SZ.regs); a = src.index('    kins,regof=KC.compile_prog(st,9); '); b = src.index('    if not f: return None'); ns = {}
    ta = 'mp.taylor(lambda s: mp.sqrt((1+s*s)*(1+s*s*z))/s,s0,5)'
    if src.count(ta) == 1: src = src.replace(ta, '_vfast.tay(mp,s0,z)'); a = src.index('    kins,regof=KC.compile_prog(st,9); '); b = src.index('    if not f: return None')
    exec(compile(src[:a] + '    rg,f,regof=_vfast.plain(sys.modules[__name__] if __name__ in sys.modules else None,K,O,list(e9),st)\n' + src[b:], 'sz_exact_v1.regs (vfast_v2)', 'exec'), SZ.__dict__, ns); SZ.regs = ns['regs']


def plain(SZ, K, O, e9, st):
    def old(): kins, regof = SZ.KC.compile_prog(st, 9); rg, f, ff = SZ.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins]); return rg, f, regof
    try: ex, sh, reg, R, rc, k = run(SZ.T, K, e9, st, 9, 2, 0, 0, lambda: old()[0])
    except Range: stat['old'] += 1; return old()
    stat['plain'] += 1
    if CHECK: o = old(); same((None, o[2], o[0], o[1], None), (ex, sh, reg, R, rc == 0, None), 9)
    return R, rc == 0, dict(enumerate(reg))


def on(D):
    """D = dz_tree_v26"""
    if hasattr(D, '_vfast'): return
    D._vfast = sys.modules[__name__]; src = inspect.getsource(D.Box.run); a = src.index('        ref = {'); b = src.index('        except Exception as q:')
    t = src[:a] + '        try: s.gr, s.regof, s.rgs, f, ff = _vfast.vrun(sys.modules[__name__] if __name__ != "__main__" else _vfast_D, s, st)\n' + src[b:]; D._vfast_D = D; ns = {}
    lines = t.split('\n'); ind = len(lines[0]) - len(lines[0].lstrip()); exec(compile('\n'.join(q[ind:] for q in lines), 'dz_tree_v26.run (vfast_v2)', 'exec'), D.__dict__, ns); D.Box.run = ns['run']
    W0, pol0 = D.Box.W, D.Box.pol

    def W(s, k):
        r = s.rgs
        if not isinstance(r, Regs) or k < N0 or k - N0 >= r.done: return W0(s, k)
        h = r.hull(); o = 64 * (k - N0); cr, ci, rr, ri = (_fb(h[o + 16 * j:o + 16 * j + 16], 'little', signed=True) for j in range(4)); q = 64 + s.exl[k]; return fr(cr - rr, q), fr(cr + rr, q), fr(ci - ri, q), fr(ci + ri, q)

    def pol(s, k):
        r = s.rgs
        if not isinstance(r, Regs) or k < N0 or k - N0 >= r.done: return pol0(s, k)
        r.hull(); i = k - N0; f = 2. ** (-s.exl[k]); c = r.Pd[i][0][r.k.perm] + 1j * r.Pd[i][1][r.k.perm]; return c * f, r.E[i] * f
    D.Box.W, D.Box.pol = W, pol
    on_kroot(D.KG3); on_sz(D.SZ); on_cast(D.T, D.G.RT)


def on_etail(E):
    """E = module eleaf_v9: the tails of the rows are kept (same step objects, so that a whole program is recognised)"""
    if hasattr(E, '_etail0'): return
    E._etail0 = old = E.etail; keep = {}

    def etail(j, sg, d, n, pv, c0):
        k = (j, sg, id(d), n, pv, c0); r = keep.get(k)
        if r is None or r[0] is not d:
            if len(keep) > 20000: keep.clear()
            r = keep[k] = (d, old(j, sg, d, n, pv, c0))
        return list(r[1])
    E.etail = etail
