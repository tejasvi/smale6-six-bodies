"""model_product.py: the whole-number tests of the tiles through model_product.c, the same integers as with ptm_ref_v1.py alone, much faster.

install(g, folder), g = the names of the planner, puts C functions in the place of cm_mul, eval_prog and cm_mk (ptm_ref_v1.py), tube_check_models and to_model (ptm_pp_gen_v1.py), SharpData.resid (mmd_sharpdata_v1.py), the roundings
rnd_rel and rnd_abs (gen_f3_v4probe_v1.py) and the short form of the texts, enc_comp and dec_comp (ptm_pack_v1.py). The C file is compiled once with cc or gcc into the given folder (the work folder), never into this one. Without a compiler, with TILE_C=0 in the environment, or when a trial comes out otherwise, everything stays as it is. Whatever the C functions do not take
(bounds of 2^113 or more, a condition of the format that fails, another format than three variables with 60 bits behind the point) goes the old way. Only whole numbers are computed here, no floating point."""
import ctypes, hashlib, os, random, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); SOURCE = os.path.join(HERE, 'model_product.c'); FLAGS = ['-O3', '-std=c11', '-shared', '-fPIC']
whole = int.from_bytes; TOP = 1 << 113; WHAT = {'add': 0, 'sub': 1, 'neg': 2, 'smul': 3, 'mul': 4, 'rcp': 5, 'norm': 6}


class No(Exception): 'the C functions do not take this; the old way'


def compiled(folder):
    """the path of the compiled functions in the folder, or None. Several processes may come at once: each compiles under a name of its own and moves the finished file into place in one step"""
    cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc'); src = open(SOURCE, 'rb').read(); so = os.path.join(folder, 'model_product_%s.so' % hashlib.sha256(src + ' '.join(FLAGS).encode()).hexdigest()[:16])
    if os.path.exists(so): return so
    if not cc: return None
    try:
        os.makedirs(folder, exist_ok=True); h, t = tempfile.mkstemp(suffix='.so', dir=folder); os.close(h)
        if subprocess.run(cc.split() + FLAGS + ['-o', t, SOURCE, '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode: os.unlink(t); return None
        os.replace(t, so); return so
    except OSError: return None


class Format:
    """one format (degree d, s bits a place): the tables of the C functions, the places for results, and work spaces that are used again"""
    def __init__(self, lib, ly):
        self.lib, self.y = lib, lib.mp_new(ly.d, ly.s // 8); self.n = lib.mp_bytes(self.y); self.re, self.im, self.Le, self.hi = bytearray(self.n), bytearray(self.n), bytearray(32), bytearray(16); self.spare = {}
        self.to = [ctypes.addressof((ctypes.c_char * len(b)).from_buffer(b)) for b in (self.re, self.im, self.Le, self.hi)]

    def space(self, cap):
        cap = 32 * (cap // 32 + 1); L = self.spare.setdefault(cap, []); return Space(self, cap, L.pop() if L else self.lib.ws_new(self.y, cap))

    def long(self, x):
        try: return int(x).to_bytes(self.n, 'little', signed=True)
        except OverflowError: raise No


class Space:
    """a work space: numbered models"""
    def __init__(self, f, cap, w):
        if not w: raise No
        self.f, self.cap, self.w, self.lib = f, cap, w, f.lib

    def __del__(self): self.f.spare[self.cap].append(self.w)

    def load(self, k, m):
        if m[2] >= TOP or m[3] >= TOP or self.lib.ws_load(self.w, k, self.f.long(m[0]), self.f.long(m[1]), int(m[2]).to_bytes(16, 'little') + int(m[3]).to_bytes(16, 'little')): raise No

    def load_sum(self, k, re, im):
        if self.lib.ws_load(self.w, k, self.f.long(re), self.f.long(im), None): raise No

    def load_from(self, k, f, re, im):
        if self.lib.ws_load_from(self.w, k, f.y, f.long(re), f.long(im)): raise No

    def radius(self, k, e):
        if not 0 <= e < TOP or self.lib.ws_radius(self.w, k, int(e).to_bytes(16, 'little')): raise No

    def const(self, k, a, b):
        if abs(a) >= TOP or abs(b) >= TOP or self.lib.ws_const(self.w, k, int(a).to_bytes(16, 'little', signed=True), int(b).to_bytes(16, 'little', signed=True)): raise No

    def run(self, p):
        for k, t in p.consts:
            if t[0] == 'bv': self.lib.ws_variable(self.w, k, t[1])
            else: self.const(k, t[1], t[2])
        if self.lib.ws_run(self.w, p.steps, p.n): raise No

    def get(self, k):
        f = self.f; self.lib.ws_get(self.w, k, *f.to[:3]); return whole(f.re, 'little', signed=True), whole(f.im, 'little', signed=True), whole(f.Le[:16], 'little'), whole(f.Le[16:], 'little')

    def dot(self, a, b, one, sign):
        n = len(a); A = ctypes.c_int * n
        if self.lib.ws_dot(self.w, A(*a), A(*b), n, one, sign, self.f.to[3]): raise No
        return whole(self.f.hi, 'little')


class Program:
    """a program of eval_prog for given numbers of inputs: first the inputs (functions, parameters, starts), then the constants, then one place for every step; at[i] = the place of node i"""
    def __init__(self, prog, nf, np, ns):
        base = nf + np + ns; self.consts, S, self.at, self.given = [], [], [], {}; nc = sum(t[0] in ('bv', 'cst') for t in prog); k = base + nc
        for i, t in enumerate(prog):
            o = t[0]
            if o == 'fv' or o == 'pv': j = t[1] + (0 if o == 'fv' else nf); self.at.append(j); self.given[i] = j; ok = 0 <= t[1] < (nf if o == 'fv' else np)
            elif o in ('bv', 'cst'): j = base + len(self.consts); self.consts.append((j, t)); self.at.append(j); ok = True
            else:
                x = lambda r: self.at[i - r]; ok = o in WHAT
                if o in ('add', 'sub', 'mul'): S += [WHAT[o], k, x(t[1]), x(t[2])]
                elif o in ('neg', 'norm'): S += [WHAT[o], k, x(t[1]), 0]
                elif o == 'smul': S += [3, k, t[1], x(t[2])]; ok = abs(t[1]) < 1 << 62
                elif o == 'rcp': S += [5, k, x(t[1]), nf + np + t[2]]; ok = 0 <= t[2] < ns
                self.at.append(k); k += 1
            if not ok: raise No
        self.places, self.n, self.steps, self.last = k, len(S) // 4, (ctypes.c_int64 * len(S))(*S), len(prog) - 1


class Nodes:
    """the results of a program in the order of eval_prog (the last step first); a result is packed into long integers when it is asked for"""
    def __init__(self, sp, p, given): self.sp, self.p, self.given, self.have = sp, p, given, {}
    def __len__(self): return self.p.last + 1

    def __getitem__(self, j):
        i = self.p.last - j if j >= 0 else -1 - j
        if not 0 <= i <= self.p.last: raise IndexError(j)
        if i in self.p.given: return self.given[self.p.given[i]]
        if i not in self.have: self.have[i] = self.sp.get(self.p.at[i])
        return self.have[i]


def functions(R, so):
    lib = ctypes.CDLL(so); P, I, B = ctypes.c_void_p, ctypes.c_int, ctypes.c_char_p; lib.mp_new.restype = lib.ws_new.restype = P
    for f, t in (('mp_bytes', [P]), ('ws_new', [P, I]), ('ws_load', [P, I, B, B, B]), ('ws_load_from', [P, I, P, B, B]), ('ws_const', [P, I, B, B]), ('ws_variable', [P, I, I]), ('ws_radius', [P, I, B]), ('ws_get', [P, I, P, P, P]), ('ws_run', [P, P, I]), ('ws_dot', [P, P, P, I, I, I, P]), ('pl_size', [P, B, B, P]), ('pl_round', [P, B, I, I, P]), ('pl_multiple', [I, B, I, I, P]), ('pl_short', [P, B, P, I]), ('pl_long', [P, B, I, P]), ('pl_floats', [P, P, P, I, P, P, P])): getattr(lib, f).argtypes = t
    formats, programs = {}, {}; old_mul, old_eval = R.cm_mul, R.eval_prog; one = Program([('fv', 0), ('fv', 1), ('mul', 2, 1)], 2, 0, 0)

    def form(ly):
        f = formats.get(ly)
        if f is None: f = formats[ly] = Format(lib, ly) if ly.n == 3 and ly.SC == 60 and ly.s % 8 == 0 and 160 <= ly.s <= 256 and 1 <= ly.d <= 16 else False
        if not f: raise No
        return f

    def program(prog, nf, np, ns):
        k = (id(prog), len(prog), nf, np, ns); p = programs.get(k)
        if p is None:
            if len(programs) > 400: programs.clear()
            try: q = Program(prog, nf, np, ns)
            except No: q = None
            p = programs[k] = (prog, q)                      # the program itself is kept, so its number stays its own
        if p[1] is None: raise No
        return p[1]

    def cm_mul(ly, a, b):
        try: sp = form(ly).space(3); sp.load(0, a); sp.load(1, b); sp.run(one); return sp.get(2), True
        except No: return old_mul(ly, a, b)

    def eval_prog(ly, prog, fins, pins, seeds):
        try:
            given = [*fins, *pins, *seeds]; p = program(prog, len(fins), len(pins), len(seeds)); sp = form(ly).space(p.places)
            for k, m in enumerate(given): sp.load(k, m)
            sp.run(p); return Nodes(sp, p, given), True
        except No: return old_eval(ly, prog, fins, pins, seeds)
    return lib, form, program, cm_mul, eval_prog


def tests(R, form, program, PG, SHARP):
    """tube_check_models and SharpData.resid without packing in between"""
    old_check = PG.tube_check_models if PG else None; old_resid = SHARP.resid if SHARP else None; last = [None, None]

    def ready(ly, sysm, cen, Y, pins):
        """centre, parameters, matrix and the values of the functions at the centre: they do not depend on the radii, so they are kept for the next radii of the same tube"""
        n = sysm.n; F, J = program(sysm.Fprog, n, len(pins), 0), program(sysm.Jprog, n, len(pins), 0); key = (id(ly), id(sysm), *map(id, [v for p in cen for v in p[:2]]), *map(id, [m for row in Y for m in row]), *map(id, pins))
        if last[0] == key: return last[1]
        f = form(ly); top = max(F.places, J.places); sp = f.space(top + n * n)
        for k, p in enumerate(cen): sp.load_sum(k, p[0], p[1])
        for k, m in enumerate(pins): sp.load(n + k, m)
        y = [[top + n * i + j for j in range(n)] for i in range(n)]; [sp.load(y[i][j], Y[i][j]) for i in range(n) for j in range(n)]
        sp.run(F); rho = [sp.dot(y[i], [F.at[k] for k in sysm.Fo], 0, 1) for i in range(n)]
        last[:] = [key, (sp, J, y, rho, (ly, sysm, [tuple(p) for p in cen], [list(r) for r in Y], list(pins)))]; return last[1]

    def tube_check_models(ly, sysm, cenD, Ymods, pins, rad):
        try:
            n = sysm.n; sp, J, y, rho, _ = ready(ly, sysm, cenD, Ymods, pins)
            for k in range(n): sp.radius(k, rad[k])
            sp.run(J); Bm = [[sp.dot(y[i], [J.at[sysm.Jo[k][j]] for k in range(n)], int(i == j), -1) for j in range(n)] for i in range(n)]
            return all(rho[i] * ly.ONE + sum(Bm[i][j] * rad[j] for j in range(n)) < rad[i] * ly.ONE for i in range(n)), list(rho), Bm
        except No: last[:] = [None, None]; return old_check(ly, sysm, cenD, Ymods, pins, rad)

    def resid(self, l6, sysm, cen, Yr, h):
        try:
            lh, pins = h['ly'], h['PINSH']; n = sysm.n; F = program(sysm.Fprog, n, len(pins), 0); f, small = form(lh), form(l6); sp = f.space(F.places + n)
            for k, p in enumerate(cen): sp.load_from(k, small, p[0], p[1])
            for k, m in enumerate(pins): sp.load(n + k, m)
            sp.run(F); out = []
            for row in Yr:
                for j, m in enumerate(row): sp.load_from(F.places + j, small, m[0], m[1])
                v = sp.dot([F.places + j for j in range(len(row))], [F.at[k] for k in sysm.Fo], 0, 1); out.append(v + v // 100 + 16)
            return out
        except No: return old_resid(self, l6, sysm, cen, Yr, h)
    return tube_check_models, resid


def conversions(R, lib, form, PG, V4, PK):
    """from floats to long integers, their size, their roundings and the short form of the texts: {(module, name): function}"""
    old = {(m, n): getattr(m, n) for m, n in ((R, 'cm_mk'), (PG, 'to_model'), (V4, 'rnd_rel'), (V4, 'rnd_abs'), (PK, 'enc_comp'), (PK, 'dec_comp')) if m and hasattr(m, n)}
    size = bytearray(16); sp = ctypes.addressof((ctypes.c_char * 16).from_buffer(size)); room = bytearray(1 << 15); rp = ctypes.addressof((ctypes.c_char * len(room)).from_buffer(room)); plans, orders, degrees = {}, {}, {}

    def cm_mk(ly, re, im):
        try:
            f = form(ly)
            if lib.pl_size(f.y, f.long(re), f.long(im), sp): raise No
            return (re, im, whole(size, 'little'), 0), True
        except No: return old[R, 'cm_mk'](ly, re, im)

    def to_model(ly, co):
        try:
            import numpy as np
            f = form(ly); k = tuple(co); q = plans.get((ly, k))
            if q is None:
                at = {ly.idx(a): i for i, a in enumerate(sorted(ly.K, key=ly.idx))}; q = plans[ly, k] = (ctypes.c_int * len(k))(*[at[ly.idx(a)] for a in k]) if k and set(k) <= set(ly.K) else False
            v = np.array(list(co.values()), dtype=np.complex128) if q else None
            if v is None or v.shape != (len(k),) or lib.pl_floats(f.y, v.ctypes.data, q, len(k), f.to[0], f.to[1], sp): raise No
            a, b = whole(f.re, 'little', signed=True), whole(f.im, 'little', signed=True); return (a, b, whole(size, 'little'), 0), (a, b)
        except (No, TypeError): return old[PG, 'to_model'](ly, co)

    def rnd_rel(P, SL, DEG, T, K):
        try:
            if not P: return 0
            k = (len(DEG), SL); f = degrees.get(k)
            if f is None:
                d = next((d for d in range(1, 17) if (d + 1) * (d + 2) * (d + 3) == 6 * len(DEG)), 0); f = degrees[k] = (Format(lib, type('Places', (), dict(d=d, s=SL))), d * (2 * d + 1) ** 2) if d and SL % 8 == 0 and 160 <= SL <= 192 else (None, -1)
            if f[0] is None or max(DEG) != f[1] or lib.pl_round(f[0].y, f[0].long(P), min(T, 99), K or 0, f[0].to[0]): raise No
            return whole(f[0].re, 'little', signed=True)
        except No: return old[V4, 'rnd_rel'](P, SL, DEG, T, K)

    def rnd_abs(P, SL, E):
        if not E or not P: return P
        w = SL // 8; n = abs(P).bit_length() // SL + 2; m = w * n + 1
        if SL % 8 or m > len(room) or lib.pl_multiple(w, P.to_bytes(m, 'little', signed=True), n, E, rp): return old[V4, 'rnd_abs'](P, SL, E)
        return whole(room[:m], 'little', signed=True)

    def known(ly, POS):
        k = (ly, id(POS)); q = orders.get(k)
        if q is None: q = orders[k] = (POS, list(POS) == [ly.idx(a) for a in sorted(ly.K, key=lambda a: (sum(a), ly.idx(a)))])
        if not q[1]: raise No
        return form(ly)

    def enc_comp(ly, POS, CUM, P):
        try:
            f = known(ly, POS); n = lib.pl_short(f.y, f.long(P), rp, len(room))
            if n < 0: raise No
            return whole(room[:n], 'little')
        except No: return old[PK, 'enc_comp'](ly, POS, CUM, P)

    def dec_comp(ly, POS, x):
        try:
            if not x: return 0
            f = known(ly, POS); n = 26 + (x >> 16 & 1023) * (x >> 8 & 255); b = x.to_bytes((max(n, x.bit_length()) + 14) // 8, 'little')      # zeros at the end of the last numbers are not in x
            if lib.pl_long(f.y, b, len(b), f.to[0]): raise No
            return whole(f.re, 'little', signed=True)
        except No: return old[PK, 'dec_comp'](ly, POS, x)
    new = dict(cm_mk=cm_mk, to_model=to_model, rnd_rel=rnd_rel, rnd_abs=rnd_abs, enc_comp=enc_comp, dec_comp=dec_comp); return {k: new[k[1]] for k in old}, old


def right(R, cm_mul, eval_prog, new, old):
    """some products and a small program in the format that every tile uses, against the functions of ptm_ref_v1.py"""
    r = random.Random(1); ly = R.Lay(3, 6, 60, 184); prog = [('fv', 0), ('fv', 1), ('pv', 0), ('mul', 3, 2), ('cst', 3 << 60, -5), ('sub', 2, 1), ('smul', -7, 1), ('mul', 1, 5), ('add', 1, 6), ('norm', 1), ('bv', 2), ('mul', 1, 2)]
    def m(top, part): return R.cm_adde(R.cm_mk(ly, *[ly.pack({a: r.randrange(-2 ** top, 2 ** top) for a in ly.K if r.random() < part}) for _ in (0, 1)])[0], r.randrange(2 ** 40))
    T = [(m(60, 1), m(56, 1)), (m(75, .2), m(62, 1)), (R.cm_cst(ly, -3 << 60, 5), m(60, .5))]
    if any(cm_mul(ly, x, y) != R.cm_mul(ly, x, y) for x, y in T): return False
    for x, y in T:
        a, b = R.eval_prog(ly, prog, [x, y], [T[0][1]], []), eval_prog(ly, prog, [x, y], [T[0][1]], [])
        if a[1] != b[1] or [tuple(v) for v in a[0]] != [tuple(b[0][i]) for i in range(len(b[0]))]: return False
    DEG = {ly.idx(a): sum(a) for a in ly.K}; X = [v for t in T for m_ in t for v in m_[:2]]; PK = next((m_ for m_, n in old if n == 'enc_comp'), None); POS, CUM = PK.mono_order(ly) if PK else (0, 0)
    for (m_, n), f in new.items():
        for i, x in enumerate(X):
            A = {'cm_mk': [(ly, x, X[i - 1])], 'rnd_rel': [(x, 184, DEG, 4, 14), (x, 184, DEG, 2, 0)], 'rnd_abs': [(x, 184, 24), (x, 184, 1)], 'enc_comp': [(ly, POS, CUM, x)], 'dec_comp': [(ly, POS, old[PK, 'enc_comp'](ly, POS, CUM, x))] if PK else [], 'to_model': [(ly, {a: complex(r.uniform(-9, 9), r.uniform(-1, 1) * 2 ** -r.randrange(60)) for a in ly.K if r.random() < .8})]}[n]
            if any(f(*a) != old[m_, n](*a) for a in A): return False
    return True


def install(g, folder):
    R = g['R']
    if os.environ.get('TILE_C') == '0' or getattr(R, 'in_c', None): return False
    so = compiled(folder)
    if not so: return False
    PG, SD, V4, PK = [sys.modules.get(k) for k in ('ptm_pp_gen_v1', 'mmd_sharpdata_v1', 'gen_f3_v4probe_v1', 'ptm_pack_v1')]
    try: lib, form, program, cm_mul, eval_prog = functions(R, so); new, old = conversions(R, lib, form, PG, V4, PK)
    except (OSError, AttributeError): return False
    if not right(R, cm_mul, eval_prog, new, old): return False
    check, resid = tests(R, form, program, PG, getattr(SD, 'SharpData', None))
    if PG: PG.tube_check_models = check
    if SD: SD.SharpData.resid = resid
    for (m, n), f in new.items(): setattr(m, n, f)
    R.cm_mul, R.eval_prog, R.in_c = cm_mul, eval_prog, True; return True
