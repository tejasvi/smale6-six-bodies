#!/usr/bin/env python3
"""The same exact tests through the helper ptmc1_cfast_v2.c, the same integers, faster."""
import ctypes, os
import numpy as np
HERE = os.environ.get("TUBE_HELPERS") or os.path.dirname(os.path.abspath(__file__))
_L = ctypes.CDLL(os.path.join(HERE, "libptmc1cf_v2.so")); _P, _I = ctypes.c_void_p, ctypes.c_int
_L.cf_eval2.argtypes = [_I, _I, _P, _P, _I, _I] + [_P] * 13; _L.cf_eval2.restype = _I
_L.cf_rows.argtypes = [_I, _I, _P, _P, _I, _I, _P, _P, _P, _P]; _L.cf_rows.restype = _I
_L.cf_unpack.argtypes = [ctypes.c_char_p, _I, _I, _P, _P, _I]; _L.cf_unpack.restype = _I
_L.cf_pack.argtypes = [_P, _I, _I, _P, _P]; _L.cf_pack.restype = None
B = RB = None
ORIG = {}; STAT = dict(tube_fast=0, tube_state=0, tube_fallback=0, outs_fast=0, outs_fallback=0); CHECK = False
class Fallback(Exception): pass
class _T: pass
def _tab(ly):
    t = ly.__dict__.get("_cf")
    if t is None:
        t = _T(); t.ok = ly.s % 8 == 0 and 128 <= ly.s <= 192 and 32 < ly.SC < 64 and len(ly.kept) <= 512
        if t.ok:
            k = list(ly.kept); sl = sorted({a + b for a in k for b in k}); t.ok = len(sl) <= 4096 and k[0] == 0 and sl[0] == 0
            if t.ok:
                pos = {s: i for i, s in enumerate(sl)}; kp = {s: i for i, s in enumerate(k)}; t.NK, t.NP = len(k), len(sl)
                t.pidx = np.array([[pos[a + b] for b in k] for a in k], dtype=np.int16); t.keep = np.array([kp.get(s, -1) for s in sl], dtype=np.int16)
                t.ns, t.fb = ly.NKpos, ly.s // 8; t.map = np.array([kp.get(j, -1) for j in range(t.ns)], dtype=np.int16); t.kp = kp; t.nb = t.ns * t.fb
        ly.__dict__["_cf"] = t
    if not t.ok: raise Fallback("layout")
    return t
def _unpack(ly, t, x, out):
    """coefficients of the packed Int x into out (NK, 2) int64"""
    if x == 0: out[...] = 0; return
    q = x + ly.BIASKF
    if q < 0 or q.bit_length() > 8 * t.nb: raise Fallback("range")
    if _L.cf_unpack(q.to_bytes(t.nb, "little"), t.ns, t.fb, t.map.ctypes.data, out.ctypes.data, t.NK): raise Fallback("slot")
def _pack(ly, t, a):
    b = ctypes.create_string_buffer(t.nb); _L.cf_pack(a.ctypes.data, t.ns, t.fb, t.map.ctypes.data, ctypes.addressof(b)); return int.from_bytes(b.raw, "little") - ly.BIASKF
def _polys(ly, t, ms):
    o = np.zeros((len(ms) + 1, 2, t.NK, 2), dtype=np.int64)                 # one extra zero polynomial at the end
    for i, m in enumerate(ms): _unpack(ly, t, m[0], o[i, 0]); _unpack(ly, t, m[1], o[i, 1])
    return o
OPS = dict(add=4, sub=5, neg=6, mul=7, smul=8, rcp=9, norm=10)
_PROG = {}
def _compile(ly, t, prog, nf, np_, ns, need):
    key = (id(prog), nf, np_, ns, id(ly), need); c = _PROG.get(key)
    if c is not None and c.prog is prog and c.ly is ly and c.n == len(prog): return c
    c = _T(); c.prog, c.ly, c.n = prog, ly, len(prog); n = c.n; op = np.zeros(n, np.int32); xa = np.full(n, -1, np.int32); ya = np.full(n, -1, np.int32); ca = [0] * n; cb = [0] * n; sc = []
    def rel(i, x): return i - (x if x >= 1 else 1)                          # evalP's getB; negative = ZERO
    for i, nd in enumerate(prog):
        k = nd[0]
        if k == "bv": op[i] = 3; xa[i] = t.kp[ly.VSH[nd[1]] // ly.s if nd[1] < len(ly.VSH) else 0]; sc.append((0, ly.ONE, 0))
        elif k == "fv" and nd[1] < nf: op[i] = 1; xa[i] = 0; ya[i] = nd[1]; sc.append((1, nd[1], 0))
        elif k == "pv" and nd[1] < np_: op[i] = 1; xa[i] = 1; ya[i] = nd[1]; sc.append((2, nd[1], 0))
        elif k in ("fv", "pv"): op[i] = 0; sc.append((0, 0, 0))
        elif k == "cst": op[i] = 2; ca[i], cb[i] = nd[1], nd[2]; sc.append((0, abs(nd[1]) + abs(nd[2]), 0))
        elif k in ("add", "sub", "mul"): op[i] = OPS[k]; xa[i], ya[i] = max(-1, rel(i, nd[1])), max(-1, rel(i, nd[2])); sc.append((4 if k == "mul" else 3, int(xa[i]), int(ya[i])))
        elif k in ("neg", "norm"): op[i] = OPS[k]; xa[i] = max(-1, rel(i, nd[1])); sc.append((5 if k == "neg" else 6, int(xa[i]), 0))
        elif k == "smul": op[i] = 8; ca[i] = nd[1]; xa[i] = max(-1, rel(i, nd[2])); sc.append((7, int(xa[i]), abs(nd[1])))
        elif k == "rcp": op[i] = 9; xa[i] = max(-1, rel(i, nd[1])); ya[i] = nd[2] if nd[2] < ns else ns; sc.append((8, int(xa[i]), int(ya[i])))
        else: raise Fallback("node")
    for v in ca + cb:
        if abs(v) >= 1 << 100: raise Fallback("constant")
    f = lambda L: np.frombuffer(b"".join(int(v).to_bytes(16, "little", signed=True) for v in L), dtype=np.int64).copy()
    # slots: node i gets a free slot; an operand's slot is free again after its last use; the nodes in need keep theirs
    last = list(range(n))
    for i in range(n):
        if op[i] >= 4 and xa[i] >= 0: last[xa[i]] = i
        if 4 <= op[i] <= 7 and op[i] != 6 and ya[i] >= 0: last[ya[i]] = i
    keep = set(need); slot = [0] * n; free = []; ns_ = 0; dead = {}
    for i in range(n):
        if i not in keep: dead.setdefault(last[i], []).append(i)
    xs, ys = xa.copy(), ya.copy()
    for i in range(n):
        if op[i] >= 4 and xa[i] >= 0: xs[i] = slot[xa[i]]
        if 4 <= op[i] <= 7 and op[i] != 6 and ya[i] >= 0: ys[i] = slot[ya[i]]
        gone = dead.get(i, ()); own = i in gone
        for j in gone:
            if j != i: free.append(slot[j])
        if free: slot[i] = free.pop()
        else: slot[i] = ns_; ns_ += 1
        if own: free.append(slot[i])                                        # a result nobody reads
    c.op, c.xa, c.ya, c.ca, c.cb, c.sc, c.sl, c.nsl, c.slot = op, xs, ys, f(ca), f(cb), sc, np.array(slot, dtype=np.int32), max(1, ns_), slot
    if len(_PROG) > 200: _PROG.clear()
    _PROG[key] = c
    return c
def _big(a): return int.from_bytes(a.tobytes(), "little")
class _Ev:
    """polynomials of all nodes of a program, plus the digit sums of its products; scal() gives the bounds for given input bounds"""
    def __init__(s, ly, t, prog, F, nf, P, np_, S, ns, need):
        c = _compile(ly, t, prog, nf, np_, ns, tuple(sorted(set(need)))); n = c.n; s.c, s.ly = c, ly; s.out = np.empty((c.nsl, 2, t.NK, 2), dtype=np.int64); K, D, N = (np.empty((n, 4), dtype=np.uint64) for _ in range(3)); d = lambda a: a.ctypes.data
        if _L.cf_eval2(t.NK, t.NP, d(t.pidx), d(t.keep), ly.SC, n, d(c.op), d(c.xa), d(c.ya), d(c.sl), d(c.ca), d(c.cb), d(F), d(P), d(S), d(s.out), d(K), d(D), d(N)): raise Fallback("coefficient")
        s.K = [_big(K[i]) if c.op[i] in (7, 9) else 0 for i in range(n)]; s.D = [_big(D[i]) if c.op[i] in (7, 9) else 0 for i in range(n)]; s.N = [_big(N[i]) if c.op[i] in (9, 10) else 0 for i in range(n)]
    def scal(s, fb, pb, sb):
        """fb, pb, sb: lists of (L, e) of the inputs; returns the list of (L, e) of the nodes; Fallback when a product guard fails"""
        ly = s.ly; SC, ONE, HALF, nk2, r = ly.SC, ly.ONE, ly.HALF, 2 * ly.NK, []; cd, nsub, ndiv = B.cdivN, B.nsub, B.ndiv; Z = (0, 0)
        for i, (k, x, y) in enumerate(s.c.sc):
            if k == 0: r.append((x, 0))
            elif k == 1: r.append(fb[x])
            elif k == 2: r.append(pb[x])
            elif k == 3: a = r[x] if x >= 0 else Z; b = r[y] if y >= 0 else Z; r.append((a[0] + b[0], a[1] + b[1]))
            elif k == 5: r.append(r[x] if x >= 0 else Z)
            elif k == 7: a = r[x] if x >= 0 else Z; r.append((y * a[0], y * a[1]))
            elif k == 6:
                a = r[x] if x >= 0 else Z
                if not a[0] < HALF: raise Fallback("guard")
                r.append((s.N[i], a[1]))
            else:
                a = r[x] if x >= 0 else Z; b = (r[y] if y >= 0 else Z) if k == 4 else (sb[y] if y < len(sb) else Z)
                if not (a[0] + 1) * (b[0] + 1) < HALF: raise Fallback("guard")
                L = cd(s.K[i], SC) + nk2; e = cd(s.D[i] + a[1] * (b[0] + b[1]) + b[1] * a[0], SC) + nk2
                if k == 4: r.append((L, e))
                else:
                    sig = s.N[i] + e; den = nsub(ONE, sig)
                    if not (ONE + L < HALF and sig < ONE and b[1] == 0): raise Fallback("guard")
                    r.append((b[0], ndiv(nsub(b[0] * sig + den, 1), den)))
        return r
def _be(ms): return [(m[2], m[3]) for m in ms]
_TUBES = []; _OUTS = []
def _tube_state(ly, Fp, Fo, Jp, Jo, cenD, YD, pins, seedD):
    for q in _TUBES:
        if q.ly is ly and q.Fp is Fp and q.Jp is Jp and q.Fo is Fo and q.Jo is Jo and q.cenD == list(cenD) and q.YD == [list(r) for r in YD] and q.pins == list(pins) and q.seedD == list(seedD): return q
    t = _tab(ly); q = _T(); q.ly, q.Fp, q.Jp, q.Fo, q.Jo, q.cenD, q.YD, q.pins, q.seedD = ly, Fp, Jp, Fo, Jo, list(cenD), [list(r) for r in YD], list(pins), list(seedD); n = len(cenD)
    if not (0 < n <= 16 and len(Fo) == n and len(Jo) == n and len(YD) == n and all(len(r) == n for r in Jo) and all(len(r) == n for r in YD)): raise Fallback("shape")
    q.cen, q.gc = B.mkAll(ly, cenD); q.seeds, q.gs = B.mkAll(ly, seedD); q.Y = [B.mkAll(ly, r) for r in YD]
    if not (q.gc and q.gs and all(r[1] for r in q.Y)): raise Fallback("guard")
    C, P, S = _polys(ly, t, q.cen), _polys(ly, t, pins), _polys(ly, t, q.seeds)
    nf, nj = len(Fp), len(Jp); fi = [min(k, nf - 1) for k in Fo]; q.ji = [[min(k, nj - 1) for k in r] for r in Jo]; q.pb, q.sb = _be(pins), _be(q.seeds)
    ef = _Ev(ly, t, Fp, C, n, P, len(pins), S, len(q.seeds), fi); q.ej = _Ev(ly, t, Jp, C, n, P, len(pins), S, len(q.seeds), [k for r in q.ji for k in r]); rf = ef.scal(_be(q.cen), q.pb, q.sb); q.Fb = [rf[k] for k in fi]
    YA = np.concatenate([_polys(ly, t, r[0])[:n] for r in q.Y]); FA = np.ascontiguousarray(ef.out[[ef.c.slot[k] for k in fi]]); JA = np.ascontiguousarray(q.ej.out[[q.ej.c.slot[k] for r in q.ji for k in r]]); q.ej.out = None; ef.out = None; R = np.empty((n, n + 1, 4), dtype=np.uint64)
    if _L.cf_rows(t.NK, t.NP, t.pidx.ctypes.data, t.keep.ctypes.data, ly.SC, n, YA.ctypes.data, FA.ctypes.data, JA.ctypes.data, R.ctypes.data): raise Fallback("coefficient")
    q.R = [[_big(R[i, j]) for j in range(n + 1)] for i in range(n)]; q.Yb = [_be(r[0]) for r in q.Y]; STAT["tube_state"] += 1
    _TUBES.insert(0, q); del _TUBES[2:]
    return q
def _tube_fast(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag):
    n = len(cenD)
    if len(rad) != n or not all(0 < r for r in rad): raise Fallback("shape")
    q = _tube_state(ly, Fp, Fo, Jp, Jo, cenD, YD, pins, seedD); rj = q.ej.scal([(m[2], m[3] + r) for m, r in zip(q.cen, rad)], q.pb, q.sb); o2 = ly.ONE * ly.ONE; SC, ONE, HALF, cd = ly.SC, ly.ONE, ly.HALF, B.cdivN; ok = True; rows = []
    for i in range(n):
        Y = q.Yb[i]; x2 = sum(p[0] * f[0] for p, f in zip(Y, q.Fb)); x3 = sum(p[1] * (f[0] + f[1]) + f[1] * p[0] for p, f in zip(Y, q.Fb))
        if not x2 < HALF: raise Fallback("guard")
        rh = cd(q.R[i][0] + x3, SC); bs = 0
        for j in range(n):
            col = [rj[q.ji[k][j]] for k in range(n)]; x2 = (o2 if i == j else 0) + sum(p[0] * f[0] for p, f in zip(Y, col)); x3 = sum(p[1] * (f[0] + f[1]) + f[1] * p[0] for p, f in zip(Y, col))
            if not x2 < HALF: raise Fallback("guard")
            bs += cd(q.R[i][j + 1] + x3, SC) * rad[j]
        rows.append(("rowF", i, rh, bs, rad[i] * ONE, True, True)); ok = ok and rh * ONE + bs < rad[i] * ONE
    if diag is not None: diag.extend(rows)
    return ok
def tubeCheckF(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    d = None if diag is None else []
    try: r = _tube_fast(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, d); STAT["tube_fast"] += 1
    except Fallback as e: STAT["tube_fallback"] += 1; STAT["last"] = str(e); return ORIG["tubeCheckF"](ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag)
    if CHECK:
        d2 = None if diag is None else []; r2 = ORIG["tubeCheckF"](ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, d2); assert r == r2 and d == d2, "tubeCheckF differs"
    if diag is not None: diag.extend(d)
    return r
def _outs_fast(ly, Pg, O, cenD, rad, ps, seedD):
    n = len(cenD)
    if len(rad) != n or not len(Pg): raise Fallback("shape")
    for q in _OUTS:
        if q.ly is ly and q.Pg is Pg and q.O is O and q.cenD == list(cenD) and q.ps == list(ps) and q.seedD == list(seedD): break
    else:
        t = _tab(ly); q = _T(); q.ly, q.Pg, q.O, q.cenD, q.ps, q.seedD = ly, Pg, O, list(cenD), list(ps), list(seedD); q.cen, q.gc = B.mkAll(ly, cenD); q.seeds, q.gs = B.mkAll(ly, seedD)
        if not (q.gc and q.gs): raise Fallback("guard")
        q.ix = [min(k, len(Pg) - 1) for k in O]; q.ev = _Ev(ly, t, Pg, _polys(ly, t, q.cen), n, _polys(ly, t, ps), len(ps), _polys(ly, t, q.seeds), len(q.seeds), q.ix); q.pb, q.sb = _be(ps), _be(q.seeds)
        q.pk = [(_pack(ly, t, q.ev.out[q.ev.c.slot[k], 0]), _pack(ly, t, q.ev.out[q.ev.c.slot[k], 1])) for k in q.ix]; q.ev.out = None; _OUTS.insert(0, q); del _OUTS[3:]
    r = q.ev.scal([(m[2], m[3] + x) for m, x in zip(q.cen, rad)], q.pb, q.sb)
    return [(p[0], p[1], r[k][0], r[k][1]) for p, k in zip(q.pk, q.ix)], True
def tubeOuts(ly, Pg, O, cenD, rad, ps, seedD):
    try: r = _outs_fast(ly, Pg, O, cenD, rad, ps, seedD); STAT["outs_fast"] += 1
    except Fallback as e: STAT["outs_fallback"] += 1; STAT["last"] = str(e); return ORIG["tubeOuts"](ly, Pg, O, cenD, rad, ps, seedD)
    if CHECK: r2 = ORIG["tubeOuts"](ly, Pg, O, cenD, rad, ps, seedD); assert [tuple(x) for x in r2[0]] == r[0] and bool(r2[1]) == r[1], "tubeOuts differs"
    return r
def digits_of(ly, x):
    """ptmc1_rb_v2.digits_of (balanced base-2^s digits, nonzero only): one addition and one pass over the bytes"""
    if x == 0: return {}
    s = ly.s; half = 1 << (s - 1); mask = (1 << s) - 1; nd = x.bit_length() // s + 3; H, n = half, 1
    while n < nd: m = min(n, nd - n); H |= (H & ((1 << (s * m)) - 1)) << (s * n); n += m
    y = x + H
    if y < 0 or y >> (s * nd): return ORIG["digits_of"](ly, x)
    bs = y.to_bytes((s * nd + 7) // 8 + 1, "little"); out = {}
    for j in range(nd):
        a = s * j; d = ((int.from_bytes(bs[a >> 3:(a + s + 7) >> 3], "little") >> (a & 7)) & mask) - half
        if d: out[j] = d
    return out
def install(b, rb, rb2=None):
    global B, RB
    B, RB = b, rb; ORIG.setdefault("tubeCheckF", rb.tubeCheckF); ORIG.setdefault("tubeOuts", rb.tubeOuts); rb.tubeCheckF = tubeCheckF; rb.tubeOuts = tubeOuts
    if rb2 is not None: ORIG.setdefault("digits_of", rb2.digits_of); rb2.digits_of = digits_of

# ---------------------------------------------------------------- v2: float side of ptmc1_gen_v1 (same floats, computed once)
G = None
_TOR = {}; _BASE = {}; _PINS = {}
def torus(n, N):
    r = _TOR.get((n, N))
    if r is None: r = _TOR[(n, N)] = ORIG["torus"](n, N)
    return r
def base_arrays(c, h, Z, sig):
    k = (tuple(float(x) for x in c), tuple(float(x) for x in h), id(Z), float(sig)); r = _BASE.get(k)
    if r is None or r[0] is not Z:
        if len(_BASE) > 40: _BASE.clear(); _PINS.clear()
        r = _BASE[k] = (Z, ORIG["base_arrays"](c, h, Z, sig))
    return r[1]
def _pins(self, p):
    k = (id(p), id(self.pcos), tuple(self.c), tuple(self.h)); r = _PINS.get(k)
    if r is None or r[0] is not p or r[1] is not self.pcos:
        if len(_PINS) > 80: _PINS.clear()
        r = _PINS[k] = (p, self.pcos, ORIG["_pins"](self, p))
    return r[2]
def install_gen(g):
    global G
    G = g
    for nm in ("torus", "base_arrays"): ORIG.setdefault(nm, getattr(g, nm))
    ORIG.setdefault("_pins", g.FSysDep._pins); g.torus = torus; g.base_arrays = base_arrays; g.FSysDep._pins = _pins
def dec_comp4(ly, kept, x):
    """ptmc1_rb_v4.dec_comp4: same Int, built from the coefficients"""
    try: t = _tab(ly)
    except Fallback: return ORIG["dec_comp4"](ly, kept, x)
    w = x % 256; k = (x >> 8) % 256; g = (x >> 16) % 256; y = x >> 24; L = y % 128; n = (y >> 7) % (1 << L); r = y >> (7 + L)
    if len(kept) != t.NK or w > 110 or k + w > 108 or g > 30: return ORIG["dec_comp4"](ly, kept, x)
    b = r.to_bytes((r.bit_length() + 7) // 8 + 40, "little"); a = np.zeros((t.NK, 2), dtype=np.int64); off = 1 << (w - 1); mw, mg, st, pos, last = (1 << w) - 1, (1 << g) - 1, g + w, 0, -1; nb = (st + 14) // 8 + 1
    for _ in range(n):
        v = int.from_bytes(b[pos >> 3:(pos >> 3) + nb], "little") >> (pos & 7); gap = v & mg; pos += st; last += gap
        if gap < 1 or last >= t.NK: return ORIG["dec_comp4"](ly, kept, x)
        c = (((v >> g) & mw) - off) << k; a[last, 0] = (c & 0xffffffffffffffff) - ((c & 0x8000000000000000) << 1); a[last, 1] = c >> 64
    return _pack(ly, t, a)
def install_dec(rb4): ORIG.setdefault("dec_comp4", rb4.dec_comp4); rb4.dec_comp4 = dec_comp4
