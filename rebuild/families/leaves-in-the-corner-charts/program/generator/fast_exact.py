"""fast_exact.py: evalP of ptmc1_base_v1.py and tubeCheckF of ptmc1_rb_v1.py with the coefficients one by one in C (exact.c) in place of long packed integers: the same whole numbers, much sooner.
A node is (real part, imaginary part, size, error) as there; exact.c gives the polynomials and the sums of the absolute values, the sizes and errors follow here by the same formulas.  Programs
with other steps than sums, differences, negatives and products, and numbers that are too long for exact.c, go the old way."""
import ctypes, os
import numpy as np
LIB = ctypes.CDLL(os.environ['LINEAR']) if os.environ.get('LINEAR') else None
POLY, PACKED = 2 * 165 * 16, 23 * 2313
OPS = {'fv': 0, 'pv': 0, 'cst': 0, 'add': 1, 'sub': 2, 'neg': 3, 'mul': 4}
B = RB = OLD = None
class Slow(Exception): pass
def _p(a): return a.ctypes.data_as(ctypes.c_void_p)      # this pointer keeps its array
def polys(ly, pairs):
    """the polynomials (real, imaginary) of packed integers for exact.c, and their sizes"""
    try: s = b''.join((v + ly.BIASKF).to_bytes(PACKED, 'little') for q in pairs for v in q[:2])
    except OverflowError: raise Slow
    P = np.empty(len(pairs) * POLY, np.uint8); z = np.zeros(2 * len(pairs), np.uint64)
    if LIB.unpack(len(pairs), s, _p(P), _p(z)): raise Slow
    z = z.tolist(); return P, [a + (b << 64) for a, b in zip(z[::2], z[1::2])]
class Steps:
    """a program with the numbers of its steps in place of their distances; its inputs: nf unknowns, np parameters, then its constants"""
    def __init__(s, ly, prog, nf, np_):
        s.prog = prog; s.n = len(prog); s.op, s.x, s.y, c = [], [], [], []; at = lambda i, d: i - 1 - (d - 1 if d >= 1 else 0)
        for i, q in enumerate(prog):
            if q[0] not in OPS: raise Slow
            x = y = -1
            if q[0] == 'fv': x = q[1] if q[1] < nf else -1
            elif q[0] == 'pv': x = nf + q[1] if q[1] < np_ else -1
            elif q[0] == 'cst': x = nf + np_ + len(c); c.append((q[1], q[2]))
            else: x = max(at(i, q[1]), -1); y = max(at(i, q[2]), -1) if len(q) > 2 else -1
            s.op.append(OPS[q[0]]); s.x.append(x); s.y.append(y)
        s.c = polys(ly, c) if c else (np.empty(0, np.uint8), []); s.a = [np.array(v, np.int32) for v in (s.op, s.x, s.y)]; s.steps = list(zip(s.op, s.x, s.y))
KNOWN = {}
def steps(ly, prog, nf, np_):
    k = (id(prog), nf, np_); q = KNOWN.get(k)
    if q is None: q = KNOWN[k] = Steps(ly, prog, nf, np_)
    return q
def run(st, P):
    """all steps of the program for the inputs P: polynomials, and for every product the sums of the kept and of the dropped absolute values"""
    I = np.concatenate([P, st.c[0]]); V = np.empty(st.n * POLY, np.uint8); s = np.zeros((st.n, 6), np.uint64)
    if LIB.evaluate(st.n, *map(_p, st.a), _p(I), _p(V), _p(s)): raise Slow
    return V, [(a + (b << 64) + (c << 128), d + (e << 64) + (f << 128)) for a, b, c, d, e, f in s.tolist()]
def sizes(ly, st, S, inp):
    """the third entry of every node, and whether every product is allowed"""
    inp = inp + st.c[1]; M = []; ok = True; k, r, H = ly.SC, (1 << ly.SC) - 1, ly.HALF; nk = 2 * ly.NK
    for i, (o, x, y) in enumerate(st.steps):
        if o == 0: M.append(inp[x] if x >= 0 else 0)
        elif o == 4:
            a, b = M[x] if x >= 0 else 0, M[y] if y >= 0 else 0; ok = ok and (a + 1) * (b + 1) < H; M.append(((S[i][0] + r) >> k) + nk)
        else: M.append((M[x] if x >= 0 else 0) + (M[y] if y >= 0 else 0))
    return M, ok
def errors(ly, st, S, M, inp):
    """the fourth entry of every node"""
    inp = inp + [0] * len(st.c[1]); E = []; k, r = ly.SC, (1 << ly.SC) - 1; nk = 2 * ly.NK
    for i, (o, x, y) in enumerate(st.steps):
        if o == 0: E.append(inp[x] if x >= 0 else 0)
        elif o == 4:
            a2, a3 = (M[x], E[x]) if x >= 0 else (0, 0); b2, b3 = (M[y], E[y]) if y >= 0 else (0, 0); E.append(((S[i][1] + a3 * (b2 + b3) + b3 * a2 + r) >> k) + nk)
        else: E.append((E[x] if x >= 0 else 0) + (E[y] if y >= 0 else 0))
    return E
class Nodes:
    """the nodes of a program; the packed integers are made when a node is asked for"""
    def __init__(s, ly, V, M, E): s.ly, s.V, s.M, s.E = ly, V, M, E
    def __len__(s): return len(s.M)
    def __getitem__(s, i):
        t = ctypes.create_string_buffer(2 * PACKED); LIB.pack(ctypes.c_void_p(s.V.ctypes.data + i * POLY), t); t = t.raw; f = lambda q: int.from_bytes(q, 'little') - s.ly.BIASKF
        return f(t[:PACKED]), f(t[PACKED:]), s.M[i], s.E[i]
def fits(ly): return LIB is not None and (ly.n, ly.d, ly.SC, ly.s) == (3, 8, 60, 184)
def evalP(ly, prog, fins, pins, seeds):
    if not prog or not fits(ly): return OLD[0](ly, prog, fins, pins, seeds)
    try:
        st = steps(ly, prog, len(fins), len(pins)); I = list(fins) + list(pins); V, S = run(st, polys(ly, I)[0])
    except Slow: return OLD[0](ly, prog, fins, pins, seeds)
    M, ok = sizes(ly, st, S, [q[2] for q in I]); return Nodes(ly, V, M, errors(ly, st, S, M, [q[3] for q in I])), ok
LAST = [None, None]
def fixed(ly, Fp, Fo, Jp, Jo, cenD, YD, pins):
    """all that does not depend on the radii: sizes and sums of the two programs and of the rows"""
    key = (Fp, Fo, Jp, Jo, list(cenD), [list(r) for r in YD], list(pins))
    if LAST[0] is not None and LAST[0][:4] == key[:4] and LAST[0][4:] == key[4:]: return LAST[1]
    n = len(cenD); C, c2 = polys(ly, cenD); P, p2 = polys(ly, pins); Y, y2 = polys(ly, [q for r in YD for q in r]); I = np.concatenate([C, P]); sf, sj = steps(ly, Fp, n, len(pins)), steps(ly, Jp, n, len(pins)); a2 = c2 + [q[2] for q in pins]
    VF, SF = run(sf, I); VJ, SJ = run(sj, I); MF, okF = sizes(ly, sf, SF, a2); MJ, okJ = sizes(ly, sj, SJ, a2); s = np.zeros((n * (n + 1), 3), np.uint64)
    if any(q[3] for q in pins) or not all(0 <= k < sf.n for k in Fo) or not all(0 <= k < sj.n for r in Jo for k in r): raise Slow
    if LIB.rows(n, _p(Y), _p(VF), _p(np.array(Fo, np.int32)), _p(VJ), _p(np.array(Jo, np.int32).ravel()), _p(s)): raise Slow
    R = [a + (b << 64) + (c << 128) for a, b, c in s.tolist()]; EF = errors(ly, sf, SF, MF, [0] * len(a2)); LAST[:] = key, (n, sj, SJ, MF, okF, EF, MJ, okJ, [y2[i * n:i * n + n] for i in range(n)], [R[i * (n + 1):i * (n + 1) + n + 1] for i in range(n)], len(pins)); return LAST[1]
def tubeCheckF(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    old = lambda: OLD[1](ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag)
    if not fits(ly) or seedD or not B.shapeOK(len(cenD), Fo, Jo, rad, YD): return old()
    try: n, sj, SJ, MF, okF, EF, MJ, okJ, y2, R, npins = fixed(ly, Fp, Fo, Jp, Jo, cenD, YD, pins)
    except Slow: return old()
    if not (okF and okJ): return old()
    EJ = errors(ly, sj, SJ, MJ, list(rad) + [0] * npins); one, H, k, r = ly.ONE, ly.HALF, ly.SC, (1 << ly.SC) - 1; ok = True
    for i in range(n):
        Y = y2[i]; rh = (R[i][0] + sum(EF[q] * a for q, a in zip(Fo, Y)) + r) >> k; g0 = sum(MF[q] * a for q, a in zip(Fo, Y)) < H; bs = 0; gb = True
        for j in range(n):
            col = [row[j] for row in Jo]; bs += ((R[i][j + 1] + sum(EJ[q] * a for q, a in zip(col, Y)) + r) >> k) * rad[j]; gb = gb and sum(MJ[q] * a for q, a in zip(col, Y)) + (one * one if i == j else 0) < H
        good = g0 and gb and rh * one + bs < rad[i] * one; ok = ok and good
        if diag is not None: diag.append(('rowF', i, rh, bs, rad[i] * one, g0, gb))
        elif not good: return False
    return ok
def install(B_, RB_):
    global B, RB, OLD
    B, RB = B_, RB_; OLD = (B.evalP, RB.tubeCheckF)
    if LIB is not None: B.evalP, RB.tubeCheckF = evalP, tubeCheckF
