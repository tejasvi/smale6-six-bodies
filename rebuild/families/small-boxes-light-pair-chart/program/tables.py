"""tables.py: the certificates of the tubes, kept as differences against the portable program tube.c.
A certificate has 12 x 165 complex numbers (centre) and 144 x 20 complex numbers (inverse), integers at scale 2^-64: 9720 integers.  tube.c computes them again up to rounding noise; kept are the differences: for every number its length
(2 x bits + sign, one byte; the same place of all boxes of a block side by side, packed with xz) and the bits below the leading one (packed one behind the other)."""
import ctypes, lzma, os, struct
import numpy as np
import build
HERE = os.path.dirname(os.path.abspath(__file__)); N, NC, NY = 12, 165, 20; NUM = 2 * N * NC + 2 * N * N * NY
def monos(D): return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
OP = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6); lib = None; ptr = lambda v: v.ctypes.data_as(ctypes.c_void_p)
# cos(pi (k + 1/2) / 11), k = 0 .. 10, as the original program had them
GS = [float.fromhex(v) for v in ('0x1.fac9e043842efp-1', '0x1.d1bb48eee2c14p-1', '0x1.82f19bb3a28a1p-1', '0x1.14cedf8bb580cp-1', '0x1.207e7fd768dc1p-2', '0x1.469898cc51702p-52', '-0x1.207e7fd768dbfp-2', '-0x1.14cedf8bb5808p-1', '-0x1.82f19bb3a28a0p-1', '-0x1.d1bb48eee2c12p-1', '-0x1.fac9e043842efp-1')]
def chart():
    """the twelve equations of the chart as a straight program: unknowns 0 .. 11, parameters 12, 13, 14; (instructions, outputs)"""
    P = []
    class R:
        def __init__(s, *t): P.append(t); s.i = len(P) - 1
        def __add__(a, b): return R('add', a.i, c_(b).i)
        def __radd__(a, b): return R('add', c_(b).i, a.i)
        def __sub__(a, b): return R('sub', a.i, c_(b).i)
        def __rsub__(a, b): return R('sub', c_(b).i, a.i)
        def __mul__(a, b): return R('mul', a.i, c_(b).i)
    c_ = lambda v: v if isinstance(v, R) else R('cst', v, 0)
    x = [R('var', i) for i in range(15)]; ns = {}; exec(compile(open(HERE + '/rows_kprime.py').read(), 'rows', 'exec'), ns); o = ns['rows'](x[:12], x[12:]); return P, [r.i for r in o]
def load():
    global lib, _pr
    if lib is not None: return
    lib = build.library('tube', '-ffp-contract=off'); P, out = chart(); a, b, kr, ki = [], [], [], []
    for t in P: q = (t[1], 0, 0., 0.) if t[0] in ('var', 'neg') else (0, 0, float(t[1]), float(t[2])) if t[0] == 'cst' else (t[1], t[2], 0., 0.); a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
    i32 = lambda v: np.array(v, np.int32); f64 = lambda v: np.array(v, np.float64); _pr = (len(P), i32([OP[t[0]] for t in P]), i32(a), i32(b), f64(kr), f64(ki), i32(out)); g = f64(GS); c, y = i32([v for t in monos(8) for v in t]), i32([v for t in monos(3) for v in t]); lib.tube_init(ptr(g), NC, ptr(c), NY, ptr(y))
def predict(c, h, start):
    """c, h: centre and half widths of the box (floats), start: 24 floats near the zero at the centre -> 9720 integers"""
    load(); n, op, a, b, kr, ki, out = _pr; cen, Y = np.zeros(2 * N * NC), np.zeros(2 * N * N * NY); f = lambda v: ptr(np.array(v, np.float64)); rc = lib.tube(n, ptr(op), ptr(a), ptr(b), ptr(kr), ptr(ki), ptr(out), f(c), f(h), f(start), ptr(cen), ptr(Y)); assert rc == 0, 'no zero'
    return [int(round(v * 2. ** 64)) for v in cen.tolist()] + [int(round(v * 2. ** 64)) for v in Y.tolist()]
def fields(v):
    """integers of one stream, 96 bits each, sign in the lowest bit"""
    r = 0
    for i, x in enumerate(v): r |= (abs(x) << 1 | (x < 0)) << (96 * i)
    return r
def unfields(s, n): return [-(f >> 1) if f & 1 else f >> 1 for f in ((s >> (96 * i)) & ((1 << 96) - 1) for i in range(n))]
def cert_of(v):
    """(centre streams, inverse streams) in the form of the Lean text"""
    cen = [[(fields(v[2 * NC * l:2 * NC * (l + 1):2]), fields(v[2 * NC * l + 1:2 * NC * (l + 1):2]))] for l in range(N)]; o = 2 * N * NC
    return cen, [[[(fields(v[o + 2 * NY * (a * N + b):o + 2 * NY * (a * N + b + 1):2]), fields(v[o + 2 * NY * (a * N + b) + 1:o + 2 * NY * (a * N + b + 1):2]))] for b in range(N)] for a in range(N)]
def numbers(cen, Y):
    """the 9720 integers out of the streams"""
    v = []
    for l in range(N): v += [x for p in zip(unfields(cen[l][0][0], NC), unfields(cen[l][0][1], NC)) for x in p]
    for r in Y:
        for e in r: v += [x for p in zip(unfields(e[0][0], NY), unfields(e[0][1], NY)) for x in p]
    return v
start_of = lambda v: [float('%.6e' % (v[2 * NC * l + j] / 2. ** 64)) for l in range(N) for j in (0, 1)]
def pack(D):
    """a block of difference lists -> bytes"""
    n = len(D); L = np.array([[2 * abs(x).bit_length() + (x < 0) for x in d] for d in D], np.uint8); bits = []; k = []
    for d in D:
        z = 0; s = 0
        for x in d:
            x = abs(x); b = x.bit_length() - 1
            if b > 0: z |= (x - (1 << b)) << s; s += b
        bits.append(z.to_bytes((s + 7) // 8, 'little')); k.append(len(bits[-1]))
    a = lzma.compress(L.T.tobytes(), lzma.FORMAT_RAW, filters=[dict(id=lzma.FILTER_LZMA2, preset=9 | lzma.PRESET_EXTREME, lc=0, lp=0, pb=0, dict_size=1 << 20)]); return struct.pack('<II%dI' % n, n, len(a), *k) + a + b''.join(bits)
def seven(z):
    """the packed numbers of certs-* and marks-* stand in the tables with seven bits a byte, the highest bit always 1 (so no letter arises by chance)"""
    return np.packbits(np.unpackbits(np.frombuffer(z, np.uint8)).reshape(-1, 8)[:, 1:].ravel())[:7 * len(z) // 8].tobytes()
def unpack(B, i=None):
    """difference lists of a block (or of box i only)"""
    n, la = struct.unpack_from('<II', B); k = struct.unpack_from('<%dI' % n, B, 8); o = 8 + 4 * n; L = np.frombuffer(lzma.decompress(B[o:o + la], lzma.FORMAT_RAW, filters=[dict(id=lzma.FILTER_LZMA2, dict_size=1 << 20)]), np.uint8).reshape(NUM, n); o += la; R = []
    for j in range(n):
        if i is None or i == j:
            z = int.from_bytes(B[o:o + k[j]], 'little'); d = []; w = memoryview(B[o:o + k[j]] + bytes(16)); s = 0
            for q in L[:, j].tolist():
                b = (q >> 1) - 1
                if b < 0: d.append(0); continue
                if b: p = s >> 3; x = (1 << b) | (int.from_bytes(w[p:p + 16], 'little') >> (s & 7)) & ((1 << b) - 1); s += b
                else: x = 1
                d.append(-x if q & 1 else x)
            R.append(d)
        o += k[j]
    return R if i is None else R[0]
