"""polys.py: the polynomials of a box out of its certificate: 3 numbers H and 22 numbers Q of the zero as polynomials in the box coordinates, coefficients at scale 2^-40, total degree 1 .. 5 for each output, exact errors"""
import ctypes, json, os
import numpy as np
import build
from cnum import hyp
HERE = os.path.dirname(os.path.abspath(__file__)); U24 = 1 << 24; TOL = .04; D, DC, N = 10, 8, 12; lib = None; ptr = lambda v: v.ctypes.data_as(ctypes.c_void_p)
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, cstD=8); i32 = lambda v: np.array(v, np.int32); i64 = lambda v: np.array(v, np.int64)
def monos(d): return [(e - i, i - j, j) for e in range(d + 1) for i in range(e + 1) for j in range(i + 1)]
def b16(L): return b''.join([int(v).to_bytes(16, 'little', signed=True) for v in L])
def load():
    global lib, PR, MEM, CAP, T10
    lib = build.library('outputs'); PR = {}; T10 = monos(D); CAP = 1 << 27; MEM = ctypes.create_string_buffer(CAP)
    for k, v in json.load(open(HERE + '/programs.json')).items():
        q = [(t[1], 0, 0, 0) if t[0] in ('var', 'neg') else (0, 0, t[1], t[2]) if t[0] == 'cst' else (t[3], 0, t[1], t[2]) if t[0] == 'cstD' else (t[1], 0, t[2], t[3]) if t[0] == 'kmul' else (t[1], t[2], 0, 0) for t in v['ins']]; PR[k] = (len(q), i32([OPC[t[0]] for t in v['ins']]), i32([x[0] for x in q]), i32([x[1] for x in q]), i64([x[2] for x in q]), i64([x[3] for x in q]), len(v['out']), i32(v['out']))
def outputs(k, cen, par, rad):
    """program k over the box: for every output ((coefficients re, im), (error re, im)), integers at scale 2^-64"""
    if lib is None: load()
    n, op, a, b, kr, ki, no, out = PR[k]; nm = len(T10); C = ctypes.create_string_buffer(16 * no * 2 * nm); E = ctypes.create_string_buffer(16 * 2 * no); rc = lib.outputs(D, N, n, ptr(op), ptr(a), ptr(b), ptr(kr), ptr(ki), no, ptr(out), b16(cen), DC, b16(par), b16(rad), MEM, ctypes.c_size_t(CAP), C, E); assert rc == 0, rc
    w = np.frombuffer(C.raw, np.dtype([('l', '<u8'), ('h', '<i8')])); v = [(h << 64) | l for l, h in zip(w['l'].tolist(), w['h'].tolist())]; e = [int.from_bytes(E.raw[16 * i:16 * i + 16], 'little') for i in range(2 * no)]; return [((v[2 * i * nm:(2 * i + 1) * nm], v[(2 * i + 1) * nm:(2 * i + 2) * nm]), (e[2 * i], e[2 * i + 1])) for i in range(no)]
SUMT = None
def polys(k, cen, par, rad, slack=64):
    """(coefficients [2 i, 2 i + 1][c][b][a], errors) at scale 2^-40: output i, real and imaginary part, monomial u^a v^b w^c; what is cut off goes into the error"""
    ms = outputs(k, cen, par, rad); di = []; T = T10; dg_ = [sum(t) for t in T]; i1 = [T.index(t) for t in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for (re, im), er in ms:
        g = lambda j: hyp(float(re[j]), float(im[j])); S = (g(i1[0]) + g(i1[1]) + g(i1[2])) / 8; lim = TOL * S + 2. ** -20 * g(0) + 2. ** 38
        for q in (1, 2, 3, 4, 5):
            di.append(q)
            if sum(abs(v) for p in (re, im) for v, s in zip(p, dg_) if s > q) <= lim or q == 5: break
            di.pop()
    d = max(di); A = np.zeros((2 * len(ms), d + 1, d + 1, d + 1), np.int64); R = []
    for i, (p, er) in enumerate(ms):
        for j in (0, 1):
            rest = 0
            for (a, b, c), s, v in zip(T, dg_, p[j]):
                if not v: continue
                if s <= di[i]: q = (v + (U24 >> 1)) // U24; A[2 * i + j, c, b, a] = q; rest += abs(v - q * U24)
                else: rest += abs(v)
            R.append(-(-(rest + er[j]) // U24) + slack)
    return A, R
