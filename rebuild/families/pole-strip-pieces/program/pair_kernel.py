"""Cells of a pair tube: nodes, centre polynomials, approximate inverses, radii; the exact row test in C (row_test.c, integers only)."""
import ctypes, json, os, sys, time
import numpy as np
import fixed_order as FX
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
import row_exact as X, twin_groups as XT, twin_numbers as MT, chart_rows as G, chart_program as P1
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8)
SD = 64
lib = ctypes.CDLL(os.environ['ROW_TEST_LIB'])
lib.pk2_mem.restype = ctypes.c_void_p
lib.pk2_mem.argtypes = [ctypes.c_size_t]
CAP = 1 << 30
MEM = lib.pk2_mem(CAP)
i32 = lambda a: (ctypes.c_int * len(a))(*a)
i64 = lambda a: (ctypes.c_int64 * len(a))(*a)
b16 = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
frb = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]

class Kernel:

    def __init__(s, rows, DC=6, DY=3, LR=8, LM=6, kind='a'):
        s.rows, s.DC, s.DY, s.LR, s.LM = (os.path.abspath(rows), DC, DY, LR, LM)
        s.RM = G.load_rows(rows)
        s.N = N = s.RM.NX
        s.body, s.outB = G.chart_body(s.RM, N)
        s.prog, s.out = (P1.buildProg1(N, s.body), P1.buildOut1(N, s.outB))
        s.cprog = P1.varsP(N + 3) + s.body
        P = s.prog
        assert all((t[0] in OPC for t in P))
        a, b, kr, ki = ([], [], [], [])
        for t in P:
            o = t[0]
            q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0)
            a.append(q[0])
            b.append(q[1])
            kr.append(q[2])
            ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = (i32([OPC[t[0]] for t in P]), i32(a), i32(b), i64(kr), i64(ki), i32(s.out), len(P))
        s.msC, s.msY, s.ts6, s.tsY = (G.monos3(DC), G.monos3(DY), MT.monos(DC), MT.monos(DY))
        assert DC == 6 and DY == 2 and (DC <= LR) and (DY <= LM)
        FX.prepare(s, kind)
        s.calls = [0, 0]

    def newton(s, Xb, Pm, its=30, tol=1e-15):
        return FX.newton(s, Xb, Pm, its, tol)

    def zero(s, p, x, its=30):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), its)
        return (x[0], float(r[0]))

    def nodes(s, p0, H, x0):
        p0, H = (np.array(p0, float), np.array(H, float))
        Z = np.tile(x0, (27, 1))
        for t in (0.5, 1.0):
            Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-06:
            return None
        return s.newton(FX.product(s.Q, FX.product(s.P27, Z)), p0 + H * s.U, 8, 1e-14)

    def pack(s, cen, Yd, pdy):
        N = s.N
        n6 = len(s.ts6)
        has = [1] * 3 + [0] * N + [1] * N
        ec = []
        for b in range(3):
            ec += [pdy[b][0].get(t, 0) for t in s.ts6] + [0] * n6
        ec += [0] * (2 * n6 * N)
        for l in range(N):
            ec += [cen[l][0].get(t, 0) for t in s.ts6] + [cen[l][1].get(t, 0) for t in s.ts6]
        y = []
        for a in range(N):
            for j in range(N):
                y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return (i32(has), b16(ec), b16(y))

    def normA(s, d):
        o = ctypes.create_string_buffer(16 * s.N)
        rc = lib.pk2_A(s.LR, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        s.calls[0] += 1
        return frb(o, s.N) if rc == 0 else None

    def normB(s, d, radN):
        o = ctypes.create_string_buffer(16 * s.N * s.N)
        rad = b16([radN[l] + radN[s.N + l] for l in range(s.N)])
        rc = lib.pk2_B(s.LM, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, rad, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o)
        s.calls[1] += 1
        return frb(o, s.N * s.N) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N
        w = 0.0
        ok = all((r > 0 for r in radN))
        rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum((B[a % N * N + b % N] * radN[b] for b in range(2 * N)))
            rhs = radN[a] << SD
            ok &= lhs < rhs
            w = max(w, lhs / rhs if rhs else 9000000000.0)
            rin.append(-(-lhs >> SD))
        return (ok, w, rin)
