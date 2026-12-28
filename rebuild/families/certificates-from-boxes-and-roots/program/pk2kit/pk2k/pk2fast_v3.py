# NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
# OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
# Changed: plain C for small matrices in place of assembler and of blocks for the cache.
# NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
# Their notices:
#
# Copyright 2009, 2010 The University of Texas at Austin.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or
# without modification, are permitted provided that the following
# conditions are met:
#
# 1. Redistributions of source code must retain the above
# copyright notice, this list of conditions and the following
# disclaimer.
#
# 2. Redistributions in binary form must reproduce the above
# copyright notice, this list of conditions and the following
# disclaimer in the documentation and/or other materials
# provided with the distribution.
#
# THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
# AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
# INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
# MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
# DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
# AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
# INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
# (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
# GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
# BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
# LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
# OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
# POSSIBILITY OF SUCH DAMAGE.
#
# The views and conclusions contained in the software and
# documentation are those of the authors and should not be
# interpreted as representing official policies, either expressed
# or implied, of The University of Texas at Austin.
#
# Copyright (c) 2011-2014, The OpenBLAS Project
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#    1. Redistributions of source code must retain the above copyright
#       notice, this list of conditions and the following disclaimer.
#
#    2. Redistributions in binary form must reproduce the above copyright
#       notice, this list of conditions and the following disclaimer in
#       the documentation and/or other materials provided with the
#       distribution.
#    3. Neither the name of the OpenBLAS project nor the names of
#       its contributors may be used to endorse or promote products
#       derived from this software without specific prior written
#       permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
# AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
# IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
# ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
# LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
# SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
# OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
# USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#
# Copyright (c) 2005-2025, NumPy Developers.
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions are
# met:
#
#     * Redistributions of source code must retain the above copyright
#        notice, this list of conditions and the following disclaimer.
#
#     * Redistributions in binary form must reproduce the above
#        copyright notice, this list of conditions and the following
#        disclaimer in the documentation and/or other materials provided
#        with the distribution.
#
#     * Neither the name of the NumPy Developers nor the names of any
#        contributors may be used to endorse or promote products derived
#        from this software without specific prior written permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
# "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
# LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
# A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
# OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
# SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
# LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
# THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
# (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
# OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
pass
import ctypes, os, sys
import numpy as np
sys.set_int_max_str_digits(0)
S5 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if S5 + '/pk2py' not in sys.path: sys.path.insert(0, S5 + '/pk2py')
import pk2_exact_v1 as X, pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT, pk2_gen_v7 as G, pk2_gen1_v3 as P1
OPC = dict(var=0, cst=1, add=2, sub=3, mul=4, neg=5, kmul=6, pow=7, cstD=8); SD = 64
lib = ctypes.CDLL(S5 + '/pk2k/pk2k_v3.so'); lib.pk2_mem.restype = ctypes.c_void_p; lib.pk2_mem.argtypes = [ctypes.c_size_t]; CAP = 1 << 30; MEM = lib.pk2_mem(CAP)
FORM = os.environ.get('LAST_DIGITS', 'a'); PIECE = dict(a=256, b=128, c=192, d=192)[FORM]; dg = ctypes.CDLL(S5 + '/pk2k/digits.so'); vp = ctypes.c_void_p; dp = ctypes.POINTER(ctypes.c_double); OPF = dict(cst=1, cstD=1, add=2, sub=3, mul=4, neg=5, kmul=6)
_t = np.fromfile(os.path.dirname(os.path.dirname(S5)) + '/data/fit/fit-' + ('1' if FORM in 'ab' else '2'), '<f8'); _q = [(84, 729), (20, 729), (10, 27), (729, 10), (729, 3), (512, 84), (20, 512), (56, 512)]; _i = np.cumsum([0] + [a * b for a, b in _q]); TAB = [_t[_i[k]:_i[k + 1]].reshape(q) for k, q in enumerate(_q)]; SKY = int(FORM in 'ab'); dg.over.argtypes = [ctypes.c_int, ctypes.c_double, vp, vp]

class Fit:
    def __init__(s, A):
        s.A = np.ascontiguousarray(A, float); s.m, s.k = s.A.shape; c = [0]
        while c[-1] < s.k: m = s.k - c[-1]; c.append(c[-1] + (PIECE if m >= 2 * PIECE else (m // 2 + 3) // 4 * 4 if m > PIECE else m))
        s.nc = len(c); s.cut = (ctypes.c_int * len(c))(*c)
    def __matmul__(s, B):
        B = np.ascontiguousarray(B, complex); C = np.empty((s.m, B.shape[1]), complex); dg.product(s.m, s.k, B.shape[1], vp(s.A.ctypes.data), vp(B.ctypes.data), s.nc, s.cut, vp(C.ctypes.data)); return C

def _r(x): return np.ascontiguousarray(x, complex)
def _p(x): return vp(x.ctypes.data)
def solve(J, f): J, f = _r(J), _r(f); x = np.empty_like(f); dg.zsolve(len(J), f.shape[1], _p(J), _p(f), _p(x), SKY); return x
def inverse(J): J = _r(J); x = np.empty_like(J); dg.zinv(len(J), J.shape[1], _p(J), _p(x), SKY); return x
def rsolve(M, b): M, b = np.ascontiguousarray(M, float), np.ascontiguousarray(b, float); x = np.empty_like(b); dg.dsolve(1, len(b), _p(M), _p(b), _p(x), SKY); return x
def apply(A, x): x = _r(x); y = np.empty(A.shape[0], complex); dg.apply(*A.shape, _p(A), _p(x), _p(y)); return y
def times(a, b): a, b = _r(a), _r(b); z = np.empty_like(a); dg.times(len(a), _p(a), _p(b), _p(z)); return z
def size(a): a = _r(a); z = np.empty(len(a)); dg.size(len(a), _p(a), _p(z)); return z
def over(s, a): a = _r(a); z = np.empty_like(a); dg.over(len(a), float(s), _p(a), _p(z)); return z

i32 = lambda a: (ctypes.c_int * len(a))(*a); i64 = lambda a: (ctypes.c_int64 * len(a))(*a); b16 = lambda v: b''.join([int(a).to_bytes(16, 'little', signed=True) for a in v])
frb = lambda b, n: [int.from_bytes(b.raw[16 * i:16 * i + 16], 'little') for i in range(n)]

class Kernel:
    def __init__(s, rows, DC=6, DY=3, LR=8, LM=6, nn=None):
        s.rows, s.DC, s.DY, s.LR, s.LM = os.path.abspath(rows), DC, DY, LR, LM; s.RM = G.load_rows(rows); s.N = N = s.RM.NX; s.body, s.outB = G.chart_body(s.RM, N); s.prog, s.out = P1.buildProg1(N, s.body), P1.buildOut1(N, s.outB); s.cprog = P1.varsP(N + 3) + s.body
        P = s.prog; assert all(t[0] in OPC for t in P); a, b, kr, ki = [], [], [], []
        for t in P:
            o = t[0]; q = (t[1], 0, 0, 0) if o in ('var', 'neg') else (0, 0, t[1], t[2]) if o == 'cst' else (t[3], 0, t[1], t[2]) if o == 'cstD' else (t[1], 0, t[2], t[3]) if o == 'kmul' else (t[1], t[2], 0, 0); a.append(q[0]); b.append(q[1]); kr.append(q[2]); ki.append(q[3])
        s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, s.np = i32([OPC[t[0]] for t in P]), i32(a), i32(b), i64(kr), i64(ki), i32(s.out), len(P)
        assert (DC, DY) == (6, 3) and N <= 32; s.msC, s.msY, s.ts6, s.tsY = G.monos3(DC), G.monos3(DY), MT.monos(DC), MT.monos(DY); assert DC <= LR and DY <= LM; s.PC, s.PY, s.P27, s.Q, s.U = Fit(TAB[0]), Fit(TAB[1]), Fit(TAB[2]), Fit(TAB[3]), TAB[4]; s.U27 = np.array([[u, v, w] for u in (-.9, 0, .9) for v in (-.9, 0, .9) for w in (-.9, 0, .9)]); s.calls = [0, 0]
        C, op, a, b, kr, ki = {}, [], [], [], [], []
        for i, t in enumerate(s.cprog):
            o = t[0]; c = None
            if o == 'cst': c = complex(t[1], t[2])
            elif o == 'cstD': c = complex(t[1], t[2]) / 2.0 ** t[3]
            elif o in ('add', 'sub', 'mul') and t[1] in C and t[2] in C: c = C[t[1]] + C[t[2]] if o == 'add' else C[t[1]] - C[t[2]] if o == 'sub' else C[t[1]] * C[t[2]]
            elif o == 'neg' and t[1] in C: c = -C[t[1]]
            elif o == 'kmul' and t[1] in C: c = complex(t[2], t[3]) * C[t[1]]
            if c is not None: C[i] = c; op.append(1); a.append(0); b.append(0); kr.append(c.real); ki.append(c.imag); continue
            op.append(0 if o == 'var' else OPF[o]); a.append(t[1]); b.append(t[2] if o in ('add', 'sub', 'mul') else 0); kr.append(float(t[2]) if o == 'kmul' else 0.); ki.append(float(t[3]) if o == 'kmul' else 0.)
        f8 = lambda x: (ctypes.c_double * len(x))(*x); s.fjp = (len(op), i32(op), i32(a), i32(b), f8(kr), f8(ki), N); s.fjo = i32(s.outB)

    def FJ(s, Xb, Pm):
        B = Xb.shape[0]; X = np.ascontiguousarray(np.asarray(Xb, complex).T); Q = np.ascontiguousarray(np.asarray(Pm).astype(complex).T); f = np.empty((B, s.N), complex); J = np.empty((B, s.N, s.N), complex); p = lambda x: x.ctypes.data_as(dp)
        if dg.fj(*s.fjp, B, p(X), p(Q), s.fjo, p(f), p(J)): raise ValueError('fj')
        return f, J

    def newton(s, Xb, Pm, its=30, tol=1e-15):
        Xb = Xb.copy()
        for _ in range(its):
            f, J = s.FJ(Xb, Pm); d = solve(J, f); Xb = Xb - d
            if np.all(np.max(np.abs(d), 1) <= tol * np.maximum(1., np.max(np.abs(Xb), 1))): break
            if not np.all(np.isfinite(Xb)): break
        f, J = s.FJ(Xb, Pm); return Xb, np.max(np.abs(f), 1), J

    def zero(s, p, x, its=30):
        x, r, _ = s.newton(np.asarray(x, complex)[None], np.array([p], float), its); return x[0], float(r[0])

    def nodes(s, p0, H, x0):
        p0, H = np.array(p0, float), np.array(H, float); Z = np.tile(x0, (27, 1))
        for t in (.5, 1.): Z, r, _ = s.newton(Z, p0 + H * t * s.U27, 12, 1e-12)
        if not np.all(np.isfinite(Z)) or np.max(r) > 1e-6: return None
        return s.newton(s.Q @ (s.P27 @ Z), p0 + H * s.U, 8, 1e-14)

    def pack(s, cen, Yd, pdy):
        N = s.N; n6 = len(s.ts6); has = [1] * 3 + [0] * N + [1] * N; ec = []
        for b in range(3): ec += [pdy[b][0].get(t, 0) for t in s.ts6] + [0] * n6
        ec += [0] * (2 * n6 * N)
        for l in range(N): ec += [cen[l][0].get(t, 0) for t in s.ts6] + [cen[l][1].get(t, 0) for t in s.ts6]
        y = []
        for a in range(N):
            for j in range(N): y += [Yd[a][j][0].get(t, 0) for t in s.tsY] + [Yd[a][j][1].get(t, 0) for t in s.tsY]
        return i32(has), b16(ec), b16(y)

    def normA(s, d):
        o = ctypes.create_string_buffer(16 * s.N); rc = lib.pk2_A(s.LR, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[0] += 1; return frb(o, s.N) if rc == 0 else None

    def normB(s, d, radN):
        o = ctypes.create_string_buffer(16 * s.N * s.N); rad = b16([radN[l] + radN[s.N + l] for l in range(s.N)]); rc = lib.pk2_B(s.LM, s.N, s.np, s.cop, s.ca, s.cb, s.ckr, s.cki, s.cout, d[0], d[1], s.DC, d[2], s.DY, rad, ctypes.c_void_p(MEM), ctypes.c_size_t(CAP), o); s.calls[1] += 1; return frb(o, s.N * s.N) if rc == 0 else None

    def test(s, A, B, radN):
        N = s.N; w = 0.; ok = all(r > 0 for r in radN); rin = []
        for a in range(2 * N):
            lhs = (A[a % N] << SD) + sum(B[(a % N) * N + b % N] * radN[b] for b in range(2 * N)); rhs = radN[a] << SD; ok &= lhs < rhs; w = max(w, lhs / rhs if rhs else 9e9); rin.append(-(-lhs >> SD))
        return ok, w, rin

    def cell(s, p0, H, x0, facs=(1.3, 1.7), certout=False, its=5):
        N = s.N; x0, r0 = s.zero(p0, x0)
        if not r0 < 1e-9: return dict(rc=2, worst=np.inf, why='centre')
        nd = s.nodes(p0, H, x0)
        if nd is None or not np.all(np.isfinite(nd[0])) or np.max(nd[1]) > 1e-6 * max(1., np.max(np.abs(nd[0]))): return dict(rc=2, worst=np.inf, why='nodes', x0=x0)
        Z, _, J = nd; Ys = inverse(J); sc = s.PC @ Z; sy = s.PY @ Ys.reshape(len(Z), N * N); cen = [G.dy_poly({m: sc[i, l] for i, m in enumerate(s.msC)}) for l in range(N)]; Yd = [[G.dy_poly({m: sy[i, a * N + j] for i, m in enumerate(s.msY)}) for j in range(N)] for a in range(N)]
        pdy = [G.dy_poly({(0, 0, 0): complex(p0[b]), tuple(1 if i == b else 0 for i in range(3)): complex(H[b])}) for b in range(3)]; d = s.pack(cen, Yd, pdy); A = s.normA(d)
        if A is None: return dict(rc=4, worst=np.inf, why='range A', x0=x0)
        Af = np.array([a / 2.0 ** SD for a in A] * 2); best = None; tr = []
        for f in facs:
            rad = 1.2 * f * Af + 1e-18
            for it in range(its):
                radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]; B = s.normB(d, radN)
                if B is None: tr.append('range'); break
                ok, w, rin = s.test(A, B, radN); tr.append(round(w, 3)); Bf = np.array([b / 2.0 ** SD for b in B]).reshape(N, N); Bf = np.block([[Bf, Bf], [Bf, Bf]])
                if best is None or w < best[0]: best = (w, ok, radN, rin, float(np.max(np.abs(np.linalg.eigvals(Bf)))))
                if ok or not np.max(np.abs(np.linalg.eigvals(Bf))) < 1: break
                rad = f * rsolve(np.eye(2 * N) - Bf, Af)
            if best and best[1]: break
        if best is None: return dict(rc=4, worst=np.inf, why='range B', x0=x0, Amax=float(np.max(Af)))
        w, ok, radN, rin, rho = best; r = dict(rc=0 if ok else 3, worst=w, x0=x0, Amax=float(np.max(Af)), rho=rho, tr=tr, sc=sc, d=d, radN=radN)
        if ok and certout:
            st = lambda dp, ts: [XT.enc_stream(96, ts, dp[0]), XT.enc_stream(96, ts, dp[1])]
            r['cert'] = dict(rows=s.rows, point='', N=N, p0=[float(a) for a in p0], H=[float(a) for a in H], DC=s.DC, DY=s.DY, radN=radN, row_ok=True, worst=w, float_rho=rho, float_rmax=0., rinN=rin, RADMUL=1.0, engine='mixtm5', builder='XGSingleV1.buildProg1', params='ppoly', gen='pk2fast_v2', prog=s.prog, out=s.out, body=s.body, outB=s.outB,
                             pcs=[[[list(t), int(c)] for t, c in sorted(pdy[b][0].items())] for b in range(3)], par_st=[[] for _ in range(N)], lam_st=[], cen_st=[[st(cen[l], s.ts6)] for l in range(N)], Y_st=[[[st(Yd[a][j], s.tsY)] for j in range(N)] for a in range(N)], LR=s.LR, LM=s.LM, SDATA=SD, wd=96, WD=96)
        return r

def twin(cert):
    pass
    N, KR, KM = cert['N'], MT.mk_kit(cert['LR'], 64, 192), MT.mk_kit(cert['LM'], 64, 192); IR, IM = XT.MixI(KR), XT.MixI(KM); ts6, tsY = MT.monos(cert['DC']), MT.monos(cert['DY']); pcs = [[(tuple(t), c) for t, c in cs] for cs in cert['pcs']]; prog = [tuple(t) for t in cert['prog']]
    parR = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, 96, ts6, st) for st in cert['par_st']]; parM = [XT.gparXM(KR, KM, cs) for cs in pcs] + [XT.gdataXM(KR, KM, 96, ts6, st) for st in cert['par_st']]; cR = [XT.gdataX(KR, 96, ts6, c) for c in cert['cen_st']]; cM = [XT.gdataXM(KR, KM, 96, ts6, c) for c in cert['cen_st']]
    YR = [[XT.gdataX(KR, 96, tsY, e) for e in row] for row in cert['Y_st']]; YM = [[XT.gdataXM(KR, KM, 96, tsY, e) for e in row] for row in cert['Y_st']]; OR, OM = XT.XOpsG(IR, 10), XT.XOpsG(IM, 6); Fx = X.resOuts(OR, parR + cR, prog, cert['out']); radN = cert['radN']
    Sm = X.slopeOuts(OM, N + 3, N, parM + [XT.gwiden(cM[l], radN[l] + radN[N + l]) for l in range(N)], prog, cert['out']); dg = {}; ok = XT.row_testG(IR, 10, IM, 6, N, YR, Fx, YM, Sm, radN, dg); return dg['A'][:N], [dg['B'][(a, b)] for a in range(N) for b in range(N)], ok, dg['worst']
